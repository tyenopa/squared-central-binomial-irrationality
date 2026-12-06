import CentralBinomialLean.Construction
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.RingTheory.Polynomial.Basic

noncomputable section
open scoped BigOperators
open Polynomial Filter MeasureTheory Topology
namespace CentralBinomial

/-! ### 1. Concavity of f(x) - x log 16 and proof of b16_bound -/

lemma hasDerivAt_f16 (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (fun t => f t - t * Real.log 16 - (bstar + t * Real.log (343 / 368)))
      (-Real.log (3 - x) + 3 * Real.log (1 - x) - 2 * Real.log x -
        Real.log 16 - Real.log (343 / 368)) x := by
  have h3x : 3 - x ≠ 0 := by linarith
  have h1x : 1 - x ≠ 0 := by linarith
  have hxne : x ≠ 0 := hx0.ne'
  have h1 : HasDerivAt (fun t => (3 - t) * Real.log (3 - t))
      (-Real.log (3 - x) - 1) x := by
    have ha : HasDerivAt (fun t => 3 - t) (-1) x := (hasDerivAt_id x).const_sub 3
    have hb : HasDerivAt (fun t => Real.log (3 - t)) (-1 / (3 - x)) x := by
      simpa using ha.log h3x
    have hc := ha.mul hb
    convert hc using 1
    field_simp; ring
  have h2 : HasDerivAt (fun t => 3 * (1 - t) * Real.log (1 - t))
      (-3 * Real.log (1 - x) - 3) x := by
    have ha : HasDerivAt (fun t => 1 - t) (-1) x := (hasDerivAt_id x).const_sub 1
    have hb : HasDerivAt (fun t => Real.log (1 - t)) (-1 / (1 - x)) x := by
      simpa using ha.log h1x
    have hc := (ha.mul hb).const_mul 3
    convert hc using 1
    · ext t; simp only [Pi.mul_apply]; ring
    · field_simp; ring
  have h3 : HasDerivAt (fun t => 2 * t * Real.log t) (2 * Real.log x + 2) x := by
    have ha : HasDerivAt (fun t => t) 1 x := hasDerivAt_id x
    have hb : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hxne
    have hc := (ha.mul hb).const_mul 2
    convert hc using 1
    · ext t; simp only [Pi.mul_apply]; ring
    · field_simp
  have h4 : HasDerivAt (fun t => t * Real.log 16) (Real.log 16) x := by
    simpa using (hasDerivAt_id x).mul_const (Real.log 16)
  have h5 : HasDerivAt (fun t => bstar + t * Real.log (343 / 368)) (Real.log (343 / 368)) x := by
    simpa using ((hasDerivAt_id x).mul_const (Real.log (343 / 368))).const_add bstar
  have hcomb := (((h1.sub h2).sub h3).sub h4).sub h5
  convert hcomb using 1
  · ext t; simp only [Pi.sub_apply]; unfold f; ring
  · ring

lemma deriv_f16_antitone :
    AntitoneOn (fun x : ℝ => -Real.log (3 - x) + 3 * Real.log (1 - x) - 2 * Real.log x -
      Real.log 16 - Real.log (343 / 368)) (Set.Ioo 0 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioo 0 1)
  · have hc1 : ContinuousOn (fun x : ℝ => -Real.log (3 - x)) (Set.Ioo 0 1) :=
      (ContinuousOn.log (f := fun x : ℝ => 3 - x) (continuous_const.sub continuous_id).continuousOn
        (fun x hx => by simp only [Set.mem_Ioo] at hx; linarith)).neg
    have hc2 : ContinuousOn (fun x : ℝ => 3 * Real.log (1 - x)) (Set.Ioo 0 1) :=
      (ContinuousOn.log (f := fun x : ℝ => 1 - x) (continuous_const.sub continuous_id).continuousOn
        (fun x hx => by simp only [Set.mem_Ioo] at hx; linarith)).const_mul 3
    have hc3 : ContinuousOn (fun x : ℝ => 2 * Real.log x) (Set.Ioo 0 1) :=
      (ContinuousOn.log (f := fun x : ℝ => x) continuousOn_id
        (fun x hx => by simp only [Set.mem_Ioo] at hx; linarith)).const_mul 2
    exact (((hc1.add hc2).sub hc3).sub continuousOn_const).sub continuousOn_const
  · intro x hx
    simp only [interior_Ioo, Set.mem_Ioo] at hx
    have h1 : HasDerivAt (fun t => -Real.log (3 - t)) (1 / (3 - x)) x := by
      have ha : HasDerivAt (fun t => 3 - t) (-1) x := (hasDerivAt_id x).const_sub 3
      convert (ha.log (by linarith)).neg using 1; ring
    have h2 : HasDerivAt (fun t => 3 * Real.log (1 - t)) (-3 / (1 - x)) x := by
      have ha : HasDerivAt (fun t => 1 - t) (-1) x := (hasDerivAt_id x).const_sub 1
      convert (ha.log (by linarith)).const_mul 3 using 1; ring
    have h3 : HasDerivAt (fun t => 2 * Real.log t) (2 / x) x := by
      convert (Real.hasDerivAt_log (by linarith : x ≠ 0)).const_mul 2 using 1; ring
    exact ((((h1.add h2).sub h3).sub_const _).sub_const _).differentiableAt.differentiableWithinAt
  · intro x hx
    simp only [interior_Ioo, Set.mem_Ioo] at hx
    have h1 : HasDerivAt (fun t => -Real.log (3 - t)) (1 / (3 - x)) x := by
      have ha : HasDerivAt (fun t => 3 - t) (-1) x := (hasDerivAt_id x).const_sub 3
      convert (ha.log (by linarith)).neg using 1; ring
    have h2 : HasDerivAt (fun t => 3 * Real.log (1 - t)) (-3 / (1 - x)) x := by
      have ha : HasDerivAt (fun t => 1 - t) (-1) x := (hasDerivAt_id x).const_sub 1
      convert (ha.log (by linarith)).const_mul 3 using 1; ring
    have h3 : HasDerivAt (fun t => 2 * Real.log t) (2 / x) x := by
      convert (Real.hasDerivAt_log (by linarith : x ≠ 0)).const_mul 2 using 1; ring
    have hcomb : HasDerivAt (fun t : ℝ => -Real.log (3 - t) + 3 * Real.log (1 - t) - 2 * Real.log t -
        Real.log 16 - Real.log (343 / 368)) (1 / (3 - x) + -3 / (1 - x) - 2 / x) x := by
      convert (((h1.add h2).sub h3).sub_const (Real.log 16)).sub_const (Real.log (343 / 368)) using 1
    rw [hcomb.deriv]
    have hlt1 : 1 / (3 - x) < 1 / (1 - x) :=
      one_div_lt_one_div_of_lt (by linarith) (by linarith)
    have hpos1 : 0 < 1 / (1 - x) := div_pos one_pos (by linarith)
    have hpos2 : 0 < 2 / x := div_pos two_pos hx.1
    have h3eq : -3 / (1 - x) = -3 * (1 / (1 - x)) := by ring
    linarith

lemma f_continuousOn : ContinuousOn f (Set.Icc 0 1) := by
  have h1 : ContinuousOn (fun t : ℝ => (3 - t) * Real.log (3 - t)) (Set.Icc 0 1) :=
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).continuousOn
  have h2 : ContinuousOn (fun t : ℝ => 3 * (1 - t) * Real.log (1 - t)) (Set.Icc 0 1) := by
    have h : ContinuousOn (fun t : ℝ => 3 * ((1 - t) * Real.log (1 - t))) (Set.Icc 0 1) :=
      ((Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).continuousOn).const_mul 3
    convert h using 1; ext t; ring
  have h3 : ContinuousOn (fun t : ℝ => 2 * t * Real.log t) (Set.Icc 0 1) := by
    have h : ContinuousOn (fun t : ℝ => 2 * (t * Real.log t)) (Set.Icc 0 1) :=
      Real.continuous_mul_log.continuousOn.const_mul 2
    convert h using 1; ext t; ring
  exact (h1.sub h2).sub h3

theorem b16_bound : bq 16 ≤ bstar := by
  unfold bq
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  apply csSup_le (hne.image _)
  rintro _ ⟨x, hx, rfl⟩
  set g : ℝ → ℝ := fun t => f t - t * Real.log 16 - (bstar + t * Real.log (343 / 368))
  set g' : ℝ → ℝ := fun t => -Real.log (3 - t) + 3 * Real.log (1 - t) - 2 * Real.log t -
    Real.log 16 - Real.log (343 / 368)
  have hlog343 : Real.log (343 / 368 : ℝ) = 3 * Real.log 7 - Real.log 23 - Real.log 16 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (343 : ℝ) = 7 ^ 3 by norm_num,
      show (368 : ℝ) = 23 * 16 by norm_num,
      Real.log_pow, Real.log_mul (by norm_num) (by norm_num)]
    push_cast; ring
  have hg'_zero : g' (1 / 8) = 0 := by
    unfold g'
    rw [show (3 : ℝ) - 1 / 8 = 23 / 8 by norm_num,
      show (1 : ℝ) - 1 / 8 = 7 / 8 by norm_num,
      Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num),
      Real.log_one, hlog343]
    ring
  have hg_zero : g (1 / 8) = 0 := by
    unfold g f bstar
    rw [show (3 : ℝ) - 1 / 8 = 23 / 8 by norm_num,
      show (1 : ℝ) - 1 / 8 = 7 / 8 by norm_num,
      Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num),
      Real.log_one, hlog343]
    ring
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    have h4 : ContinuousOn (fun t : ℝ => t * Real.log 16) (Set.Icc 0 1) :=
      continuousOn_id.mul continuousOn_const
    have h5 : ContinuousOn (fun t : ℝ => bstar + t * Real.log (343 / 368)) (Set.Icc 0 1) :=
      continuousOn_const.add (continuousOn_id.mul continuousOn_const)
    exact (f_continuousOn.sub h4).sub h5
  have hle : g x ≤ 0 := by
    by_cases hxc : x ≤ 1 / 8
    · have hmono : MonotoneOn g (Set.Icc 0 (1 / 8)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 8))
        · exact hg_cont.mono (Set.Icc_subset_Icc_right (by norm_num))
        · intro t ht
          rw [interior_Icc] at ht
          exact (hasDerivAt_f16 t ht.1 (by linarith [ht.2])).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          rw [(hasDerivAt_f16 t ht.1 (by linarith [ht.2])).deriv]
          have hanti := deriv_f16_antitone ⟨ht.1, by linarith [ht.2]⟩
            ⟨by norm_num, by norm_num⟩ ht.2.le
          dsimp only [g'] at hg'_zero
          linarith
      have := hmono ⟨hx.1, hxc⟩ ⟨by norm_num, le_refl _⟩ hxc
      linarith [hg_zero]
    · push Not at hxc
      have hanti_g : AntitoneOn g (Set.Icc (1 / 8) 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc (1 / 8) 1)
        · exact hg_cont.mono (Set.Icc_subset_Icc_left (by norm_num))
        · intro t ht
          rw [interior_Icc] at ht
          exact (hasDerivAt_f16 t (by linarith [ht.1]) ht.2).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          rw [(hasDerivAt_f16 t (by linarith [ht.1]) ht.2).deriv]
          have hanti := deriv_f16_antitone ⟨by norm_num, by norm_num⟩
            ⟨by linarith [ht.1], ht.2⟩ ht.1.le
          dsimp only [g'] at hg'_zero
          linarith
      have := hanti_g ⟨le_refl _, by norm_num⟩ ⟨hxc.le, hx.2⟩ hxc.le
      linarith [hg_zero]
  have hlog_neg : Real.log (343 / 368 : ℝ) ≤ 0 :=
    Real.log_nonpos (by norm_num) (by norm_num)
  have hmul_neg : x * Real.log (343 / 368 : ℝ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hx.1 hlog_neg
  unfold g at hle
  linarith

/-! ### 2. Elementary real integrals for simple and double real poles -/

lemma integrable_and_integral_simple_pole (d : ℝ) (hd : d ≠ 0) :
    Integrable (fun y : ℝ => d / (d ^ 2 + y ^ 2)) ∧
      ∫ y : ℝ, d / (d ^ 2 + y ^ 2) = if 0 < d then Real.pi else -Real.pi := by
  have hpos_case : ∀ c : ℝ, 0 < c →
      Integrable (fun y : ℝ => c / (c ^ 2 + y ^ 2)) ∧
        ∫ y : ℝ, c / (c ^ 2 + y ^ 2) = Real.pi := by
    intro c hc
    have hderiv : ∀ y : ℝ, HasDerivAt (fun t => Real.arctan (t / c)) (c / (c ^ 2 + y ^ 2)) y := by
      intro y
      have h1 : HasDerivAt (fun t => t / c) (1 / c) y := by
        simpa using (hasDerivAt_id y).div_const c
      have h2 := (Real.hasDerivAt_arctan (y / c)).comp y h1
      convert h2 using 1
      · ext t; rfl
      · have hne : c ^ 2 + y ^ 2 ≠ 0 := by positivity
        have hne2 : 1 + (y / c) ^ 2 ≠ 0 := by positivity
        field_simp
    have htop : Tendsto (fun t => Real.arctan (t / c)) atTop (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atTop_div_const hc)
    have hbot : Tendsto (fun t => Real.arctan (t / c)) atBot (𝓝 (-(Real.pi / 2))) :=
      (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atBot_div_const hc)
    have hint_pos : IntegrableOn (fun y : ℝ => c / (c ^ 2 + y ^ 2)) (Set.Ioi 0) :=
      integrableOn_Ioi_deriv_of_nonneg' (fun y _ => hderiv y) (fun y _ => by positivity) htop
    have hint_neg : IntegrableOn (fun y : ℝ => c / (c ^ 2 + y ^ 2)) (Set.Iic 0) := by
      have h1 : IntegrableOn (fun y : ℝ => c / (c ^ 2 + (-y) ^ 2)) (Set.Iio 0) := by
        have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
          (Homeomorph.neg ℝ).measurableEmbedding (s := Set.Ioi 0) (f := fun y => c / (c ^ 2 + y ^ 2))
        have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ioi 0 = Set.Iio 0 := by ext x; simp
        rw [hpre] at hcomp
        exact hcomp.mpr hint_pos
      have h2 : IntegrableOn (fun y : ℝ => c / (c ^ 2 + y ^ 2)) (Set.Iio 0) := by
        convert h1 using 1; ext y; ring_nf
      exact h2.congr_set_ae MeasureTheory.Iio_ae_eq_Iic.symm
    have hint : Integrable (fun y : ℝ => c / (c ^ 2 + y ^ 2)) := by
      rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
      exact hint_neg.union hint_pos
    refine ⟨hint, ?_⟩
    rw [integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop]
    ring
  rcases lt_or_gt_of_ne hd with hlt | hgt
  · have hc : 0 < -d := by linarith
    obtain ⟨hint, heq⟩ := hpos_case (-d) hc
    have hfun : (fun y : ℝ => d / (d ^ 2 + y ^ 2)) = fun y => -((-d) / ((-d) ^ 2 + y ^ 2)) := by
      ext y; ring
    rw [hfun, if_neg (not_lt.mpr hlt.le)]
    exact ⟨hint.neg, by rw [integral_neg, heq]⟩
  · rw [if_pos hgt]
    exact hpos_case d hgt

lemma integrable_and_integral_double_pole (d : ℝ) (hd : d ≠ 0) :
    Integrable (fun y : ℝ => (d ^ 2 - y ^ 2) / (d ^ 2 + y ^ 2) ^ 2) ∧
      ∫ y : ℝ, (d ^ 2 - y ^ 2) / (d ^ 2 + y ^ 2) ^ 2 = 0 := by
  have hd2 : 0 < d ^ 2 := sq_pos_of_ne_zero hd
  have hdom_int : Integrable (fun y : ℝ => (1 / |d|) * (|d| / (|d| ^ 2 + y ^ 2))) :=
    (integrable_and_integral_simple_pole |d| (abs_ne_zero.mpr hd)).1.const_mul (1 / |d|)
  have hcont : Continuous (fun y : ℝ => (d ^ 2 - y ^ 2) / (d ^ 2 + y ^ 2) ^ 2) :=
    (continuous_const.sub (continuous_id.pow 2)).div
      ((continuous_const.add (continuous_id.pow 2)).pow 2) (fun y => by
        have hpos : 0 < d ^ 2 + y ^ 2 := by linarith [sq_nonneg y]
        exact pow_ne_zero 2 hpos.ne')
  have hint : Integrable (fun y : ℝ => (d ^ 2 - y ^ 2) / (d ^ 2 + y ^ 2) ^ 2) := by
    refine hdom_int.mono' hcont.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    have hd2y2 : 0 < d ^ 2 + y ^ 2 := by linarith [sq_nonneg y]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (d ^ 2 + y ^ 2) ^ 2)]
    have hnum : |d ^ 2 - y ^ 2| ≤ d ^ 2 + y ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg y]
    have hsimp : (1 / |d|) * (|d| / (|d| ^ 2 + y ^ 2)) = 1 / (d ^ 2 + y ^ 2) := by
      have hne : |d| ≠ 0 := abs_ne_zero.mpr hd
      rw [sq_abs]
      field_simp
    rw [hsimp]
    calc |d ^ 2 - y ^ 2| / (d ^ 2 + y ^ 2) ^ 2
        ≤ (d ^ 2 + y ^ 2) / (d ^ 2 + y ^ 2) ^ 2 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = 1 / (d ^ 2 + y ^ 2) := by
          have : d ^ 2 + y ^ 2 ≠ 0 := by positivity
          field_simp
  have hderiv : ∀ y : ℝ, HasDerivAt (fun t => t / (d ^ 2 + t ^ 2))
      ((d ^ 2 - y ^ 2) / (d ^ 2 + y ^ 2) ^ 2) y := by
    intro y
    have h1 : HasDerivAt (fun t : ℝ => t) 1 y := hasDerivAt_id y
    have h2 : HasDerivAt (fun t : ℝ => d ^ 2 + t ^ 2) (2 * y) y := by
      simpa using ((hasDerivAt_pow 2 y).const_add (d ^ 2))
    have h3 := h1.div h2 (by positivity : d ^ 2 + y ^ 2 ≠ 0)
    convert h3 using 1
    ring
  have htop : Tendsto (fun t : ℝ => t / (d ^ 2 + t ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht, abs_of_pos (by positivity : 0 < d ^ 2 + t ^ 2)]
    rw [div_le_iff₀ (by positivity)]
    have : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
    nlinarith [sq_nonneg t, inv_pos.mpr ht]
  have hbot : Tendsto (fun t : ℝ => t / (d ^ 2 + t ^ 2)) atBot (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -((-t) / (d ^ 2 + (-t) ^ 2))) atBot (𝓝 (-0)) :=
      (htop.comp tendsto_neg_atBot_atTop).neg
    rw [neg_zero] at h1
    convert h1 using 1
    ext t; ring
  refine ⟨hint, ?_⟩
  rw [integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop, sub_self]

lemma re_inv_add_I_mul (d y : ℝ) :
    ((1 : ℂ) / ((d : ℂ) + Complex.I * (y : ℂ))).re = d / (d ^ 2 + y ^ 2) := by
  have hz : ((d : ℂ) + Complex.I * (y : ℂ)).re = d := by simp
  have hzi : ((d : ℂ) + Complex.I * (y : ℂ)).im = y := by simp
  rw [one_div, Complex.inv_re, Complex.normSq_apply, hz, hzi]
  ring

lemma re_inv_add_I_mul_sq (d y : ℝ) :
    ((1 : ℂ) / ((d : ℂ) + Complex.I * (y : ℂ)) ^ 2).re = (d ^ 2 - y ^ 2) / (d ^ 2 + y ^ 2) ^ 2 := by
  set z : ℂ := (d : ℂ) + Complex.I * (y : ℂ)
  have hre : (z ^ 2).re = d ^ 2 - y ^ 2 := by
    simp [z, sq, Complex.mul_re, Complex.mul_im]
  have him : (z ^ 2).im = 2 * d * y := by
    simp [z, sq, Complex.mul_re, Complex.mul_im]; ring
  rw [one_div, Complex.inv_re, Complex.normSq_apply, hre, him]
  ring

/-! ### 3. Algebraic partial fractions over ℚ for squared-root denominators -/

lemma eval2_finset_prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) (z : ℂ) :
    (∏ i ∈ s, f i).eval₂ (Rat.castHom ℂ) z = ∏ i ∈ s, (f i).eval₂ (Rat.castHom ℂ) z :=
  map_prod (Polynomial.eval₂RingHom (Rat.castHom ℂ) z) f s

lemma eval2_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) (z : ℂ) :
    (∑ i ∈ s, f i).eval₂ (Rat.castHom ℂ) z = ∑ i ∈ s, (f i).eval₂ (Rat.castHom ℂ) z :=
  map_sum (Polynomial.eval₂RingHom (Rat.castHom ℂ) z) f s

lemma isCoprime_X_sub_C_sq_prod (r : ℚ) (S : Finset ℚ) (hr : r ∉ S) :
    IsCoprime ((X - C r) ^ 2) (∏ s ∈ S, (X - C s) ^ 2) := by
  refine IsCoprime.prod_right fun s hs => ?_
  have hne : r ≠ s := fun h => hr (h ▸ hs)
  have h1 : IsCoprime (X - C r) (X - C s) :=
    Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))
  exact (h1.pow_left).pow_right

lemma partial_fraction_sq_prod (S : Finset ℚ) :
    ∀ P : Polynomial ℚ, (∀ k, 2 * S.card ≤ k → P.coeff k = 0) →
      ∃ A B : ℚ → ℚ,
        P = ∑ r ∈ S, (C (A r) * (X - C r) + C (B r)) * ∏ s ∈ S.erase r, (X - C s) ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro P hP
    refine ⟨0, 0, ?_⟩
    simp only [Finset.sum_empty]
    ext k
    exact hP k (by simp)
  | @insert r S' hr ih =>
    intro P hP
    set Q' : Polynomial ℚ := ∏ s ∈ S', (X - C s) ^ 2
    have hQ'_monic : Q'.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun s _ => (Polynomial.monic_X_sub_C s).pow 2
    have hQ'_deg : Q'.natDegree = 2 * S'.card := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun s _ => (Polynomial.monic_X_sub_C s).pow 2]
      simp [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_comm]
    have hcop := isCoprime_X_sub_C_sq_prod r S' hr
    obtain ⟨u, v, huv⟩ := hcop
    set D0 : Polynomial ℚ := (X - C r) ^ 2
    have hD0_monic : D0.Monic := (Polynomial.monic_X_sub_C r).pow 2
    have hD0_deg : D0.natDegree = 2 := by
      simp [D0, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
    set R : Polynomial ℚ := (P * v) %ₘ D0
    set q0 : Polynomial ℚ := (P * v) /ₘ D0
    have hdiv : R + D0 * q0 = P * v := Polynomial.modByMonic_add_div (P * v) D0
    have hR_deg : R.degree < D0.degree := Polynomial.degree_modByMonic_lt (P * v) hD0_monic
    have hR_coeff : ∀ k, 2 ≤ k → R.coeff k = 0 := by
      intro k hk
      apply Polynomial.coeff_eq_zero_of_degree_lt
      have hD0_deg' : D0.degree = 2 := by
        rw [Polynomial.degree_eq_natDegree hD0_monic.ne_zero, hD0_deg]; rfl
      rw [hD0_deg'] at hR_deg
      exact lt_of_lt_of_le hR_deg (WithBot.coe_le_coe.mpr hk)
    set ar : ℚ := R.coeff 1
    set br : ℚ := R.coeff 0 + ar * r
    have hR_eq : R = C ar * (X - C r) + C br := by
      ext k
      match k with
      | 0 => simp [ar, br, mul_sub]
      | 1 => simp [ar, br, mul_sub]
      | k + 2 =>
        rw [hR_coeff (k + 2) (by omega)]
        simp [mul_sub, Polynomial.coeff_C, Polynomial.coeff_X]
    set P' : Polynomial ℚ := P * u + q0 * Q'
    have hP_split : P = R * Q' + P' * D0 := by
      have h1 : P = P * (u * D0 + v * Q') := by rw [huv, mul_one]
      calc P = P * (u * D0 + v * Q') := h1
        _ = P * u * D0 + (P * v) * Q' := by ring
        _ = P * u * D0 + (R + D0 * q0) * Q' := by rw [hdiv]
        _ = R * Q' + (P * u + q0 * Q') * D0 := by ring
    have hP'_deg : ∀ k, 2 * S'.card ≤ k → P'.coeff k = 0 := by
      have hP_lt : ∀ k, 2 * (S'.card + 1) ≤ k → P.coeff k = 0 := by
        intro k hk; apply hP k; rw [Finset.card_insert_of_notMem hr]; omega
      have hRQ'_lt : ∀ k, 2 * (S'.card + 1) ≤ k → (R * Q').coeff k = 0 := by
        intro k hk
        rw [Polynomial.coeff_mul]
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [Finset.mem_antidiagonal] at hx
        by_cases hx1 : 2 ≤ x.1
        · rw [hR_coeff x.1 hx1, zero_mul]
        · have hx2 : Q'.natDegree < x.2 := by rw [hQ'_deg]; omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hx2, mul_zero]
      have hP'D0_lt : ∀ k, 2 * (S'.card + 1) ≤ k → (P' * D0).coeff k = 0 := by
        intro k hk
        have : P' * D0 = P - R * Q' := eq_sub_of_add_eq' hP_split.symm
        rw [this, Polynomial.coeff_sub, hP_lt k hk, hRQ'_lt k hk, sub_zero]
      by_cases hP'0 : P' = 0
      · intro k _; simp [hP'0]
      · have hdeg_lt : (P' * D0).natDegree < 2 * (S'.card + 1) := by
          by_contra hge
          push Not at hge
          have hne : (P' * D0).coeff (P' * D0).natDegree ≠ 0 :=
            Polynomial.leadingCoeff_ne_zero.mpr (mul_ne_zero hP'0 hD0_monic.ne_zero)
          exact hne (hP'D0_lt _ hge)
        rw [Polynomial.natDegree_mul hP'0 hD0_monic.ne_zero, hD0_deg] at hdeg_lt
        intro k hk
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    obtain ⟨A', B', hP'_eq⟩ := ih P' hP'_deg
    refine ⟨fun x => if x = r then ar else A' x, fun x => if x = r then br else B' x, ?_⟩
    rw [Finset.sum_insert hr]
    simp only [ite_true, Finset.erase_insert hr]
    rw [hP_split, hR_eq, hP'_eq, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsr : s ≠ r := fun h => hr (h ▸ hs)
    simp only [if_neg hsr]
    have herase : (insert r S').erase s = insert r (S'.erase s) := by
      ext x; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨h1, h2⟩ => h2.elim Or.inl (fun h => Or.inr ⟨h1, h⟩),
        fun h => h.elim (fun h => ⟨h ▸ hsr.symm, Or.inl h⟩) (fun ⟨h1, h2⟩ => ⟨h1, Or.inr h2⟩)⟩
    have hnotmem : r ∉ S'.erase s := fun h => hr (Finset.mem_of_mem_erase h)
    rw [herase, Finset.prod_insert hnotmem]
    ring

lemma partial_fraction_real_integral (S : Finset ℚ) (P : Polynomial ℚ)
    (a : ℝ) (hdeg : ∀ k, 2 * S.card ≤ k → P.coeff k = 0)
    (hside : (∀ r ∈ S, (r : ℝ) < a) ∨ (∀ r ∈ S, a < (r : ℝ))) :
    let Q : Polynomial ℚ := ∏ r ∈ S, (X - C r) ^ 2
    let f : ℝ → ℝ := fun y =>
      (P.eval₂ (Rat.castHom ℂ) ((a : ℂ) + Complex.I * (y : ℂ)) /
        Q.eval₂ (Rat.castHom ℂ) ((a : ℂ) + Complex.I * (y : ℂ))).re
    Integrable f ∧
      ∫ y : ℝ, f y =
        (if ∀ r ∈ S, (r : ℝ) < a then Real.pi else -Real.pi) *
          (if S.card = 0 then 0 else (P.coeff (2 * S.card - 1) : ℝ)) := by
  classical
  intro Q f
  by_cases hS0 : S = ∅
  · subst hS0
    have hP0 : P = 0 := by ext k; exact hdeg k (by simp)
    have hf0 : f = fun _ => 0 := by ext y; simp [f, hP0]
    rw [hf0]
    exact ⟨integrable_zero _ _ _, by simp⟩
  · have hScard : 1 ≤ S.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hS0)
    obtain ⟨A, B, hPeq⟩ := partial_fraction_sq_prod S P hdeg
    have hne_a : ∀ r ∈ S, a - (r : ℝ) ≠ 0 := by
      intro r hr
      rcases hside with hL | hR
      · linarith [hL r hr]
      · linarith [hR r hr]
    have hQ_ne : ∀ y : ℝ, Q.eval₂ (Rat.castHom ℂ) ((a : ℂ) + Complex.I * (y : ℂ)) ≠ 0 := by
      intro y
      simp only [Q, eval2_finset_prod, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
        Polynomial.eval₂_X, Polynomial.eval₂_C]
      refine Finset.prod_ne_zero_iff.mpr fun r hr => pow_ne_zero 2 ?_
      intro h0
      have hre := congr_arg Complex.re h0
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero,
        eq_ratCast, Complex.ratCast_re, Complex.zero_re] at hre
      exact hne_a r hr hre
    have hf_eq : ∀ y : ℝ, f y =
        ∑ r ∈ S, ((A r : ℝ) * ((a - (r : ℝ)) / ((a - (r : ℝ)) ^ 2 + y ^ 2)) +
          (B r : ℝ) * (((a - (r : ℝ)) ^ 2 - y ^ 2) / ((a - (r : ℝ)) ^ 2 + y ^ 2) ^ 2)) := by
      intro y
      set z : ℂ := (a : ℂ) + Complex.I * (y : ℂ)
      have hquot : P.eval₂ (Rat.castHom ℂ) z / Q.eval₂ (Rat.castHom ℂ) z =
          ∑ r ∈ S, ((A r : ℂ) * (1 / (z - (r : ℂ))) + (B r : ℂ) * (1 / (z - (r : ℂ)) ^ 2)) := by
        rw [hPeq, eval2_finset_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hQsplit : Q = (X - C r) ^ 2 * ∏ s ∈ S.erase r, (X - C s) ^ 2 :=
          (Finset.mul_prod_erase S (fun s => (X - C s) ^ 2) hr).symm
        have hQne := hQ_ne y
        rw [hQsplit, Polynomial.eval₂_mul] at hQne ⊢
        have h1ne : ((X - C r) ^ 2).eval₂ (Rat.castHom ℂ) z ≠ 0 := left_ne_zero_of_mul hQne
        have h2ne : (∏ s ∈ S.erase r, (X - C s) ^ 2).eval₂ (Rat.castHom ℂ) z ≠ 0 :=
          right_ne_zero_of_mul hQne
        rw [Polynomial.eval₂_mul, mul_div_mul_right _ _ h2ne]
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
          Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_pow, eq_ratCast]
        have hlin_ne : z - (r : ℂ) ≠ 0 := by
          intro h; apply h1ne
          simp [Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, h]
        field_simp
      dsimp only [f]
      rw [hquot, Complex.re_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hzsub : z - (r : ℂ) = ((a - (r : ℝ) : ℝ) : ℂ) + Complex.I * (y : ℂ) := by
        simp [z]; ring
      rw [hzsub, Complex.add_re]
      have hAr : ((A r : ℂ) * (1 / (((a - (r : ℝ) : ℝ) : ℂ) + Complex.I * y))).re =
          (A r : ℝ) * ((a - (r : ℝ)) / ((a - (r : ℝ)) ^ 2 + y ^ 2)) := by
        have : (A r : ℂ) = (((A r : ℝ) : ℂ)) := by norm_cast
        rw [this, Complex.re_ofReal_mul, re_inv_add_I_mul]
      have hBr : ((B r : ℂ) * (1 / (((a - (r : ℝ) : ℝ) : ℂ) + Complex.I * y) ^ 2)).re =
          (B r : ℝ) * (((a - (r : ℝ)) ^ 2 - y ^ 2) / ((a - (r : ℝ)) ^ 2 + y ^ 2) ^ 2) := by
        have : (B r : ℂ) = (((B r : ℝ) : ℂ)) := by norm_cast
        rw [this, Complex.re_ofReal_mul, re_inv_add_I_mul_sq]
      rw [hAr, hBr]
    have hcoeff_sum : P.coeff (2 * S.card - 1) = ∑ r ∈ S, A r := by
      rw [hPeq]
      change (Polynomial.lcoeff ℚ (2 * S.card - 1)) _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      set Qr : Polynomial ℚ := ∏ s ∈ S.erase r, (X - C s) ^ 2
      have hQr_monic : Qr.Monic :=
        Polynomial.monic_prod_of_monic _ _ fun s _ => (Polynomial.monic_X_sub_C s).pow 2
      have hQr_deg : Qr.natDegree = 2 * (S.card - 1) := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun s _ => (Polynomial.monic_X_sub_C s).pow 2]
        simp [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, Finset.card_erase_of_mem hr,
          mul_comm]
      change ((C (A r) * (X - C r) + C (B r)) * Qr).coeff (2 * S.card - 1) = A r
      rw [add_mul, Polynomial.coeff_add]
      have hterm2 : (C (B r) * Qr).coeff (2 * S.card - 1) = 0 := by
        rw [Polynomial.coeff_C_mul]
        have : Qr.coeff (2 * S.card - 1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [this, mul_zero]
      have hterm1 : (C (A r) * (X - C r) * Qr).coeff (2 * S.card - 1) = A r := by
        rw [mul_assoc, Polynomial.coeff_C_mul]
        have hmon : ((X - C r) * Qr).Monic := (Polynomial.monic_X_sub_C r).mul hQr_monic
        have hdeg1 : ((X - C r) * Qr).natDegree = 2 * S.card - 1 := by
          rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C r).ne_zero hQr_monic.ne_zero,
            Polynomial.natDegree_X_sub_C, hQr_deg]
          omega
        rw [← hdeg1, hmon.coeff_natDegree, mul_one]
      rw [hterm1, hterm2, add_zero]
    have hterm_int : ∀ r ∈ S,
        Integrable (fun y : ℝ =>
          (A r : ℝ) * ((a - (r : ℝ)) / ((a - (r : ℝ)) ^ 2 + y ^ 2)) +
          (B r : ℝ) * (((a - (r : ℝ)) ^ 2 - y ^ 2) / ((a - (r : ℝ)) ^ 2 + y ^ 2) ^ 2)) := by
      intro r hr
      exact ((integrable_and_integral_simple_pole (a - r) (hne_a r hr)).1.const_mul _).add
        ((integrable_and_integral_double_pole (a - r) (hne_a r hr)).1.const_mul _)
    have hsum_int : ∀ T : Finset ℚ,
        (∀ r ∈ T, Integrable (fun y : ℝ =>
          (A r : ℝ) * ((a - (r : ℝ)) / ((a - (r : ℝ)) ^ 2 + y ^ 2)) +
          (B r : ℝ) * (((a - (r : ℝ)) ^ 2 - y ^ 2) / ((a - (r : ℝ)) ^ 2 + y ^ 2) ^ 2))) →
        Integrable (fun y : ℝ => ∑ r ∈ T,
          ((A r : ℝ) * ((a - (r : ℝ)) / ((a - (r : ℝ)) ^ 2 + y ^ 2)) +
          (B r : ℝ) * (((a - (r : ℝ)) ^ 2 - y ^ 2) / ((a - (r : ℝ)) ^ 2 + y ^ 2) ^ 2))) ∧
        (∫ y : ℝ, ∑ r ∈ T,
          ((A r : ℝ) * ((a - (r : ℝ)) / ((a - (r : ℝ)) ^ 2 + y ^ 2)) +
          (B r : ℝ) * (((a - (r : ℝ)) ^ 2 - y ^ 2) / ((a - (r : ℝ)) ^ 2 + y ^ 2) ^ 2))) =
        ∑ r ∈ T, ∫ y : ℝ,
          ((A r : ℝ) * ((a - (r : ℝ)) / ((a - (r : ℝ)) ^ 2 + y ^ 2)) +
          (B r : ℝ) * (((a - (r : ℝ)) ^ 2 - y ^ 2) / ((a - (r : ℝ)) ^ 2 + y ^ 2) ^ 2)) := by
      intro T
      classical
      refine Finset.induction_on T ?_ ?_
      · intro _; simp [MeasureTheory.integrable_zero]
      · intro r T' hrT ih hAll
        have hhead := hAll r (Finset.mem_insert_self r T')
        have htail := ih fun s hs => hAll s (Finset.mem_insert_of_mem hs)
        have hfun : (fun y : ℝ => ∑ s ∈ insert r T',
            ((A s : ℝ) * ((a - (s : ℝ)) / ((a - (s : ℝ)) ^ 2 + y ^ 2)) +
            (B s : ℝ) * (((a - (s : ℝ)) ^ 2 - y ^ 2) / ((a - (s : ℝ)) ^ 2 + y ^ 2) ^ 2))) =
          (fun y : ℝ =>
            ((A r : ℝ) * ((a - (r : ℝ)) / ((a - (r : ℝ)) ^ 2 + y ^ 2)) +
            (B r : ℝ) * (((a - (r : ℝ)) ^ 2 - y ^ 2) / ((a - (r : ℝ)) ^ 2 + y ^ 2) ^ 2)) +
            ∑ s ∈ T',
              ((A s : ℝ) * ((a - (s : ℝ)) / ((a - (s : ℝ)) ^ 2 + y ^ 2)) +
              (B s : ℝ) * (((a - (s : ℝ)) ^ 2 - y ^ 2) / ((a - (s : ℝ)) ^ 2 + y ^ 2) ^ 2))) := by
          ext y; exact Finset.sum_insert hrT
        rw [hfun, Finset.sum_insert hrT]
        exact ⟨hhead.add htail.1, by rw [MeasureTheory.integral_add hhead htail.1, htail.2]⟩
    have hS_int := hsum_int S hterm_int
    have hf_eq' : f = fun y =>
        ∑ r ∈ S, ((A r : ℝ) * ((a - (r : ℝ)) / ((a - (r : ℝ)) ^ 2 + y ^ 2)) +
          (B r : ℝ) * (((a - (r : ℝ)) ^ 2 - y ^ 2) / ((a - (r : ℝ)) ^ 2 + y ^ 2) ^ 2)) :=
      funext hf_eq
    refine ⟨by rw [hf_eq']; exact hS_int.1, ?_⟩
    rw [hf_eq', hS_int.2]
    have hScard_ne : S.card ≠ 0 := by omega
    rw [if_neg hScard_ne, hcoeff_sum, Rat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have h1 := integrable_and_integral_simple_pole (a - r) (hne_a r hr)
    have h2 := integrable_and_integral_double_pole (a - r) (hne_a r hr)
    rw [integral_add (h1.1.const_mul _) (h2.1.const_mul _),
      integral_const_mul, integral_const_mul, h1.2, h2.2, mul_zero, add_zero]
    rcases hside with hL | hR
    · rw [if_pos hL, if_pos (sub_pos.mpr (hL r hr))]; ring
    · have hnotL : ¬ ∀ s ∈ S, (s : ℝ) < a := fun h =>
        not_lt.mpr (hR r hr).le (h r hr)
      rw [if_neg hnotL, if_neg (not_lt.mpr (sub_neg.mpr (hR r hr)).le)]; ring

/-! ### 4. Next-to-leading coefficient of monic linear/squared products -/

lemma coeff_X_mul_ite (p : Polynomial ℚ) (m : ℕ) :
    (X * p).coeff m = if 1 ≤ m then p.coeff (m - 1) else 0 := by
  cases m with
  | zero => simp
  | succ k => simp

lemma monic_prod_linear_sub_coeff (S : Finset ℕ) (g : ℕ → ℚ) :
    let p : Polynomial ℚ := ∏ k ∈ S, (X - C (g k))
    p.Monic ∧ p.natDegree = S.card ∧
      (1 ≤ S.card → p.coeff (S.card - 1) = - ∑ k ∈ S, g k) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨Polynomial.monic_one, by simp, fun h => by simp at h⟩
  | @insert a S' ha ih =>
    rcases ih with ⟨hm, hd, hc⟩
    set p' : Polynomial ℚ := ∏ k ∈ S', (X - C (g k))
    have hprod : (∏ k ∈ insert a S', (X - C (g k))) = (X - C (g a)) * p' :=
      Finset.prod_insert ha
    have hmon : ((X - C (g a)) * p').Monic := (Polynomial.monic_X_sub_C _).mul hm
    have hdeg : ((X - C (g a)) * p').natDegree = (insert a S').card := by
      rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C _).ne_zero hm.ne_zero,
        Polynomial.natDegree_X_sub_C, hd, Finset.card_insert_of_notMem ha]; omega
    refine ⟨by rwa [hprod], by rwa [hprod], fun _ => ?_⟩
    rw [hprod, Finset.card_insert_of_notMem ha, Nat.add_sub_cancel, Finset.sum_insert ha]
    rw [sub_mul, Polynomial.coeff_sub, coeff_X_mul_ite, Polynomial.coeff_C_mul]
    by_cases hS'0 : S'.card = 0
    · have hS'empty : S' = ∅ := Finset.card_eq_zero.mp hS'0
      subst hS'empty
      simp [p']
    · have h1 : p'.coeff (S'.card - 1) = - ∑ k ∈ S', g k := hc (by omega)
      have h2 : p'.coeff S'.card = 1 := by rw [← hd]; exact hm.coeff_natDegree
      rw [if_pos (by omega : 1 ≤ S'.card), h1, h2]
      ring

lemma monic_prod_sq_sub_coeff (S : Finset ℕ) (g : ℕ → ℚ) :
    let p : Polynomial ℚ := ∏ k ∈ S, (X - C (g k)) ^ 2
    p.Monic ∧ p.natDegree = 2 * S.card ∧
      (1 ≤ S.card → p.coeff (2 * S.card - 1) = - 2 * ∑ k ∈ S, g k) := by
  classical
  have hlin := monic_prod_linear_sub_coeff S g
  set q : Polynomial ℚ := ∏ k ∈ S, (X - C (g k))
  have hsq : (∏ k ∈ S, (X - C (g k)) ^ 2) = q * q := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => sq _
  rw [hsq]
  refine ⟨hlin.1.mul hlin.1, ?_, fun hS => ?_⟩
  · rw [Polynomial.natDegree_mul hlin.1.ne_zero hlin.1.ne_zero, hlin.2.1]; omega
  · rw [Polynomial.coeff_mul]
    have hsum : ∑ x ∈ Finset.antidiagonal (2 * S.card - 1), q.coeff x.1 * q.coeff x.2 =
        q.coeff S.card * q.coeff (S.card - 1) + q.coeff (S.card - 1) * q.coeff S.card := by
      have hsub : ({(S.card, S.card - 1), (S.card - 1, S.card)} : Finset (ℕ × ℕ)) ⊆
          Finset.antidiagonal (2 * S.card - 1) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_antidiagonal]
        rcases hx with rfl | rfl <;> omega
      rw [← Finset.sum_subset hsub]
      · have hne : (S.card, S.card - 1) ≠ (S.card - 1, S.card) := by
          intro h; have := congr_arg Prod.fst h; omega
        rw [Finset.sum_pair hne]
      · intro x hx hxnot
        rw [Finset.mem_antidiagonal] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxnot
        by_cases hx1 : S.card < x.1
        · have hq1 : q.coeff x.1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hlin.2.1]; exact hx1)
          rw [hq1, zero_mul]
        · by_cases hx2 : S.card < x.2
          · have hq2 : q.coeff x.2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hlin.2.1]; exact hx2)
            rw [hq2, mul_zero]
          · exfalso
            have : (x.1 = S.card ∧ x.2 = S.card - 1) ∨ (x.1 = S.card - 1 ∧ x.2 = S.card) := by omega
            rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hxnot.1 (Prod.ext h1 h2)
            · exact hxnot.2 (Prod.ext h1 h2)
    rw [hsum]
    have hlead : q.coeff S.card = 1 := by rw [← hlin.2.1]; exact hlin.1.coeff_natDegree
    rw [hlead, hlin.2.2 hS]
    ring

/-! ### 5. Proof of partial_beta_real_integral (§3.1) -/

def QL (j : ℕ) : Polynomial ℚ :=
  ∏ k ∈ Finset.range (j + 1), (X + C (1 / 2 : ℚ) - C (k : ℚ)) ^ 2

def QR (n j : ℕ) : Polynomial ℚ :=
  ∏ k ∈ Finset.Ico j n, (X - C (k : ℚ)) ^ 2

def Lnum (n j : ℕ) (i : Fin 2) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (j + 1),
    (C (b n i k) + (X - C (k : ℚ)) * C (c n i k)) *
      ((∏ r ∈ Finset.range k, (X + C (1 / 2 : ℚ) - C (r : ℚ)) ^ 2) *
        (∏ r ∈ Finset.Ico k j, (X - C (r : ℚ)) ^ 2))

def Rnum (n j : ℕ) (i : Fin 2) : Polynomial ℚ :=
  ∑ k ∈ Finset.Ico (j + 1) (n + 1),
    (C (b n i k) + (X - C (k : ℚ)) * C (c n i k)) *
      ((∏ r ∈ Finset.Ico (j + 1) k, (X + C (1 / 2 : ℚ) - C (r : ℚ)) ^ 2) *
        (∏ r ∈ Finset.Ico k n, (X - C (r : ℚ)) ^ 2))

lemma N_split_LR (n j : ℕ) (i : Fin 2) (hj : j ≤ n) :
    N n i = Lnum n j i * QR n j + Rnum n j i * QL j := by
  rw [← interpolation_identity n i]
  unfold repPoly
  have hfin : (∑ k : Fin (n + 1),
      (C ((interp n i).1 k) + (X - C ((k : ℕ) : ℚ)) * C ((interp n i).2 k)) * V n k) =
      ∑ k ∈ Finset.range (n + 1),
        (C (b n i k) + (X - C (k : ℚ)) * C (c n i k)) * V n k := by
    rw [← Fin.sum_univ_eq_sum_range (fun k =>
      (C (b n i k) + (X - C (k : ℚ)) * C (c n i k)) * V n k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [b, c, k.isLt]
  rw [hfin]
  have hsplit := (Finset.sum_range_add_sum_Ico
    (fun k => (C (b n i k) + (X - C (k : ℚ)) * C (c n i k)) * V n k)
    (by omega : j + 1 ≤ n + 1)).symm
  rw [hsplit]
  congr 1
  · unfold Lnum QR
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    unfold V
    have hIco : (∏ r ∈ Finset.Ico k n, (X - C (r : ℚ)) ^ 2) =
        (∏ r ∈ Finset.Ico k j, (X - C (r : ℚ)) ^ 2) *
          (∏ r ∈ Finset.Ico j n, (X - C (r : ℚ)) ^ 2) :=
      (Finset.prod_Ico_consecutive _ hkj hj).symm
    rw [hIco]; ring
  · unfold Rnum QL
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hjk : j + 1 ≤ k := (Finset.mem_Ico.mp hk).1
    unfold V
    have hrange : (∏ r ∈ Finset.range k, (X + C (1 / 2 : ℚ) - C (r : ℚ)) ^ 2) =
        (∏ r ∈ Finset.range (j + 1), (X + C (1 / 2 : ℚ) - C (r : ℚ)) ^ 2) *
          (∏ r ∈ Finset.Ico (j + 1) k, (X + C (1 / 2 : ℚ) - C (r : ℚ)) ^ 2) := by
      rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
      exact (Finset.prod_Ico_consecutive _ (Nat.zero_le _) hjk).symm
    rw [hrange]; ring

lemma PL_deg_and_coeff (n j : ℕ) (i : Fin 2) :
    let CL : ℚ := ∑ k ∈ Finset.range (j + 1), c n i k
    let PL : Polynomial ℚ := (X - C ((j : ℚ) - 1 / 4)) * Lnum n j i - C CL * QL j
    (∀ m, 2 * (j + 1) ≤ m → PL.coeff m = 0) ∧
      PL.coeff (2 * j + 1) = partialBeta n j i := by
  intro CL PL
  have hQL_eq : QL j = ∏ r ∈ Finset.range (j + 1), (X - C ((r : ℚ) - 1 / 2)) ^ 2 := by
    unfold QL
    refine Finset.prod_congr rfl fun r _ => ?_
    congr 1; rw [map_sub]; ring
  have hQL_props := monic_prod_sq_sub_coeff (Finset.range (j + 1)) (fun r : ℕ => (r : ℚ) - 1 / 2)
  rw [← hQL_eq, Finset.card_range] at hQL_props
  have hsum_range : ∀ m : ℕ, ∑ r ∈ Finset.range m, (r : ℚ) = (m : ℚ) * ((m : ℚ) - 1) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hQL_coeff : (QL j).coeff (2 * j + 1) = -((j : ℚ) ^ 2 - 1) := by
    have h1 := hQL_props.2.2 (by omega)
    rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega] at h1
    rw [h1, Finset.sum_sub_distrib, hsum_range (j + 1), Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    push_cast; ring
  have hPL_sum : PL = ∑ k ∈ Finset.range (j + 1),
      ((X - C ((j : ℚ) - 1 / 4)) * (C (b n i k) + (X - C (k : ℚ)) * C (c n i k)) *
        ((∏ r ∈ Finset.range k, (X - C ((r : ℚ) - 1 / 2)) ^ 2) *
          (∏ r ∈ Finset.Ico k j, (X - C (r : ℚ)) ^ 2)) -
        C (c n i k) * QL j) := by
    unfold PL Lnum CL
    rw [Finset.mul_sum, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : (∏ r ∈ Finset.range k, (X + C (1 / 2 : ℚ) - C (r : ℚ)) ^ 2) =
        ∏ r ∈ Finset.range k, (X - C ((r : ℚ) - 1 / 2)) ^ 2 := by
      refine Finset.prod_congr rfl fun r _ => ?_
      congr 1; rw [map_sub]; ring
    rw [h1]; ring
  have hterm : ∀ k ∈ Finset.range (j + 1),
      let Wk : Polynomial ℚ :=
        (∏ r ∈ Finset.range k, (X - C ((r : ℚ) - 1 / 2)) ^ 2) *
          (∏ r ∈ Finset.Ico k j, (X - C (r : ℚ)) ^ 2)
      let Tk : Polynomial ℚ :=
        (X - C ((j : ℚ) - 1 / 4)) * (C (b n i k) + (X - C (k : ℚ)) * C (c n i k)) * Wk -
          C (c n i k) * QL j
      (∀ m, 2 * (j + 1) ≤ m → Tk.coeff m = 0) ∧
        Tk.coeff (2 * j + 1) = b n i k - 3 / 4 * c n i k := by
    intro k hk Wk Tk
    have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    set W1 : Polynomial ℚ := ∏ r ∈ Finset.range k, (X - C ((r : ℚ) - 1 / 2)) ^ 2
    set W2 : Polynomial ℚ := ∏ r ∈ Finset.Ico k j, (X - C (r : ℚ)) ^ 2
    have hW1 := monic_prod_sq_sub_coeff (Finset.range k) (fun r : ℕ => (r : ℚ) - 1 / 2)
    have hW2 := monic_prod_sq_sub_coeff (Finset.Ico k j) (fun r : ℕ => (r : ℚ))
    rw [Finset.card_range] at hW1
    rw [Nat.card_Ico] at hW2
    have hWk_monic : Wk.Monic := hW1.1.mul hW2.1
    have hWk_deg : Wk.natDegree = 2 * j := by
      rw [Polynomial.natDegree_mul hW1.1.ne_zero hW2.1.ne_zero, hW1.2.1, hW2.2.1]; omega
    have hWk_lead : Wk.coeff (2 * j) = 1 := by rw [← hWk_deg]; exact hWk_monic.coeff_natDegree
    have hWk_sub : 1 ≤ j → Wk.coeff (2 * j - 1) = (k : ℚ) - (j : ℚ) * ((j : ℚ) - 1) := by
      intro hj1
      have hmul : Wk.coeff (2 * j - 1) =
          (if k = j then 0 else W1.coeff (2 * k) * W2.coeff (2 * (j - k) - 1)) +
            (if k = 0 then 0 else W1.coeff (2 * k - 1) * W2.coeff (2 * (j - k))) := by
        by_cases hk0 : k = 0
        · subst hk0
          have hkj_ne : (0 : ℕ) ≠ j := by omega
          have hW1_eq : W1 = 1 := by simp [W1]
          have hWk_eq : Wk = W2 := by
            dsimp only [Wk, W2]
            rw [show (∏ r ∈ Finset.range 0, (X - C ((r : ℚ) - 1 / 2)) ^ 2) = 1 by simp, one_mul]
          rw [if_neg hkj_ne, if_pos rfl, add_zero, hW1_eq, hWk_eq]; simp
        · by_cases hkj_eq : k = j
          · subst hkj_eq
            have hW2_eq : W2 = 1 := by simp [W2]
            have hWk_eq : Wk = W1 := by
              dsimp only [Wk, W1]
              rw [show (∏ r ∈ Finset.Ico k k, (X - C (r : ℚ)) ^ 2) = 1 by simp, mul_one]
            rw [if_pos rfl, if_neg hk0, zero_add, hW2_eq, hWk_eq]; simp
          · dsimp only [Wk]
            rw [Polynomial.coeff_mul]
            have hsub : ({(2 * k, 2 * (j - k) - 1), (2 * k - 1, 2 * (j - k))} : Finset (ℕ × ℕ)) ⊆
                Finset.antidiagonal (2 * j - 1) := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rw [Finset.mem_antidiagonal]
              rcases hx with rfl | rfl <;> omega
            rw [if_neg hkj_eq, if_neg hk0, ← Finset.sum_subset hsub]
            · have hne : (2 * k, 2 * (j - k) - 1) ≠ (2 * k - 1, 2 * (j - k)) := by
                intro h; have := congr_arg Prod.fst h; omega
              rw [Finset.sum_pair hne]
            · intro x hx hxnot
              rw [Finset.mem_antidiagonal] at hx
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxnot
              by_cases hx1 : 2 * k < x.1
              · have h0 : W1.coeff x.1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hW1.2.1]; exact hx1)
                rw [h0, zero_mul]
              · by_cases hx2 : 2 * (j - k) < x.2
                · have h0 : W2.coeff x.2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hW2.2.1]; exact hx2)
                  rw [h0, mul_zero]
                · exfalso
                  have : (x.1 = 2 * k ∧ x.2 = 2 * (j - k) - 1) ∨
                      (x.1 = 2 * k - 1 ∧ x.2 = 2 * (j - k)) := by omega
                  rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact hxnot.1 (Prod.ext h1 h2)
                  · exact hxnot.2 (Prod.ext h1 h2)
      rw [hmul]
      have h1_lead : W1.coeff (2 * k) = 1 := by rw [← hW1.2.1]; exact hW1.1.coeff_natDegree
      have h2_lead : W2.coeff (2 * (j - k)) = 1 := by rw [← hW2.2.1]; exact hW2.1.coeff_natDegree
      have hsum_Ico : ∑ r ∈ Finset.Ico k j, (r : ℚ) =
          (j : ℚ) * ((j : ℚ) - 1) / 2 - (k : ℚ) * ((k : ℚ) - 1) / 2 := by
        have h := Finset.sum_range_add_sum_Ico (fun r : ℕ => (r : ℚ)) hkj
        rw [hsum_range k, hsum_range j] at h
        linarith
      by_cases hk0 : k = 0
      · subst hk0
        have hkj_ne : (0 : ℕ) ≠ j := by omega
        rw [if_neg hkj_ne, if_pos rfl, add_zero, h1_lead, one_mul, hW2.2.2 (by omega), hsum_Ico]
        simp; ring
      · by_cases hkj_eq : k = j
        · subst hkj_eq
          rw [if_pos rfl, if_neg hk0, zero_add, h2_lead, mul_one, hW1.2.2 (by omega)]
          simp [Finset.sum_sub_distrib, hsum_range k, nsmul_eq_mul]
          ring
        · rw [if_neg hkj_eq, if_neg hk0, h1_lead, one_mul, h2_lead, mul_one,
            hW1.2.2 (by omega), hW2.2.2 (by omega),
            Finset.sum_sub_distrib, hsum_range k, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, hsum_Ico]
          ring
    set q2 : Polynomial ℚ :=
      (X - C ((j : ℚ) - 1 / 4)) * (C (b n i k) + (X - C (k : ℚ)) * C (c n i k))
    have hq2_eq : q2 = C (c n i k) * X ^ 2 +
        C (b n i k - ((k : ℚ) + (j : ℚ) - 1 / 4) * c n i k) * X +
        C (-((j : ℚ) - 1 / 4) * (b n i k - (k : ℚ) * c n i k)) := by
      dsimp only [q2]
      simp only [map_sub, map_add, map_mul, map_neg]
      ring
    have hTk_coeff : ∀ m : ℕ, 2 * (j + 1) ≤ m → Tk.coeff m = 0 := by
      intro m hm
      dsimp only [Tk]
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      have hq2_mul : (q2 * Wk).coeff m =
          c n i k * Wk.coeff (m - 2) +
            (b n i k - ((k : ℚ) + (j : ℚ) - 1 / 4) * c n i k) * Wk.coeff (m - 1) +
            (-((j : ℚ) - 1 / 4) * (b n i k - (k : ℚ) * c n i k)) * Wk.coeff m := by
        rw [hq2_eq, add_mul, add_mul, Polynomial.coeff_add, Polynomial.coeff_add,
          mul_assoc, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', coeff_X_mul_ite]
        rw [if_pos (by omega : 2 ≤ m), if_pos (by omega : 1 ≤ m)]
      rw [hq2_mul]
      have h1 : Wk.coeff (m - 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have h2 : Wk.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h1, h2, mul_zero, mul_zero, add_zero, add_zero]
      by_cases hm_eq : m = 2 * j + 2
      · subst hm_eq
        have hQL_lead : (QL j).coeff (2 * j + 2) = 1 := by
          rw [show 2 * j + 2 = 2 * (j + 1) by omega, ← hQL_props.2.1]
          exact hQL_props.1.coeff_natDegree
        rw [show 2 * j + 2 - 2 = 2 * j by omega, hWk_lead, hQL_lead]; ring
      · have h3 : Wk.coeff (m - 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have h4 : (QL j).coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hQL_props.2.1]; omega)
        rw [h3, h4]; ring
    refine ⟨hTk_coeff, ?_⟩
    dsimp only [Tk]
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, hQL_coeff]
    have hq2_mul : (q2 * Wk).coeff (2 * j + 1) =
        c n i k * (if 1 ≤ j then Wk.coeff (2 * j - 1) else 0) +
          (b n i k - ((k : ℚ) + (j : ℚ) - 1 / 4) * c n i k) * Wk.coeff (2 * j) +
          (-((j : ℚ) - 1 / 4) * (b n i k - (k : ℚ) * c n i k)) * Wk.coeff (2 * j + 1) := by
      rw [hq2_eq, add_mul, add_mul, Polynomial.coeff_add, Polynomial.coeff_add,
        mul_assoc, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', coeff_X_mul_ite]
      rw [if_pos (by omega : 1 ≤ 2 * j + 1), show 2 * j + 1 - 1 = 2 * j by omega]
      by_cases hj1 : 1 ≤ j
      · rw [if_pos (by omega : 2 ≤ 2 * j + 1), if_pos hj1, show 2 * j + 1 - 2 = 2 * j - 1 by omega]
      · rw [if_neg (by omega : ¬ 2 ≤ 2 * j + 1), if_neg hj1]
    have hWk_hi : Wk.coeff (2 * j + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hWk_deg]; omega)
    rw [hq2_mul, hWk_lead, hWk_hi]
    by_cases hj1 : 1 ≤ j
    · rw [if_pos hj1, hWk_sub hj1]; ring
    · rw [if_neg hj1]
      have hj0 : j = 0 := by omega
      have hk0 : k = 0 := by omega
      subst hj0; subst hk0
      push_cast; ring
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [hPL_sum]
    change (Polynomial.lcoeff ℚ m) _ = _
    rw [map_sum]
    exact Finset.sum_eq_zero fun k hk => (hterm k hk).1 m hm
  · rw [hPL_sum]
    change (Polynomial.lcoeff ℚ (2 * j + 1)) _ = _
    rw [map_sum]
    unfold partialBeta
    exact Finset.sum_congr rfl fun k hk => (hterm k hk).2

lemma total_num_deg_and_coeff (n j : ℕ) (i : Fin 2) (hn : 1 ≤ n) (hj : j ≤ n) :
    let uQ : ℚ := if i = 0 then 0 else 1
    let vQ : ℚ := if i = 0 then 1 else -3 * (n : ℚ) ^ 2 - 5 * (n : ℚ) + (j : ℚ) - 2
    let Tot : Polynomial ℚ := (X - C ((j : ℚ) - 1 / 4)) * N n i - C uQ * (QL j * QR n j)
    (∀ m, 2 * (n + 1) ≤ m → Tot.coeff m = 0) ∧
      Tot.coeff (2 * n + 1) = vQ - ((j : ℚ) - 1 / 4) * uQ := by
  intro uQ vQ Tot
  have hQL_eq : QL j = ∏ r ∈ Finset.range (j + 1), (X - C ((r : ℚ) - 1 / 2)) ^ 2 := by
    unfold QL; refine Finset.prod_congr rfl fun r _ => ?_; congr 1; rw [map_sub]; ring
  have hQL := monic_prod_sq_sub_coeff (Finset.range (j + 1)) (fun r : ℕ => (r : ℚ) - 1 / 2)
  rw [← hQL_eq, Finset.card_range] at hQL
  have hQR := monic_prod_sq_sub_coeff (Finset.Ico j n) (fun r : ℕ => (r : ℚ))
  rw [show (∏ k ∈ Finset.Ico j n, (X - C (k : ℚ)) ^ 2) = QR n j from rfl, Nat.card_Ico] at hQR
  have hQ_monic : (QL j * QR n j).Monic := hQL.1.mul hQR.1
  have hQ_deg : (QL j * QR n j).natDegree = 2 * (n + 1) := by
    rw [Polynomial.natDegree_mul hQL.1.ne_zero hQR.1.ne_zero, hQL.2.1, hQR.2.1]; omega
  have hsum_range : ∀ m : ℕ, ∑ r ∈ Finset.range m, (r : ℚ) = (m : ℚ) * ((m : ℚ) - 1) / 2 := by
    intro m; induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hQ_sub : (QL j * QR n j).coeff (2 * n + 1) = -((n : ℚ) ^ 2 - (n : ℚ) + (j : ℚ) - 1) := by
    have hQL_sub : (QL j).coeff (2 * j + 1) = -((j : ℚ) ^ 2 - 1) := by
      have h1 := hQL.2.2 (by omega)
      rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega] at h1
      rw [h1, Finset.sum_sub_distrib, hsum_range (j + 1), Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]; push_cast; ring
    have hQL_lead : (QL j).coeff (2 * j + 2) = 1 := by
      rw [show 2 * j + 2 = 2 * (j + 1) by omega, ← hQL.2.1]; exact hQL.1.coeff_natDegree
    have hQR_lead : (QR n j).coeff (2 * (n - j)) = 1 := by
      rw [← hQR.2.1]; exact hQR.1.coeff_natDegree
    by_cases hjn : j = n
    · subst hjn
      have hQR1 : QR j j = 1 := by simp [QR]
      rw [hQR1, mul_one, hQL_sub]; ring
    · have hQR_sub : (QR n j).coeff (2 * (n - j) - 1) = -((n : ℚ) * ((n : ℚ) - 1) - (j : ℚ) * ((j : ℚ) - 1)) := by
        rw [hQR.2.2 (by omega)]
        have h := Finset.sum_range_add_sum_Ico (fun r : ℕ => (r : ℚ)) hj
        rw [hsum_range j, hsum_range n] at h
        linarith
      rw [Polynomial.coeff_mul]
      have hsub : ({(2 * j + 2, 2 * (n - j) - 1), (2 * j + 1, 2 * (n - j))} : Finset (ℕ × ℕ)) ⊆
          Finset.antidiagonal (2 * n + 1) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_antidiagonal]
        rcases hx with rfl | rfl <;> omega
      rw [← Finset.sum_subset hsub]
      · have hne : (2 * j + 2, 2 * (n - j) - 1) ≠ (2 * j + 1, 2 * (n - j)) := by
          intro h; have := congr_arg Prod.fst h; omega
        rw [Finset.sum_pair hne, hQL_lead, hQR_sub, hQL_sub, hQR_lead]; ring
      · intro x hx hxnot
        rw [Finset.mem_antidiagonal] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxnot
        by_cases hx1 : 2 * j + 2 < x.1
        · have h0 : (QL j).coeff x.1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hQL.2.1]; omega)
          rw [h0, zero_mul]
        · by_cases hx2 : 2 * (n - j) < x.2
          · have h0 : (QR n j).coeff x.2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hQR.2.1]; omega)
            rw [h0, mul_zero]
          · exfalso
            have : (x.1 = 2 * j + 2 ∧ x.2 = 2 * (n - j) - 1) ∨
                (x.1 = 2 * j + 1 ∧ x.2 = 2 * (n - j)) := by omega
            rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hxnot.1 (Prod.ext h1 h2)
            · exact hxnot.2 (Prod.ext h1 h2)
  have hP := monic_prod_linear_sub_coeff (Finset.Icc (n + 1) (3 * n)) (fun k : ℕ => (k : ℚ))
  rw [show (∏ k ∈ Finset.Icc (n + 1) (3 * n), (X - C (k : ℚ))) = P n from rfl, Nat.card_Icc,
    show 3 * n + 1 - (n + 1) = 2 * n by omega] at hP
  fin_cases i
  · -- i = 0
    have hTot : Tot = (X - C ((j : ℚ) - 1 / 4)) * P n := by simp [Tot, uQ, N]
    have hmon : Tot.Monic := by rw [hTot]; exact (Polynomial.monic_X_sub_C _).mul hP.1
    have hdeg : Tot.natDegree = 2 * n + 1 := by
      rw [hTot, Polynomial.natDegree_mul (Polynomial.monic_X_sub_C _).ne_zero hP.1.ne_zero,
        Polynomial.natDegree_X_sub_C, hP.2.1]; omega
    refine ⟨fun m hm => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), ?_⟩
    rw [← hdeg, hmon.coeff_natDegree]
    simp [vQ, uQ]
  · -- i = 1
    have hN1_eq : N n 1 = ∏ k ∈ Finset.Icc (n + 1) (3 * n + 1), (X - C (k : ℚ)) := by
      unfold N P
      simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
      have hsplit : Finset.Icc (n + 1) (3 * n + 1) = insert (3 * n + 1) (Finset.Icc (n + 1) (3 * n)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.prod_insert (by simp)]
      push_cast; rfl
    have hN1 := monic_prod_linear_sub_coeff (Finset.Icc (n + 1) (3 * n + 1)) (fun k : ℕ => (k : ℚ))
    rw [← hN1_eq, Nat.card_Icc, show 3 * n + 1 + 1 - (n + 1) = 2 * n + 1 by omega] at hN1
    have hXN1_mon : ((X - C ((j : ℚ) - 1 / 4)) * N n 1).Monic :=
      (Polynomial.monic_X_sub_C _).mul hN1.1
    have hXN1_deg : ((X - C ((j : ℚ) - 1 / 4)) * N n 1).natDegree = 2 * (n + 1) := by
      rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C _).ne_zero hN1.1.ne_zero,
        Polynomial.natDegree_X_sub_C, hN1.2.1]; omega
    have hTot : Tot = (X - C ((j : ℚ) - 1 / 4)) * N n 1 - QL j * QR n j := by
      simp [Tot, uQ]
    refine ⟨fun m hm => ?_, ?_⟩
    · rw [hTot, Polynomial.coeff_sub]
      by_cases hm_eq : m = 2 * (n + 1)
      · subst hm_eq
        have h1 : ((X - C ((j : ℚ) - 1 / 4)) * N n 1).coeff (2 * (n + 1)) = 1 := by
          rw [← hXN1_deg]; exact hXN1_mon.coeff_natDegree
        have h2 : (QL j * QR n j).coeff (2 * (n + 1)) = 1 := by
          rw [← hQ_deg]; exact hQ_monic.coeff_natDegree
        rw [h1, h2, sub_self]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]
    · rw [hTot, Polynomial.coeff_sub, hQ_sub, sub_mul, Polynomial.coeff_sub,
        coeff_X_mul_ite, if_pos (by omega : 1 ≤ 2 * n + 1),
        show 2 * n + 1 - 1 = 2 * n by omega, Polynomial.coeff_C_mul]
      have hN1_lead : (N n 1).coeff (2 * n + 1) = 1 := by
        rw [← hN1.2.1]; exact hN1.1.coeff_natDegree
      have hN1_sub : (N n 1).coeff (2 * n) = -((2 * (n : ℚ) + 1) ^ 2) := by
        have h1 := hN1.2.2 (by omega)
        rw [show 2 * n + 1 - 1 = 2 * n by omega] at h1
        rw [h1]
        have hIcc_eq : Finset.Icc (n + 1) (3 * n + 1) = Finset.Ico (n + 1) (3 * n + 2) := rfl
        rw [hIcc_eq]
        have h := Finset.sum_range_add_sum_Ico (fun r : ℕ => (r : ℚ)) (by omega : n + 1 ≤ 3 * n + 2)
        rw [hsum_range (n + 1), hsum_range (3 * n + 2)] at h
        push_cast at h; linarith
      rw [hN1_lead, hN1_sub]
      simp [vQ, uQ]
      ring

lemma partialBeta_at_n (n : ℕ) (i : Fin 2) (hn : 1 ≤ n) :
    (partialBeta n n i : ℝ) = vInf n n i - lineA n * uInf i := by
  have hsplit := N_split_LR n n i (le_refl n)
  have hQR1 : QR n n = 1 := by simp [QR]
  have hRnum0 : Rnum n n i = 0 := by simp [Rnum]
  rw [hQR1, mul_one, hRnum0, zero_mul, add_zero] at hsplit
  have hPL := PL_deg_and_coeff n n i
  have hTot := total_num_deg_and_coeff n n i hn (le_refl n)
  rw [hQR1, mul_one, hsplit] at hTot
  set CL : ℚ := ∑ k ∈ Finset.range (n + 1), c n i k
  set uQ : ℚ := if i = 0 then 0 else 1
  have hCL_eq : CL = uQ := by
    have hdiff : ((X - C ((n : ℚ) - 1 / 4)) * Lnum n n i - C CL * QL n).coeff (2 * (n + 1)) = 0 :=
      hPL.1 (2 * (n + 1)) (le_refl _)
    have hdiff2 : ((X - C ((n : ℚ) - 1 / 4)) * Lnum n n i - C uQ * QL n).coeff (2 * (n + 1)) = 0 :=
      hTot.1 (2 * (n + 1)) (le_refl _)
    have hQL_eq : QL n = ∏ r ∈ Finset.range (n + 1), (X - C ((r : ℚ) - 1 / 2)) ^ 2 := by
      unfold QL; refine Finset.prod_congr rfl fun r _ => ?_; congr 1; rw [map_sub]; ring
    have hQL := monic_prod_sq_sub_coeff (Finset.range (n + 1)) (fun r : ℕ => (r : ℚ) - 1 / 2)
    rw [← hQL_eq, Finset.card_range] at hQL
    have hQL_lead : (QL n).coeff (2 * (n + 1)) = 1 := by
      rw [← hQL.2.1]; exact hQL.1.coeff_natDegree
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, hQL_lead, mul_one] at hdiff hdiff2
    linarith
  have heq : partialBeta n n i =
      (if i = 0 then (1 : ℚ) else -3 * (n : ℚ) ^ 2 - 5 * (n : ℚ) + (n : ℚ) - 2) -
        ((n : ℚ) - 1 / 4) * uQ := by
    rw [← hPL.2, hCL_eq]
    exact hTot.2
  rw [heq]
  unfold vInf lineA uInf
  fin_cases i <;> simp [uQ] <;> push_cast <;> ring

/-- Preparation §3.1, real-integral route; no contour theorem. -/
theorem partial_beta_real_integral (n j : ℕ) (i : Fin 2) (hn : 1 ≤ n) (hj : j < n) :
    MeasureTheory.Integrable (Jreal n j i) ∧
      (partialBeta n j i : ℝ) = (vInf n j i - lineA j*uInf i)/2 +
        (1/(2*Real.pi)) * ∫ y : ℝ, Jreal n j i y := by
  set CL : ℚ := ∑ k ∈ Finset.range (j + 1), c n i k
  set uQ : ℚ := if i = 0 then 0 else 1
  set vQ : ℚ := if i = 0 then 1 else -3 * (n : ℚ) ^ 2 - 5 * (n : ℚ) + (j : ℚ) - 2
  set aQ : ℚ := (j : ℚ) - 1 / 4
  set PL : Polynomial ℚ := (X - C aQ) * Lnum n j i - C CL * QL j
  set PR : Polynomial ℚ := (X - C aQ) * Rnum n j i - C (uQ - CL) * QR n j
  have hPL := PL_deg_and_coeff n j i
  have hTot := total_num_deg_and_coeff n j i hn hj.le
  have hsplit := N_split_LR n j i hj.le
  have hdecomp : (X - C aQ) * N n i - C uQ * (QL j * QR n j) = PL * QR n j + PR * QL j := by
    rw [hsplit]
    dsimp only [PL, PR]
    simp only [map_sub]
    ring
  have hQL_eq : QL j = ∏ r ∈ Finset.range (j + 1), (X - C ((r : ℚ) - 1 / 2)) ^ 2 := by
    unfold QL; refine Finset.prod_congr rfl fun r _ => ?_; congr 1; rw [map_sub]; ring
  have hQL := monic_prod_sq_sub_coeff (Finset.range (j + 1)) (fun r : ℕ => (r : ℚ) - 1 / 2)
  rw [← hQL_eq, Finset.card_range] at hQL
  have hQR := monic_prod_sq_sub_coeff (Finset.Ico j n) (fun r : ℕ => (r : ℚ))
  rw [show (∏ k ∈ Finset.Ico j n, (X - C (k : ℚ)) ^ 2) = QR n j from rfl, Nat.card_Ico] at hQR
  have hPR_deg : ∀ m, 2 * (n - j) ≤ m → PR.coeff m = 0 := by
    have hPLQR : ∀ m, 2 * (n + 1) ≤ m → (PL * QR n j).coeff m = 0 := by
      intro m hm
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_antidiagonal] at hx
      by_cases hx1 : 2 * (j + 1) ≤ x.1
      · rw [hPL.1 x.1 hx1, zero_mul]
      · have h0 : (QR n j).coeff x.2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hQR.2.1]; omega)
        rw [h0, mul_zero]
    have hPRQL : ∀ m, 2 * (n + 1) ≤ m → (PR * QL j).coeff m = 0 := by
      intro m hm
      have heq : PR * QL j = ((X - C aQ) * N n i - C uQ * (QL j * QR n j)) - PL * QR n j :=
        eq_sub_of_add_eq' hdecomp.symm
      rw [heq, Polynomial.coeff_sub, hTot.1 m hm, hPLQR m hm, sub_zero]
    by_cases hPR0 : PR = 0
    · intro m _; simp [hPR0]
    · have hlt : (PR * QL j).natDegree < 2 * (n + 1) := by
        by_contra hge; push Not at hge
        exact (Polynomial.leadingCoeff_ne_zero.mpr (mul_ne_zero hPR0 hQL.1.ne_zero)) (hPRQL _ hge)
      rw [Polynomial.natDegree_mul hPR0 hQL.1.ne_zero, hQL.2.1] at hlt
      intro m hm
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hPR_coeff : PR.coeff (2 * (n - j) - 1) = (vQ - aQ * uQ) - partialBeta n j i := by
    have h1 := congr_arg (fun p : Polynomial ℚ => p.coeff (2 * n + 1)) hdecomp
    rw [hTot.2, Polynomial.coeff_add] at h1
    have hPLQR_c : (PL * QR n j).coeff (2 * n + 1) = partialBeta n j i := by
      rw [Polynomial.coeff_mul]
      have hmem : (2 * j + 1, 2 * (n - j)) ∈ Finset.antidiagonal (2 * n + 1) := by
        rw [Finset.mem_antidiagonal]; omega
      rw [Finset.sum_eq_single (2 * j + 1, 2 * (n - j))]
      · have hlead : (QR n j).coeff (2 * (n - j)) = 1 := by
          rw [← hQR.2.1]; exact hQR.1.coeff_natDegree
        rw [hPL.2, hlead, mul_one]
      · intro x hx hne
        rw [Finset.mem_antidiagonal] at hx
        by_cases hx1 : 2 * (j + 1) ≤ x.1
        · rw [hPL.1 x.1 hx1, zero_mul]
        · by_cases hx2 : 2 * (n - j) < x.2
          · have h0 : (QR n j).coeff x.2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hQR.2.1]; exact hx2)
            rw [h0, mul_zero]
          · exfalso; apply hne; ext <;> omega
      · intro h; exact absurd hmem h
    have hPRQL_c : (PR * QL j).coeff (2 * n + 1) = PR.coeff (2 * (n - j) - 1) := by
      rw [Polynomial.coeff_mul]
      have hmem : (2 * (n - j) - 1, 2 * (j + 1)) ∈ Finset.antidiagonal (2 * n + 1) := by
        rw [Finset.mem_antidiagonal]; omega
      rw [Finset.sum_eq_single (2 * (n - j) - 1, 2 * (j + 1))]
      · have hlead : (QL j).coeff (2 * (j + 1)) = 1 := by
          rw [← hQL.2.1]; exact hQL.1.coeff_natDegree
        rw [hlead, mul_one]
      · intro x hx hne
        rw [Finset.mem_antidiagonal] at hx
        by_cases hx1 : 2 * (n - j) ≤ x.1
        · rw [hPR_deg x.1 hx1, zero_mul]
        · by_cases hx2 : 2 * (j + 1) < x.2
          · have h0 : (QL j).coeff x.2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hQL.2.1]; exact hx2)
            rw [h0, mul_zero]
          · exfalso; apply hne; ext <;> omega
      · intro h; exact absurd hmem h
    rw [hPLQR_c, hPRQL_c] at h1
    dsimp only [aQ] at h1 ⊢
    linarith
  -- Apply partial_fraction_real_integral to SL and SR
  set SL : Finset ℚ := (Finset.range (j + 1)).image (fun r : ℕ => (r : ℚ) - 1 / 2)
  set SR : Finset ℚ := (Finset.Ico j n).image (fun r : ℕ => (r : ℚ))
  have hSL_inj : Function.Injective (fun r : ℕ => (r : ℚ) - 1 / 2) := by
    intro x y h; exact_mod_cast (sub_left_inj.mp h)
  have hSL_card : SL.card = j + 1 := by
    rw [Finset.card_image_of_injective _ hSL_inj, Finset.card_range]
  have hSR_card : SR.card = n - j := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Ico]
  have hQL_SL : ∏ r ∈ SL, (X - C r) ^ 2 = QL j := by
    rw [Finset.prod_image (fun x _ y _ h => hSL_inj h), hQL_eq]
  have hQR_SR : ∏ r ∈ SR, (X - C r) ^ 2 = QR n j := by
    rw [Finset.prod_image (fun x _ y _ h => Nat.cast_injective h)]; rfl
  have hSL_side : ∀ r ∈ SL, (r : ℝ) < lineA j := by
    intro r hr
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr
    have hk' : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    unfold lineA; push_cast; linarith
  have hSR_side : ∀ r ∈ SR, lineA j < (r : ℝ) := by
    intro r hr
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr
    have hk' : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).1
    unfold lineA; push_cast; linarith
  have hintL := partial_fraction_real_integral SL PL (lineA j) (by rw [hSL_card]; exact hPL.1)
    (Or.inl hSL_side)
  have hintR := partial_fraction_real_integral SR PR (lineA j) (by rw [hSR_card]; exact hPR_deg)
    (Or.inr hSR_side)
  rw [hQL_SL] at hintL
  rw [hQR_SR] at hintR
  have hJeq : Jreal n j i = fun y : ℝ =>
      (PL.eval₂ (Rat.castHom ℂ) ((lineA j : ℂ) + Complex.I * (y : ℂ)) /
        (QL j).eval₂ (Rat.castHom ℂ) ((lineA j : ℂ) + Complex.I * (y : ℂ))).re +
      (PR.eval₂ (Rat.castHom ℂ) ((lineA j : ℂ) + Complex.I * (y : ℂ)) /
        (QR n j).eval₂ (Rat.castHom ℂ) ((lineA j : ℂ) + Complex.I * (y : ℂ))).re := by
    ext y
    set z : ℂ := (lineA j : ℂ) + Complex.I * (y : ℂ)
    have hQL_ne : (QL j).eval₂ (Rat.castHom ℂ) z ≠ 0 := by
      rw [← hQL_SL]
      simp only [eval2_finset_prod, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
        Polynomial.eval₂_X, Polynomial.eval₂_C]
      refine Finset.prod_ne_zero_iff.mpr fun r hr => pow_ne_zero 2 fun h0 => ?_
      have hre := congr_arg Complex.re h0
      simp only [z, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero,
        eq_ratCast, Complex.ratCast_re, Complex.zero_re] at hre
      linarith [hSL_side r hr]
    have hQR_ne : (QR n j).eval₂ (Rat.castHom ℂ) z ≠ 0 := by
      rw [← hQR_SR]
      simp only [eval2_finset_prod, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
        Polynomial.eval₂_X, Polynomial.eval₂_C]
      refine Finset.prod_ne_zero_iff.mpr fun r hr => pow_ne_zero 2 fun h0 => ?_
      have hre := congr_arg Complex.re h0
      simp only [z, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero,
        eq_ratCast, Complex.ratCast_re, Complex.zero_re] at hre
      linarith [hSR_side r hr]
    have hQL_val : (QL j).eval₂ (Rat.castHom ℂ) z =
        ∏ k ∈ Finset.range (j + 1), (z + 1 / 2 - (k : ℂ)) ^ 2 := by
      unfold QL; simp [eval2_finset_prod, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
        Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C]
    have hQR_val : (QR n j).eval₂ (Rat.castHom ℂ) z =
        ∏ k ∈ Finset.Ico j n, (z - (k : ℂ)) ^ 2 := by
      unfold QR; simp [eval2_finset_prod, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
        Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C]
    have hdecomp_z := congr_arg (Polynomial.eval₂ (Rat.castHom ℂ) z) hdecomp
    have hza : z - (aQ : ℂ) = Complex.I * y := by
      simp only [z, aQ, lineA]; push_cast; ring
    have huQ_eq : (uQ : ℂ) = (uInf i : ℂ) := by fin_cases i <;> simp [uQ, uInf]
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_add,
      Polynomial.eval₂_X, Polynomial.eval₂_C, eq_ratCast, hza, huQ_eq] at hdecomp_z
    have hfrac : Complex.I * y * Kij n j i z - (uInf i : ℂ) =
        PL.eval₂ (Rat.castHom ℂ) z / (QL j).eval₂ (Rat.castHom ℂ) z +
          PR.eval₂ (Rat.castHom ℂ) z / (QR n j).eval₂ (Rat.castHom ℂ) z := by
      unfold Kij
      rw [← hQL_val, ← hQR_val]
      field_simp [hQL_ne, hQR_ne]
      linear_combination hdecomp_z
    unfold Jreal
    rw [show (lineA j : ℂ) + Complex.I * y = z from rfl, hfrac, Complex.add_re]
  rw [hJeq]
  refine ⟨hintL.1.add hintR.1, ?_⟩
  rw [integral_add hintL.1 hintR.1, hintL.2, hintR.2]
  rw [if_pos hSL_side]
  have hnotL_R : ¬ ∀ r ∈ SR, (r : ℝ) < lineA j := by
    intro h
    have hmem : (j : ℚ) ∈ SR := Finset.mem_image.mpr ⟨j, Finset.mem_Ico.mpr ⟨le_refl _, hj⟩, rfl⟩
    linarith [h _ hmem, hSR_side _ hmem]
  rw [if_neg hnotL_R, hSL_card, hSR_card, if_neg (by omega : j + 1 ≠ 0),
    if_neg (by omega : n - j ≠ 0),
    show 2 * (j + 1) - 1 = 2 * j + 1 by omega, hPL.2, hPR_coeff]
  have hv_eq : (vQ : ℝ) = vInf n j i := by fin_cases i <;> simp [vQ, vInf] <;> push_cast <;> ring
  have hu_eq : (uQ : ℝ) = uInf i := by fin_cases i <;> simp [uQ, uInf]
  have ha_eq : (aQ : ℝ) = lineA j := by simp [aQ, lineA]
  push_cast
  rw [hv_eq, hu_eq, ha_eq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-! ### 6. Tail integral bound real_integral_tail (§3.3) -/

/-- Inductive product bound: if each factor has `f = 1 + L*w + E` with `|L|*ρ ≤ A` and
`|E| ≤ B*t^2` where `t = ‖w‖/ρ ≤ 1`, then the product has the same form with
`1 + A' + B' = ∏ (1 + A_k + B_k)`. -/
lemma prod_taylor_bound {ι : Type*} (S : Finset ι) (w : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hw : ‖w‖ ≤ ρ) (f : ι → ℂ) (L A B : ι → ℝ)
    (hA : ∀ k ∈ S, 0 ≤ A k) (hB : ∀ k ∈ S, 0 ≤ B k)
    (hf : ∀ k ∈ S, ‖f k - 1 - (L k : ℂ) * w‖ ≤ B k * (‖w‖ / ρ) ^ 2)
    (hL : ∀ k ∈ S, |L k| * ρ ≤ A k) :
    ∃ Ltot Atot Btot : ℝ,
      0 ≤ Atot ∧ 0 ≤ Btot ∧
      1 + Atot + Btot = ∏ k ∈ S, (1 + A k + B k) ∧
      |Ltot| * ρ ≤ Atot ∧
      ‖(∏ k ∈ S, f k) - 1 - (Ltot : ℂ) * w‖ ≤ Btot * (‖w‖ / ρ) ^ 2 := by
  classical
  set t : ℝ := ‖w‖ / ρ
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := (div_le_one hρ).mpr hw
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨0, 0, 0, le_refl _, le_refl _, by simp, by simp, by simp⟩
  | @insert k S' hk ih =>
    obtain ⟨L2, A2, B2, hA2, hB2, hprod2, hL2, hE2⟩ := ih
      (fun x hx => hA x (Finset.mem_insert_of_mem hx))
      (fun x hx => hB x (Finset.mem_insert_of_mem hx))
      (fun x hx => hL x (Finset.mem_insert_of_mem hx))
      (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    have hA1 : 0 ≤ A k := hA k (Finset.mem_insert_self k S')
    have hB1 : 0 ≤ B k := hB k (Finset.mem_insert_self k S')
    have hL1 : |L k| * ρ ≤ A k := hL k (Finset.mem_insert_self k S')
    have hE1 : ‖f k - 1 - (L k : ℂ) * w‖ ≤ B k * t ^ 2 := hf k (Finset.mem_insert_self k S')
    set E1 : ℂ := f k - 1 - (L k : ℂ) * w
    set E2 : ℂ := (∏ x ∈ S', f x) - 1 - (L2 : ℂ) * w
    have hf1 : f k = 1 + (L k : ℂ) * w + E1 := by dsimp only [E1]; ring
    have hf2 : (∏ x ∈ S', f x) = 1 + (L2 : ℂ) * w + E2 := by dsimp only [E2]; ring
    have hLw1 : ‖(L k : ℂ) * w‖ ≤ A k * t := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |L k| * ‖w‖ = (|L k| * ρ) * (‖w‖ / ρ) := by field_simp
        _ ≤ A k * t := mul_le_mul_of_nonneg_right hL1 ht0
    have hLw2 : ‖(L2 : ℂ) * w‖ ≤ A2 * t := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |L2| * ‖w‖ = (|L2| * ρ) * (‖w‖ / ρ) := by field_simp
        _ ≤ A2 * t := mul_le_mul_of_nonneg_right hL2 ht0
    refine ⟨L k + L2, A k + A2, B k + B2 + A k * A2 + A k * B2 + A2 * B k + B k * B2,
      by positivity, by positivity, ?_, ?_, ?_⟩
    · rw [Finset.prod_insert hk, ← hprod2]; ring
    · calc |L k + L2| * ρ ≤ (|L k| + |L2|) * ρ :=
            mul_le_mul_of_nonneg_right (abs_add_le _ _) hρ.le
        _ = |L k| * ρ + |L2| * ρ := by ring
        _ ≤ A k + A2 := add_le_add hL1 hL2
    · rw [Finset.prod_insert hk, hf1, hf2]
      have hid : (1 + (L k : ℂ) * w + E1) * (1 + (L2 : ℂ) * w + E2) - 1 -
          ((L k + L2 : ℝ) : ℂ) * w =
          E1 + E2 + ((L k : ℂ) * w) * ((L2 : ℂ) * w) +
            ((L k : ℂ) * w) * E2 + ((L2 : ℂ) * w) * E1 + E1 * E2 := by
        push_cast; ring
      rw [hid]
      have ht3 : t ^ 3 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
      have ht4 : t ^ 4 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
      have h12 : ‖((L k : ℂ) * w) * ((L2 : ℂ) * w)‖ ≤ A k * A2 * t ^ 2 := by
        rw [norm_mul]
        calc ‖(L k : ℂ) * w‖ * ‖(L2 : ℂ) * w‖ ≤ (A k * t) * (A2 * t) :=
              mul_le_mul hLw1 hLw2 (norm_nonneg _) (by positivity)
          _ = A k * A2 * t ^ 2 := by ring
      have h1E2 : ‖((L k : ℂ) * w) * E2‖ ≤ A k * B2 * t ^ 2 := by
        rw [norm_mul]
        calc ‖(L k : ℂ) * w‖ * ‖E2‖ ≤ (A k * t) * (B2 * t ^ 2) :=
              mul_le_mul hLw1 hE2 (norm_nonneg _) (by positivity)
          _ = A k * B2 * t ^ 3 := by ring
          _ ≤ A k * B2 * t ^ 2 := mul_le_mul_of_nonneg_left ht3 (by positivity)
      have h2E1 : ‖((L2 : ℂ) * w) * E1‖ ≤ A2 * B k * t ^ 2 := by
        rw [norm_mul]
        calc ‖(L2 : ℂ) * w‖ * ‖E1‖ ≤ (A2 * t) * (B k * t ^ 2) :=
              mul_le_mul hLw2 hE1 (norm_nonneg _) (by positivity)
          _ = A2 * B k * t ^ 3 := by ring
          _ ≤ A2 * B k * t ^ 2 := mul_le_mul_of_nonneg_left ht3 (by positivity)
      have hE12 : ‖E1 * E2‖ ≤ B k * B2 * t ^ 2 := by
        rw [norm_mul]
        calc ‖E1‖ * ‖E2‖ ≤ (B k * t ^ 2) * (B2 * t ^ 2) :=
              mul_le_mul hE1 hE2 (norm_nonneg _) (by positivity)
          _ = B k * B2 * t ^ 4 := by ring
          _ ≤ B k * B2 * t ^ 2 := mul_le_mul_of_nonneg_left ht4 (by positivity)
      calc ‖E1 + E2 + ((L k : ℂ) * w) * ((L2 : ℂ) * w) +
              ((L k : ℂ) * w) * E2 + ((L2 : ℂ) * w) * E1 + E1 * E2‖
          ≤ ‖E1‖ + ‖E2‖ + ‖((L k : ℂ) * w) * ((L2 : ℂ) * w)‖ +
              ‖((L k : ℂ) * w) * E2‖ + ‖((L2 : ℂ) * w) * E1‖ + ‖E1 * E2‖ := by
            have := norm_add_le (E1 + E2 + ((L k : ℂ) * w) * ((L2 : ℂ) * w) +
              ((L k : ℂ) * w) * E2 + ((L2 : ℂ) * w) * E1) (E1 * E2)
            have := norm_add_le (E1 + E2 + ((L k : ℂ) * w) * ((L2 : ℂ) * w) +
              ((L k : ℂ) * w) * E2) (((L2 : ℂ) * w) * E1)
            have := norm_add_le (E1 + E2 + ((L k : ℂ) * w) * ((L2 : ℂ) * w))
              (((L k : ℂ) * w) * E2)
            have := norm_add_le (E1 + E2) (((L k : ℂ) * w) * ((L2 : ℂ) * w))
            have := norm_add_le E1 E2
            linarith
        _ ≤ (B k + B2 + A k * A2 + A k * B2 + A2 * B k + B k * B2) * t ^ 2 := by linarith

lemma inv_one_add_taylor (c : ℝ) (w : ℂ) (ρ α : ℝ) (hρ : 0 < ρ)
    (hw : ‖w‖ ≤ ρ) (hα : |c| * ρ ≤ α) (hα1 : α < 1) :
    ‖(1 + (c : ℂ) * w)⁻¹ - 1 - ((-c : ℝ) : ℂ) * w‖ ≤
      (α ^ 2 / (1 - α)) * (‖w‖ / ρ) ^ 2 := by
  have hcw : ‖(c : ℂ) * w‖ ≤ α * (‖w‖ / ρ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |c| * ‖w‖ = (|c| * ρ) * (‖w‖ / ρ) := by field_simp
      _ ≤ α * (‖w‖ / ρ) := mul_le_mul_of_nonneg_right hα (by positivity)
  have hcw_lt : ‖(c : ℂ) * w‖ ≤ α := by
    calc ‖(c : ℂ) * w‖ ≤ α * (‖w‖ / ρ) := hcw
      _ ≤ α * 1 := mul_le_mul_of_nonneg_left ((div_le_one hρ).mpr hw) (by
          have : 0 ≤ |c| * ρ := by positivity
          linarith)
      _ = α := mul_one α
  have hden_ge : 1 - α ≤ ‖(1 : ℂ) + (c : ℂ) * w‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (-((c : ℂ) * w))
    rw [sub_neg_eq_add, norm_one, norm_neg] at h
    linarith
  have hden_ne : (1 : ℂ) + (c : ℂ) * w ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hden_ge; linarith
  have hid : (1 + (c : ℂ) * w)⁻¹ - 1 - ((-c : ℝ) : ℂ) * w =
      ((c : ℂ) * w) ^ 2 / (1 + (c : ℂ) * w) := by
    push_cast
    field_simp [hden_ne]
    ring
  rw [hid, norm_div, norm_pow]
  have h1 : ‖(c : ℂ) * w‖ ^ 2 ≤ (α * (‖w‖ / ρ)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hcw 2
  calc ‖(c : ℂ) * w‖ ^ 2 / ‖(1 : ℂ) + (c : ℂ) * w‖
      ≤ (α * (‖w‖ / ρ)) ^ 2 / (1 - α) :=
        div_le_div₀ (by positivity) h1 (by linarith) hden_ge
    _ = (α ^ 2 / (1 - α)) * (‖w‖ / ρ) ^ 2 := by ring

lemma Jreal_tail_pointwise (n j : ℕ) (i : Fin 2) (hn : 1 ≤ n) (hj : j < n)
    (y : ℝ) (hy : 10 * (n : ℝ) ≤ |y|) :
    |Jreal n j i y| ≤
      (if i = 0 then (10 * (n : ℝ)) * ((10 / 9 : ℝ) ^ 2 * (53 / 36 : ℝ) ^ (2 * n))
       else (10 * (n : ℝ)) ^ 2 * ((57 / 40 : ℝ) * ((10 / 9 : ℝ) ^ 2 * (53 / 36 : ℝ) ^ (2 * n)))) /
        y ^ 2 := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hy_pos : 0 < |y| := by linarith
  have hy_ne : y ≠ 0 := abs_pos.mp hy_pos
  set ρ : ℝ := (10 * (n : ℝ))⁻¹
  have hρ : 0 < ρ := by positivity
  set s : ℂ := Complex.I * (y : ℂ)
  have hs_ne : s ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hy_ne)
  set w : ℂ := s⁻¹
  have hw_norm : ‖w‖ = |y|⁻¹ := by
    simp [w, s, norm_inv, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
  have hw_le : ‖w‖ ≤ ρ := by
    rw [hw_norm]
    exact inv_anti₀ (by positivity) hy
  have hw_re : w.re = 0 := by
    have : w = Complex.I * ((-y⁻¹ : ℝ) : ℂ) := by
      simp only [w, s]
      have hyn : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_ne
      push_cast
      field_simp [Complex.I_ne_zero, hyn]
      rw [Complex.I_sq]; ring
    rw [this]; simp
  set aR : ℝ := lineA j
  -- Rewrite Kij in terms of w = 1/(I*y)
  have hfac_eq : ∀ r : ℝ, ((aR : ℂ) + s - (r : ℂ)) = s * (1 + ((aR - r : ℝ) : ℂ) * w) := by
    intro r
    have : s * w = 1 := mul_inv_cancel₀ hs_ne
    push_cast
    linear_combination ((aR : ℂ) - (r : ℂ)) * this.symm
  -- Product 1: P n = ∏ k ∈ Icc (n+1) (3n), (1 + (aR - k) w)
  have hP_bound : ∃ L1 A1 B1 : ℝ, 0 ≤ A1 ∧ 0 ≤ B1 ∧
      1 + A1 + B1 ≤ (53 / 40 : ℝ) ^ (2 * n) ∧ |L1| * ρ ≤ A1 ∧
      ‖(∏ k ∈ Finset.Icc (n + 1) (3 * n), (1 + ((aR - k : ℝ) : ℂ) * w)) - 1 - (L1 : ℂ) * w‖ ≤
        B1 * (‖w‖ / ρ) ^ 2 := by
    obtain ⟨L1, A1, B1, hA1, hB1, hprod1, hL1, hE1⟩ := prod_taylor_bound
      (Finset.Icc (n + 1) (3 * n)) w ρ hρ hw_le
      (fun k => 1 + ((aR - k : ℝ) : ℂ) * w)
      (fun k => aR - k)
      (fun _ => (13 / 40 : ℝ))
      (fun _ => 0)
      (fun _ _ => by norm_num)
      (fun _ _ => le_refl 0)
      (fun k _ => by simp)
      (fun k hk => by
        have hk1 : (n : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        have hk2 : (k : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
        have hjR : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hj
        have hdiff : |aR - (k : ℝ)| ≤ (13 / 4 : ℝ) * (n : ℝ) := by
          unfold aR lineA
          rw [abs_le]; constructor <;> linarith
        calc |aR - (k : ℝ)| * ρ ≤ ((13 / 4 : ℝ) * (n : ℝ)) * (10 * (n : ℝ))⁻¹ :=
              mul_le_mul_of_nonneg_right hdiff hρ.le
          _ = 13 / 40 := by field_simp; ring)
    refine ⟨L1, A1, B1, hA1, hB1, ?_, hL1, hE1⟩
    rw [hprod1, Finset.prod_const, Nat.card_Icc, show 3 * n + 1 - (n + 1) = 2 * n by omega]
    have : (1 : ℝ) + 13 / 40 + 0 = 53 / 40 := by norm_num
    rw [this]
  -- Product 2: integer denominator ∏ k ∈ Ico j n, (1 + (aR - k) w)⁻¹ (squared -> two copies!)
  have hD1_bound : ∃ L2 A2 B2 : ℝ, 0 ≤ A2 ∧ 0 ≤ B2 ∧
      1 + A2 + B2 ≤ (10 / 9 : ℝ) ^ (n - j) ∧ |L2| * ρ ≤ A2 ∧
      ‖(∏ k ∈ Finset.Ico j n, (1 + ((aR - k : ℝ) : ℂ) * w)⁻¹) - 1 - (L2 : ℂ) * w‖ ≤
        B2 * (‖w‖ / ρ) ^ 2 := by
    obtain ⟨L2, A2, B2, hA2, hB2, hprod2, hL2, hE2⟩ := prod_taylor_bound
      (Finset.Ico j n) w ρ hρ hw_le
      (fun k => (1 + ((aR - k : ℝ) : ℂ) * w)⁻¹)
      (fun k => -(aR - k))
      (fun _ => 1 / 10)
      (fun _ => (1 / 10 : ℝ) ^ 2 / (1 - 1 / 10))
      (fun _ _ => by norm_num)
      (fun _ _ => by norm_num)
      (fun k hk => by
        have hk1 : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).1
        have hk2 : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).2
        have hdiff : |aR - (k : ℝ)| ≤ (n : ℝ) := by
          unfold aR lineA; rw [abs_le]; constructor <;> linarith
        have hα : |aR - (k : ℝ)| * ρ ≤ 1 / 10 := by
          calc |aR - (k : ℝ)| * ρ ≤ (n : ℝ) * (10 * (n : ℝ))⁻¹ :=
                mul_le_mul_of_nonneg_right hdiff hρ.le
            _ = 1 / 10 := by field_simp
        exact inv_one_add_taylor (aR - k) w ρ (1 / 10) hρ hw_le hα (by norm_num))
      (fun k hk => by
        rw [abs_neg]
        have hk1 : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).1
        have hk2 : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).2
        have hdiff : |aR - (k : ℝ)| ≤ (n : ℝ) := by
          unfold aR lineA; rw [abs_le]; constructor <;> linarith
        calc |aR - (k : ℝ)| * ρ ≤ (n : ℝ) * (10 * (n : ℝ))⁻¹ :=
              mul_le_mul_of_nonneg_right hdiff hρ.le
          _ = 1 / 10 := by field_simp)
    refine ⟨L2, A2, B2, hA2, hB2, ?_, hL2, hE2⟩
    rw [hprod2, Finset.prod_const, Nat.card_Ico]
    have : (1 : ℝ) + 1 / 10 + (1 / 10) ^ 2 / (1 - 1 / 10) = 10 / 9 := by norm_num
    rw [this]
  -- Product 3: half-integer denominator ∏ k ∈ range (j+1), (1 + (aR - (k - 1/2)) w)⁻¹
  have hD2_bound : ∃ L3 A3 B3 : ℝ, 0 ≤ A3 ∧ 0 ≤ B3 ∧
      1 + A3 + B3 ≤ (10 / 9 : ℝ) ^ (j + 1) ∧ |L3| * ρ ≤ A3 ∧
      ‖(∏ k ∈ Finset.range (j + 1), (1 + ((aR - ((k : ℝ) - 1 / 2) : ℝ) : ℂ) * w)⁻¹) - 1 - (L3 : ℂ) * w‖ ≤
        B3 * (‖w‖ / ρ) ^ 2 := by
    obtain ⟨L3, A3, B3, hA3, hB3, hprod3, hL3, hE3⟩ := prod_taylor_bound
      (Finset.range (j + 1)) w ρ hρ hw_le
      (fun k => (1 + ((aR - ((k : ℝ) - 1 / 2) : ℝ) : ℂ) * w)⁻¹)
      (fun k => -(aR - ((k : ℝ) - 1 / 2)))
      (fun _ => 1 / 10)
      (fun _ => (1 / 10 : ℝ) ^ 2 / (1 - 1 / 10))
      (fun _ _ => by norm_num)
      (fun _ _ => by norm_num)
      (fun k hk => by
        have hk2 : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hjR : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hj
        have hdiff : |aR - ((k : ℝ) - 1 / 2)| ≤ (n : ℝ) := by
          unfold aR lineA; rw [abs_le]; constructor <;> linarith
        have hα : |aR - ((k : ℝ) - 1 / 2)| * ρ ≤ 1 / 10 := by
          calc |aR - ((k : ℝ) - 1 / 2)| * ρ ≤ (n : ℝ) * (10 * (n : ℝ))⁻¹ :=
                mul_le_mul_of_nonneg_right hdiff hρ.le
            _ = 1 / 10 := by field_simp
        exact inv_one_add_taylor (aR - ((k : ℝ) - 1 / 2)) w ρ (1 / 10) hρ hw_le hα (by norm_num))
      (fun k hk => by
        rw [abs_neg]
        have hk2 : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hjR : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hj
        have hdiff : |aR - ((k : ℝ) - 1 / 2)| ≤ (n : ℝ) := by
          unfold aR lineA; rw [abs_le]; constructor <;> linarith
        calc |aR - ((k : ℝ) - 1 / 2)| * ρ ≤ (n : ℝ) * (10 * (n : ℝ))⁻¹ :=
              mul_le_mul_of_nonneg_right hdiff hρ.le
          _ = 1 / 10 := by field_simp)
    refine ⟨L3, A3, B3, hA3, hB3, ?_, hL3, hE3⟩
    rw [hprod3, Finset.prod_const, Finset.card_range]
    have : (1 : ℝ) + 1 / 10 + (1 / 10) ^ 2 / (1 - 1 / 10) = 10 / 9 := by norm_num
    rw [this]
  obtain ⟨L1, A1, B1, hA1, hB1, hM1, hL1, hE1⟩ := hP_bound
  obtain ⟨L2, A2, B2, hA2, hB2, hM2, hL2, hE2⟩ := hD1_bound
  obtain ⟨L3, A3, B3, hA3, hB3, hM3, hL3, hE3⟩ := hD2_bound
  -- Combine P * D1 * D1 * D2 * D2 using prod_taylor_bound on Fin 5!
  set fP : ℂ := ∏ k ∈ Finset.Icc (n + 1) (3 * n), (1 + ((aR - k : ℝ) : ℂ) * w)
  set fD1 : ℂ := ∏ k ∈ Finset.Ico j n, (1 + ((aR - k : ℝ) : ℂ) * w)⁻¹
  set fD2 : ℂ := ∏ k ∈ Finset.range (j + 1), (1 + ((aR - ((k : ℝ) - 1 / 2) : ℝ) : ℂ) * w)⁻¹
  have hA0_bound : ∃ L0 A0 B0 : ℝ, 0 ≤ A0 ∧ 0 ≤ B0 ∧
      1 + A0 + B0 ≤ (10 / 9 : ℝ) ^ 2 * (53 / 36 : ℝ) ^ (2 * n) ∧ |L0| * ρ ≤ A0 ∧
      ‖(fP * fD1 ^ 2 * fD2 ^ 2) - 1 - (L0 : ℂ) * w‖ ≤ B0 * (‖w‖ / ρ) ^ 2 := by
    let fs : Fin 5 → ℂ := ![fP, fD1, fD1, fD2, fD2]
    let Ls : Fin 5 → ℝ := ![L1, L2, L2, L3, L3]
    let As : Fin 5 → ℝ := ![A1, A2, A2, A3, A3]
    let Bs : Fin 5 → ℝ := ![B1, B2, B2, B3, B3]
    obtain ⟨L0, A0, B0, hA0, hB0, hprod0, hL0, hE0⟩ := prod_taylor_bound
      (Finset.univ : Finset (Fin 5)) w ρ hρ hw_le fs Ls As Bs
      (fun k _ => by fin_cases k <;> simp [As, hA1, hA2, hA3])
      (fun k _ => by fin_cases k <;> simp [Bs, hB1, hB2, hB3])
      (fun k _ => by fin_cases k <;> simp [fs, Ls, Bs, hE1, hE2, hE3])
      (fun k _ => by fin_cases k <;> simp [Ls, As, hL1, hL2, hL3])
    have hprod_f : (∏ k : Fin 5, fs k) = fP * fD1 ^ 2 * fD2 ^ 2 := by
      rw [Fin.prod_univ_five]; simp [fs]; ring
    have hprod_M : (∏ k : Fin 5, (1 + As k + Bs k)) ≤
        (10 / 9 : ℝ) ^ 2 * (53 / 36 : ℝ) ^ (2 * n) := by
      rw [Fin.prod_univ_five]; simp only [As, Bs, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      have h1 : (1 + A1 + B1) * (1 + A2 + B2) * (1 + A2 + B2) * (1 + A3 + B3) * (1 + A3 + B3) ≤
          (53 / 40 : ℝ) ^ (2 * n) * (10 / 9 : ℝ) ^ (n - j) * (10 / 9 : ℝ) ^ (n - j) *
            (10 / 9 : ℝ) ^ (j + 1) * (10 / 9 : ℝ) ^ (j + 1) := by
        gcongr
      calc (1 + A1 + B1) * (1 + A2 + B2) * (1 + A2 + B2) * (1 + A3 + B3) * (1 + A3 + B3)
          ≤ (53 / 40 : ℝ) ^ (2 * n) * (10 / 9 : ℝ) ^ (n - j) * (10 / 9 : ℝ) ^ (n - j) *
              (10 / 9 : ℝ) ^ (j + 1) * (10 / 9 : ℝ) ^ (j + 1) := h1
        _ = (53 / 40 : ℝ) ^ (2 * n) * (10 / 9 : ℝ) ^ (2 * n + 2) := by
            have : (n - j) + (n - j) + (j + 1) + (j + 1) = 2 * n + 2 := by omega
            rw [← this]; ring
        _ = (10 / 9 : ℝ) ^ 2 * (53 / 36 : ℝ) ^ (2 * n) := by
            rw [pow_add, show (53 / 36 : ℝ) = (53 / 40 : ℝ) * (10 / 9 : ℝ) by norm_num, mul_pow]
            ring
    rw [hprod_f] at hE0
    exact ⟨L0, A0, B0, hA0, hB0, hprod0.le.trans hprod_M, hL0, hE0⟩
  obtain ⟨L0, A0, B0, hA0, hB0, hM0, hL0, hE0⟩ := hA0_bound
  -- Rewrite s * Kij n j 0 (aR + s) = w * (fP * fD1^2 * fD2^2)
  have hK0_eq : s * Kij n j 0 ((aR : ℂ) + s) = w * (fP * fD1 ^ 2 * fD2 ^ 2) := by
    unfold Kij N P
    simp only [↓reduceIte, eval2_finset_prod, Polynomial.eval₂_sub, Polynomial.eval₂_X,
      Polynomial.eval₂_C, eq_ratCast, Rat.cast_natCast]
    have hP_rw : (∏ k ∈ Finset.Icc (n + 1) (3 * n), ((aR : ℂ) + s - (k : ℂ))) =
        s ^ (2 * n) * fP := by
      have hcard : (Finset.Icc (n + 1) (3 * n)).card = 2 * n := by rw [Nat.card_Icc]; omega
      have hpow : s ^ (2 * n) = ∏ _k ∈ Finset.Icc (n + 1) (3 * n), s := by
        rw [Finset.prod_const, hcard]
      rw [hpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      exact hfac_eq k
    have hD1_rw : (∏ k ∈ Finset.Ico j n, ((aR : ℂ) + s - (k : ℂ)) ^ 2) =
        s ^ (2 * (n - j)) * (∏ k ∈ Finset.Ico j n, (1 + ((aR - k : ℝ) : ℂ) * w)) ^ 2 := by
      rw [Finset.prod_pow]
      have h1 : (∏ k ∈ Finset.Ico j n, ((aR : ℂ) + s - (k : ℂ))) =
          s ^ (n - j) * ∏ k ∈ Finset.Ico j n, (1 + ((aR - k : ℝ) : ℂ) * w) := by
        have hcard : (Finset.Ico j n).card = n - j := Nat.card_Ico j n
        have hpow : s ^ (n - j) = ∏ _k ∈ Finset.Ico j n, s := by
          rw [Finset.prod_const, hcard]
        rw [hpow, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun k _ => hfac_eq k
      rw [h1, mul_pow, ← pow_mul, mul_comm (n - j) 2]
    have hD2_rw : (∏ k ∈ Finset.range (j + 1), ((aR : ℂ) + s + 1 / 2 - (k : ℂ)) ^ 2) =
        s ^ (2 * (j + 1)) * (∏ k ∈ Finset.range (j + 1), (1 + ((aR - ((k : ℝ) - 1 / 2) : ℝ) : ℂ) * w)) ^ 2 := by
      rw [Finset.prod_pow]
      have h1 : (∏ k ∈ Finset.range (j + 1), ((aR : ℂ) + s + 1 / 2 - (k : ℂ))) =
          s ^ (j + 1) * ∏ k ∈ Finset.range (j + 1), (1 + ((aR - ((k : ℝ) - 1 / 2) : ℝ) : ℂ) * w) := by
        have hcard : (Finset.range (j + 1)).card = j + 1 := Finset.card_range (j + 1)
        have hpow : s ^ (j + 1) = ∏ _k ∈ Finset.range (j + 1), s := by
          rw [Finset.prod_const, hcard]
        rw [hpow, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        have h := hfac_eq ((k : ℝ) - 1 / 2)
        push_cast at h ⊢
        linear_combination h
      rw [h1, mul_pow, ← pow_mul, mul_comm (j + 1) 2]
    rw [hP_rw, hD1_rw, hD2_rw]
    have hfD1 : fD1 = (∏ k ∈ Finset.Ico j n, (1 + ((aR - k : ℝ) : ℂ) * w))⁻¹ := by
      dsimp only [fD1]; rw [Finset.prod_inv_distrib]
    have hfD2 : fD2 = (∏ k ∈ Finset.range (j + 1), (1 + ((aR - ((k : ℝ) - 1 / 2) : ℝ) : ℂ) * w))⁻¹ := by
      dsimp only [fD2]; rw [Finset.prod_inv_distrib]
    rw [hfD1, hfD2, inv_pow, inv_pow]
    have hexp : 2 * (n - j) + 2 * (j + 1) = 2 * n + 2 := by omega
    have hpow : s ^ (2 * (n - j)) * s ^ (2 * (j + 1)) = s ^ (2 * n) * s * s := by
      rw [← pow_add, hexp, pow_succ, pow_succ]
    have hsw : s * w = 1 := mul_inv_cancel₀ hs_ne
    have h1ne : s ^ (2 * n) ≠ 0 := pow_ne_zero _ hs_ne
    calc s * (s ^ (2 * n) * fP / (s ^ (2 * (n - j)) *
            (∏ k ∈ Finset.Ico j n, (1 + ((aR - k : ℝ) : ℂ) * w)) ^ 2 *
            (s ^ (2 * (j + 1)) *
            (∏ k ∈ Finset.range (j + 1), (1 + ((aR - ((k : ℝ) - 1 / 2) : ℝ) : ℂ) * w)) ^ 2)))
        = (s * s ^ (2 * n)) / (s ^ (2 * (n - j)) * s ^ (2 * (j + 1))) *
            (fP * ((∏ k ∈ Finset.Ico j n, (1 + ((aR - k : ℝ) : ℂ) * w)) ^ 2)⁻¹ *
            ((∏ k ∈ Finset.range (j + 1), (1 + ((aR - ((k : ℝ) - 1 / 2) : ℝ) : ℂ) * w)) ^ 2)⁻¹) := by
          ring
      _ = w * (fP * ((∏ k ∈ Finset.Ico j n, (1 + ((aR - k : ℝ) : ℂ) * w)) ^ 2)⁻¹ *
            ((∏ k ∈ Finset.range (j + 1), (1 + ((aR - ((k : ℝ) - 1 / 2) : ℝ) : ℂ) * w)) ^ 2)⁻¹) := by
          congr 1
          rw [hpow]
          field_simp [hs_ne, h1ne]
          exact hsw.symm
  generalize hF0_def : fP * fD1 ^ 2 * fD2 ^ 2 = F0 at hE0 hK0_eq
  fin_cases i
  · -- i = 0
    have hJ0 : Jreal n j 0 y = (w * (F0 - 1)).re := by
      unfold Jreal uInf
      simp only [↓reduceIte, Complex.ofReal_zero, sub_zero]
      rw [show (lineA j : ℂ) + Complex.I * y = (aR : ℂ) + s from rfl, hK0_eq, mul_sub, mul_one,
        Complex.sub_re, hw_re, sub_zero]
    change |Jreal n j 0 y| ≤ _
    simp only [↓reduceIte]
    rw [hJ0]
    have hA0_sub : ‖F0 - 1‖ ≤ (A0 + B0) * (‖w‖ / ρ) := by
      have hid : F0 - 1 = (L0 : ℂ) * w + (F0 - 1 - (L0 : ℂ) * w) := by
        ring
      rw [hid]
      have h1 : ‖(L0 : ℂ) * w‖ ≤ A0 * (‖w‖ / ρ) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |L0| * ‖w‖ = (|L0| * ρ) * (‖w‖ / ρ) := by field_simp
          _ ≤ A0 * (‖w‖ / ρ) := mul_le_mul_of_nonneg_right hL0 (by positivity)
      have h2 : ‖F0 - 1 - (L0 : ℂ) * w‖ ≤ B0 * (‖w‖ / ρ) := by
        have ht1 : ‖w‖ / ρ ≤ 1 := (div_le_one hρ).mpr hw_le
        calc ‖F0 - 1 - (L0 : ℂ) * w‖
            ≤ B0 * (‖w‖ / ρ) ^ 2 := hE0
          _ ≤ B0 * (‖w‖ / ρ) := mul_le_mul_of_nonneg_left (by nlinarith [div_nonneg (norm_nonneg w) hρ.le]) hB0
      calc ‖(L0 : ℂ) * w + (F0 - 1 - (L0 : ℂ) * w)‖
          ≤ ‖(L0 : ℂ) * w‖ + ‖F0 - 1 - (L0 : ℂ) * w‖ := norm_add_le _ _
        _ ≤ A0 * (‖w‖ / ρ) + B0 * (‖w‖ / ρ) := add_le_add h1 h2
        _ = (A0 + B0) * (‖w‖ / ρ) := by ring
    calc |(w * (F0 - 1)).re|
        ≤ ‖w * (F0 - 1)‖ := Complex.abs_re_le_norm _
      _ = ‖w‖ * ‖F0 - 1‖ := norm_mul _ _
      _ ≤ ‖w‖ * ((A0 + B0) * (‖w‖ / ρ)) := mul_le_mul_of_nonneg_left hA0_sub (norm_nonneg _)
      _ ≤ ‖w‖ * (((10 / 9 : ℝ) ^ 2 * (53 / 36 : ℝ) ^ (2 * n)) * (‖w‖ / ρ)) := by
          gcongr; linarith
      _ = (10 * (n : ℝ)) * ((10 / 9 : ℝ) ^ 2 * (53 / 36 : ℝ) ^ (2 * n)) / y ^ 2 := by
          rw [hw_norm]
          dsimp only [ρ]
          have : |y| ^ 2 = y ^ 2 := sq_abs y
          field_simp [hy_ne, hnR.ne']
          rw [this]
  · -- i = 1
    simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
    -- Multiply F0 by (1 + (aR - (3n+1)) w)
    set c1 : ℝ := aR - (3 * (n : ℝ) + 1)
    have hc1_bound : |c1| * ρ ≤ 17 / 40 := by
      have hjR : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hj
      have hdiff : |c1| ≤ (17 / 4 : ℝ) * (n : ℝ) := by
        dsimp only [c1, aR]; unfold lineA
        rw [abs_le]; constructor <;> linarith
      calc |c1| * ρ ≤ ((17 / 4 : ℝ) * (n : ℝ)) * (10 * (n : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_right hdiff hρ.le
        _ = 17 / 40 := by field_simp; ring
    obtain ⟨Ltot, Atot, Btot, hAtot, hBtot, hMtot, _, hEtot⟩ := prod_taylor_bound
      (Finset.univ : Finset (Fin 2)) w ρ hρ hw_le
      ![F0, 1 + (c1 : ℂ) * w]
      ![L0, c1]
      ![A0, 17 / 40]
      ![B0, 0]
      (fun k _ => by fin_cases k <;> simp [hA0]; norm_num)
      (fun k _ => by fin_cases k <;> simp [hB0])
      (fun k _ => by fin_cases k <;> simp [hE0])
      (fun k _ => by fin_cases k <;> simp [hL0, hc1_bound])
    have hprod_f : (∏ k : Fin 2, (![F0, 1 + (c1 : ℂ) * w] : Fin 2 → ℂ) k) =
        F0 * (1 + (c1 : ℂ) * w) := by
      rw [Fin.prod_univ_two]; simp
    have hK1_eq : s * Kij n j 1 ((aR : ℂ) + s) = F0 * (1 + (c1 : ℂ) * w) := by
      have hN1 : (N n 1).eval₂ (Rat.castHom ℂ) ((aR : ℂ) + s) =
          (((aR : ℂ) + s) - ((3 * (n : ℝ) + 1 : ℝ) : ℂ)) *
            (N n 0).eval₂ (Rat.castHom ℂ) ((aR : ℂ) + s) := by
        unfold N
        simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, Polynomial.eval₂_mul,
          Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, eq_ratCast]
        push_cast; rfl
      have hK1 : Kij n j 1 ((aR : ℂ) + s) =
          (((aR : ℂ) + s) - ((3 * (n : ℝ) + 1 : ℝ) : ℂ)) * Kij n j 0 ((aR : ℂ) + s) := by
        unfold Kij; rw [hN1, mul_div_assoc]
      rw [hK1, mul_left_comm, hK0_eq, hfac_eq (3 * (n : ℝ) + 1)]
      have hsw : s * w = 1 := mul_inv_cancel₀ hs_ne
      dsimp only [c1]
      linear_combination (F0 * (1 + ((aR - (3 * (n : ℝ) + 1) : ℝ) : ℂ) * w)) * hsw
    rw [hprod_f] at hEtot
    have hJ1 : Jreal n j 1 y =
        (F0 * (1 + (c1 : ℂ) * w) - 1 - (Ltot : ℂ) * w).re := by
      unfold Jreal uInf
      simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, Complex.ofReal_one]
      rw [show (lineA j : ℂ) + Complex.I * y = (aR : ℂ) + s from rfl, hK1_eq,
        Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul, hw_re, mul_zero, sub_zero,
        ← Complex.sub_re]
    change |Jreal n j 1 y| ≤ _
    rw [hJ1]
    have hBtot_le : Btot ≤ (57 / 40 : ℝ) * ((10 / 9 : ℝ) ^ 2 * (53 / 36 : ℝ) ^ (2 * n)) := by
      rw [Fin.prod_univ_two] at hMtot
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, add_zero] at hMtot
      have h1 : (1 + A0 + B0) * (1 + 17 / 40) ≤
          ((10 / 9 : ℝ) ^ 2 * (53 / 36 : ℝ) ^ (2 * n)) * (57 / 40 : ℝ) := by
        have : (1 : ℝ) + 17 / 40 = 57 / 40 := by norm_num
        rw [this]
        exact mul_le_mul_of_nonneg_right hM0 (by norm_num)
      linarith
    calc |(F0 * (1 + (c1 : ℂ) * w) - 1 - (Ltot : ℂ) * w).re|
        ≤ ‖F0 * (1 + (c1 : ℂ) * w) - 1 - (Ltot : ℂ) * w‖ :=
          Complex.abs_re_le_norm _
      _ ≤ Btot * (‖w‖ / ρ) ^ 2 := hEtot
      _ ≤ ((57 / 40 : ℝ) * ((10 / 9 : ℝ) ^ 2 * (53 / 36 : ℝ) ^ (2 * n))) * (‖w‖ / ρ) ^ 2 :=
          mul_le_mul_of_nonneg_right hBtot_le (sq_nonneg _)
      _ = (10 * (n : ℝ)) ^ 2 * ((57 / 40 : ℝ) * ((10 / 9 : ℝ) ^ 2 * (53 / 36 : ℝ) ^ (2 * n))) / y ^ 2 := by
          rw [hw_norm]
          dsimp only [ρ]
          have : |y| ^ 2 = y ^ 2 := sq_abs y
          field_simp [hy_ne, hnR.ne']
          rw [this]

lemma integral_inv_sq_tail (c : ℝ) (hc : 0 < c) :
    IntegrableOn (fun y : ℝ => (y ^ 2)⁻¹) {y : ℝ | c ≤ |y|} ∧
      ∫ y : ℝ in {y : ℝ | c ≤ |y|}, (y ^ 2)⁻¹ = 2 / c := by
  have hderiv : ∀ y ∈ Set.Ici c, HasDerivAt (fun t : ℝ => -t⁻¹) (y ^ 2)⁻¹ y := by
    intro y hy
    have hy0 : y ≠ 0 := by linarith [Set.mem_Ici.mp hy]
    have h := (hasDerivAt_inv hy0).neg
    convert h using 1; ring
  have htop : Tendsto (fun t : ℝ => -t⁻¹) atTop (𝓝 0) := by
    rw [← neg_zero]; exact tendsto_inv_atTop_zero.neg
  have hint_pos : IntegrableOn (fun y : ℝ => (y ^ 2)⁻¹) (Set.Ioi c) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv (fun y _ => by positivity) htop
  have hval_pos : ∫ y : ℝ in Set.Ioi c, (y ^ 2)⁻¹ = c⁻¹ := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun y _ => by positivity) htop]; ring
  have hint_Ici : IntegrableOn (fun y : ℝ => (y ^ 2)⁻¹) (Set.Ici c) :=
    hint_pos.congr_set_ae MeasureTheory.Ioi_ae_eq_Ici.symm
  have hval_Ici : ∫ y : ℝ in Set.Ici c, (y ^ 2)⁻¹ = c⁻¹ := by
    rw [integral_Ici_eq_integral_Ioi, hval_pos]
  have hneg_pre : (fun x : ℝ => -x) ⁻¹' Set.Ici c = Set.Iic (-c) := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]; constructor <;> intro h <;> linarith
  have hint_Iic : IntegrableOn (fun y : ℝ => (y ^ 2)⁻¹) (Set.Iic (-c)) := by
    have h1 := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (s := Set.Ici c) (f := fun y => (y ^ 2)⁻¹)).mpr hint_Ici
    rw [hneg_pre] at h1
    convert h1 using 1; ext y; simp
  have hval_Iic : ∫ y : ℝ in Set.Iic (-c), (y ^ 2)⁻¹ = c⁻¹ := by
    have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding (fun y : ℝ => (y ^ 2)⁻¹) (Set.Ici c)
    rw [hneg_pre, hval_Ici] at h1
    rw [← h1]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Iic fun y _ => by simp
  have hset : {y : ℝ | c ≤ |y|} = Set.Iic (-c) ∪ Set.Ici c := by
    ext y; simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Iic, Set.mem_Ici, le_abs]
    constructor <;> rintro (h | h)
    · exact Or.inr h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
    · exact Or.inl h
  have hdisj : Disjoint (Set.Iic (-c)) (Set.Ici c) :=
    Set.disjoint_left.mpr fun y hy1 hy2 => by linarith [Set.mem_Iic.mp hy1, Set.mem_Ici.mp hy2]
  rw [hset]
  refine ⟨hint_Iic.union hint_Ici, ?_⟩
  rw [setIntegral_union hdisj measurableSet_Ici hint_Iic hint_Ici, hval_Iic, hval_Ici]
  ring

/-- Target only. Proof blocked pending Gemini review of preparation §3.3. -/
theorem real_integral_tail (n j : ℕ) (i : Fin 2) (hn : 1 ≤ n) (hj : j < n) :
    ∫ y : ℝ in {y | 10*(n : ℝ) ≤ |y|}, |Jreal n j i y| ≤
      if i = 0 then 2*((10/9 : ℝ)^2*(53/36 : ℝ)^(2*n))
      else 20*n*(57/40 : ℝ)*((10/9 : ℝ)^2*(53/36 : ℝ)^(2*n)) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set c : ℝ := 10 * (n : ℝ)
  have hc : 0 < c := by positivity
  set C : ℝ :=
    if i = 0 then (10 * (n : ℝ)) * ((10 / 9 : ℝ) ^ 2 * (53 / 36 : ℝ) ^ (2 * n))
    else (10 * (n : ℝ)) ^ 2 * ((57 / 40 : ℝ) * ((10 / 9 : ℝ) ^ 2 * (53 / 36 : ℝ) ^ (2 * n)))
  have htail := integral_inv_sq_tail c hc
  have hJint : IntegrableOn (fun y : ℝ => |Jreal n j i y|) {y | c ≤ |y|} :=
    (partial_beta_real_integral n j i hn hj).1.abs.integrableOn
  have hmeas : MeasurableSet {y : ℝ | c ≤ |y|} :=
    isClosed_le continuous_const continuous_abs |>.measurableSet
  have hle : ∫ y : ℝ in {y | c ≤ |y|}, |Jreal n j i y| ≤
      ∫ y : ℝ in {y | c ≤ |y|}, C * (y ^ 2)⁻¹ := by
    refine setIntegral_mono_on hJint (htail.1.const_mul C) hmeas fun y hy => ?_
    have hpt := Jreal_tail_pointwise n j i hn hj y hy
    simpa [C, div_eq_mul_inv] using hpt
  rw [integral_const_mul, htail.2] at hle
  refine hle.trans (le_of_eq ?_)
  dsimp only [C, c]
  fin_cases i <;> simp <;> field_simp [hnR.ne'] <;> ring

/-! ### 7. Potential function G(x, v) ≤ f(x) and grid comparison for beta_height -/

def phiV (v t : ℝ) : ℝ :=
  if v = 0 then t * Real.log |t| - t
  else (t / 2) * Real.log (t ^ 2 + v ^ 2) - t + v * Real.arctan (t / v)

def Gpot (x v : ℝ) : ℝ :=
  phiV v (3 - x) - 3 * phiV v (1 - x) - 2 * phiV v x

lemma arctan_subadd (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.arctan (a + b) ≤ Real.arctan a + Real.arctan b := by
  set h : ℝ → ℝ := fun u => Real.arctan (a + u) - Real.arctan a - Real.arctan u
  have hanti : AntitoneOn h (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact ((Real.continuous_arctan.comp (continuous_const.add continuous_id)).sub
        continuous_const).sub Real.continuous_arctan |>.continuousOn
    · intro u _
      have h1 : HasDerivAt (fun t => Real.arctan (a + t)) ((1 + (a + u) ^ 2)⁻¹) u := by
        have h0 : HasDerivAt (fun t => Real.arctan (a + t)) (1 / (1 + (a + u) ^ 2) * 1) u :=
          (Real.hasDerivAt_arctan (a + u)).comp u ((hasDerivAt_id u).const_add a)
        convert h0 using 1; ring
      exact ((h1.sub_const _).sub (Real.hasDerivAt_arctan u)).differentiableAt.differentiableWithinAt
    · intro u hu
      simp only [interior_Ici, Set.mem_Ioi] at hu
      have h1 : HasDerivAt (fun t => Real.arctan (a + t)) ((1 + (a + u) ^ 2)⁻¹) u := by
        have h0 : HasDerivAt (fun t => Real.arctan (a + t)) (1 / (1 + (a + u) ^ 2) * 1) u :=
          (Real.hasDerivAt_arctan (a + u)).comp u ((hasDerivAt_id u).const_add a)
        convert h0 using 1; ring
      have hd : HasDerivAt h ((1 + (a + u) ^ 2)⁻¹ - (1 + u ^ 2)⁻¹) u := by
        convert (h1.sub_const (Real.arctan a)).sub (Real.hasDerivAt_arctan u) using 1
        ring
      rw [hd.deriv]
      have hle : (1 + (a + u) ^ 2)⁻¹ ≤ (1 + u ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (by nlinarith)
      linarith
  have := hanti (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hb) hb
  simp only [h, add_zero, sub_self, Real.arctan_zero] at this
  linarith

lemma hasDerivAt_phiV_v (t v : ℝ) (hv : 0 < v) :
    HasDerivAt (fun s => (t / 2) * Real.log (t ^ 2 + s ^ 2) - t + s * Real.arctan (t / s))
      (Real.arctan (t / v)) v := by
  have hden : t ^ 2 + v ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun s => (t / 2) * Real.log (t ^ 2 + s ^ 2))
      (t * v / (t ^ 2 + v ^ 2)) v := by
    have ha : HasDerivAt (fun s : ℝ => t ^ 2 + s ^ 2) (2 * v) v := by
      simpa using (hasDerivAt_pow 2 v).const_add (t ^ 2)
    have hb := (ha.log hden).const_mul (t / 2)
    convert hb using 1; field_simp
  have h2 : HasDerivAt (fun s => s * Real.arctan (t / s))
      (Real.arctan (t / v) - t * v / (t ^ 2 + v ^ 2)) v := by
    have ha : HasDerivAt (fun s : ℝ => t / s) (-t / v ^ 2) v := by
      have := (hasDerivAt_inv hv.ne').const_mul t
      convert this using 1
      · ext s; rw [div_eq_mul_inv]
      · ring
    have hb : HasDerivAt (fun s => Real.arctan (t / s)) (1 / (1 + (t / v) ^ 2) * (-t / v ^ 2)) v :=
      (Real.hasDerivAt_arctan (t / v)).comp v ha
    have hc : HasDerivAt (fun s => s * Real.arctan (t / s))
        (1 * Real.arctan (t / v) + v * (1 / (1 + (t / v) ^ 2) * (-t / v ^ 2))) v :=
      (hasDerivAt_id v).mul hb
    convert hc using 1
    have h1v : 1 + (t / v) ^ 2 ≠ 0 := by positivity
    field_simp; ring
  have h3 := (h1.sub_const t).add h2
  convert h3 using 1; ring

lemma phiV_continuous_at_zero (t : ℝ) :
    Tendsto (fun v => phiV v t) (𝓝[>] 0) (𝓝 (phiV 0 t)) := by
  have heq : ∀ᶠ v in 𝓝[>] (0 : ℝ),
      phiV v t = (t / 2) * Real.log (t ^ 2 + v ^ 2) - t + v * Real.arctan (t / v) := by
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hvne : v ≠ 0 := (Set.mem_Ioi.mp hv).ne'
    simp [phiV, hvne]
  rw [tendsto_congr' heq]
  have hpart2 : Tendsto (fun v : ℝ => v * Real.arctan (t / v)) (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun v : ℝ => |v| * (Real.pi / 2)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun v : ℝ => |v| * (Real.pi / 2)) :=
        continuous_abs.mul continuous_const
      have h0 := hc.tendsto 0
      rw [abs_zero, zero_mul] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with v hv
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩)
      (abs_nonneg v)
  by_cases ht : t = 0
  · subst ht
    have h0 : (fun v : ℝ => (0 / 2) * Real.log (0 ^ 2 + v ^ 2) - 0 + v * Real.arctan (0 / v)) =
        fun _ => 0 := by ext v; simp
    rw [h0]; simp [phiV]
  · have hpart1 : Tendsto (fun v : ℝ => (t / 2) * Real.log (t ^ 2 + v ^ 2) - t)
        (𝓝[>] 0) (𝓝 (t * Real.log |t| - t)) := by
      have hc : ContinuousAt (fun v : ℝ => (t / 2) * Real.log (t ^ 2 + v ^ 2) - t) 0 := by
        have ht2 : t ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by
          have : 0 < t ^ 2 := sq_pos_of_ne_zero ht; positivity
        exact (continuousAt_const.mul ((continuousAt_const.add (continuousAt_id.pow 2)).log ht2)).sub
          continuousAt_const
      have hval : (t / 2) * Real.log (t ^ 2 + 0 ^ 2) - t = t * Real.log |t| - t := by
        rw [zero_pow (by norm_num), add_zero, ← sq_abs, Real.log_pow]; push_cast; ring
      rw [← hval]
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    have hcomb := hpart1.add hpart2
    simpa [phiV] using hcomb

lemma Gpot_le_f (x v : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hv : 0 ≤ v) :
    Gpot x v ≤ f x := by
  have hG0 : Gpot x 0 = f x := by
    unfold Gpot phiV f
    simp only [↓reduceIte]
    rw [abs_of_nonneg (by linarith : 0 ≤ 3 - x),
      abs_of_nonneg (by linarith : 0 ≤ 1 - x),
      abs_of_nonneg hx0]
    ring
  rw [← hG0]
  have hcont : ContinuousOn (fun s => Gpot x s) (Set.Ici 0) := by
    intro s hs
    rcases (Set.mem_Ici.mp hs).eq_or_lt with rfl | hs_pos
    · have h1 := phiV_continuous_at_zero (3 - x)
      have h2 := (phiV_continuous_at_zero (1 - x)).const_mul 3
      have h3 := (phiV_continuous_at_zero x).const_mul 2
      have hcomb := (h1.sub h2).sub h3
      rw [ContinuousWithinAt,
        show Set.Ici (0 : ℝ) = insert 0 (Set.Ioi 0) by ext u; simp [le_iff_eq_or_lt, eq_comm],
        nhdsWithin_insert, tendsto_sup]
      exact ⟨tendsto_pure_nhds _ _, hcomb⟩
    · have hderiv : HasDerivAt (fun s => Gpot x s)
          (Real.arctan ((3 - x) / s) - 3 * Real.arctan ((1 - x) / s) - 2 * Real.arctan (x / s)) s := by
        have heq : (fun u => Gpot x u) =ᶠ[𝓝 s]
            fun u => ((3 - x) / 2 * Real.log ((3 - x) ^ 2 + u ^ 2) - (3 - x) + u * Real.arctan ((3 - x) / u)) -
              3 * ((1 - x) / 2 * Real.log ((1 - x) ^ 2 + u ^ 2) - (1 - x) + u * Real.arctan ((1 - x) / u)) -
              2 * (x / 2 * Real.log (x ^ 2 + u ^ 2) - x + u * Real.arctan (x / u)) := by
          filter_upwards [eventually_gt_nhds hs_pos] with u hu
          simp [Gpot, phiV, hu.ne']
        exact (((hasDerivAt_phiV_v (3 - x) s hs_pos).sub
          ((hasDerivAt_phiV_v (1 - x) s hs_pos).const_mul 3)).sub
          ((hasDerivAt_phiV_v x s hs_pos).const_mul 2)).congr_of_eventuallyEq heq
      exact hderiv.continuousAt.continuousWithinAt
  have hanti : AntitoneOn (fun s => Gpot x s) (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont
    · intro s hs
      simp only [interior_Ici, Set.mem_Ioi] at hs
      have heq : (fun u => Gpot x u) =ᶠ[𝓝 s]
          fun u => ((3 - x) / 2 * Real.log ((3 - x) ^ 2 + u ^ 2) - (3 - x) + u * Real.arctan ((3 - x) / u)) -
            3 * ((1 - x) / 2 * Real.log ((1 - x) ^ 2 + u ^ 2) - (1 - x) + u * Real.arctan ((1 - x) / u)) -
            2 * (x / 2 * Real.log (x ^ 2 + u ^ 2) - x + u * Real.arctan (x / u)) := by
        filter_upwards [eventually_gt_nhds hs] with u hu
        simp [Gpot, phiV, hu.ne']
      exact (((hasDerivAt_phiV_v (3 - x) s hs).sub
        ((hasDerivAt_phiV_v (1 - x) s hs).const_mul 3)).sub
        ((hasDerivAt_phiV_v x s hs).const_mul 2)).congr_of_eventuallyEq heq
        |>.differentiableAt.differentiableWithinAt
    · intro s hs
      simp only [interior_Ici, Set.mem_Ioi] at hs
      have heq : (fun u => Gpot x u) =ᶠ[𝓝 s]
          fun u => ((3 - x) / 2 * Real.log ((3 - x) ^ 2 + u ^ 2) - (3 - x) + u * Real.arctan ((3 - x) / u)) -
            3 * ((1 - x) / 2 * Real.log ((1 - x) ^ 2 + u ^ 2) - (1 - x) + u * Real.arctan ((1 - x) / u)) -
            2 * (x / 2 * Real.log (x ^ 2 + u ^ 2) - x + u * Real.arctan (x / u)) := by
        filter_upwards [eventually_gt_nhds hs] with u hu
        simp [Gpot, phiV, hu.ne']
      have hd := (((hasDerivAt_phiV_v (3 - x) s hs).sub
        ((hasDerivAt_phiV_v (1 - x) s hs).const_mul 3)).sub
        ((hasDerivAt_phiV_v x s hs).const_mul 2)).congr_of_eventuallyEq heq
      rw [hd.deriv]
      set a : ℝ := (1 - x) / s
      set b : ℝ := x / s
      have ha : 0 ≤ a := div_nonneg (by linarith) hs.le
      have hb : 0 ≤ b := div_nonneg hx0 hs.le
      have h3x : (3 - x) / s = a + (a + (a + (b + b))) := by dsimp only [a, b]; field_simp; ring
      rw [h3x]
      have h1 := arctan_subadd a (a + (a + (b + b))) ha (by linarith)
      have h2 := arctan_subadd a (a + (b + b)) ha (by linarith)
      have h3 := arctan_subadd a (b + b) ha (by linarith)
      have h4 := arctan_subadd b b hb hb
      linarith
  exact hanti (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hv) hv

lemma hasDerivAt_phiV_t (v t : ℝ) (hv : 0 < v) :
    HasDerivAt (fun u => phiV v u) ((1 / 2) * Real.log (t ^ 2 + v ^ 2)) t := by
  have heq : (fun u => phiV v u) = fun u => (u / 2) * Real.log (u ^ 2 + v ^ 2) - u + v * Real.arctan (u / v) := by
    ext u; simp [phiV, hv.ne']
  rw [heq]
  have hden : t ^ 2 + v ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun u : ℝ => u / 2) (1 / 2) t := by
    simpa using (hasDerivAt_id t).div_const 2
  have h2 : HasDerivAt (fun u : ℝ => Real.log (u ^ 2 + v ^ 2)) (2 * t / (t ^ 2 + v ^ 2)) t := by
    have ha : HasDerivAt (fun u : ℝ => u ^ 2 + v ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).add_const (v ^ 2)
    simpa using ha.log hden
  have h3 : HasDerivAt (fun u : ℝ => v * Real.arctan (u / v)) (v ^ 2 / (t ^ 2 + v ^ 2)) t := by
    have ha : HasDerivAt (fun u : ℝ => u / v) (1 / v) t := by
      simpa using (hasDerivAt_id t).div_const v
    have hb := ((Real.hasDerivAt_arctan (t / v)).comp t ha).const_mul v
    convert hb using 1
    · ext u; rfl
    · have h1v : 1 + (t / v) ^ 2 ≠ 0 := by positivity
      field_simp; ring
  have hcomb := ((h1.mul h2).sub (hasDerivAt_id t)).add h3
  convert hcomb using 1
  · ext u; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id_eq]
  · field_simp; ring

lemma phiV_neg (v t : ℝ) : phiV v (-t) = -phiV v t := by
  unfold phiV
  split_ifs
  · rw [abs_neg]; ring
  · rw [neg_sq, show -t / v = -(t / v) by ring, Real.arctan_neg]; ring

lemma cell_mvt_bound (L : ℝ → ℝ) (j k : ℕ) (y a b : ℝ)
    (hL_cont : Continuous L)
    (hL_deriv : ∀ ξ : ℝ, HasDerivAt L ((ξ - j) / ((ξ - j) ^ 2 + y ^ 2)) ξ)
    (hge4 : (4 : ℝ) ≤ |(k : ℝ) - j|)
    (hab : a < b) (ha_lo : (k : ℝ) - 1 / 4 ≤ a) (hb_hi : b ≤ (k : ℝ) + 5 / 4) :
    |L b - L a| ≤ (2 / |(k : ℝ) - j|) * (b - a) := by
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope L
    (fun t => (t - j) / ((t - j) ^ 2 + y ^ 2)) hab
    (fun t _ => hL_cont.continuousAt.continuousWithinAt)
    (fun t _ => hL_deriv t)
  have hξ_k : |ξ - k| ≤ 5 / 4 := by
    rw [abs_le]; constructor <;> linarith [hξ.1, hξ.2]
  have hξ_j : |(k : ℝ) - j| / 2 ≤ |ξ - j| := by
    have htri : |(k : ℝ) - j| ≤ |ξ - j| + |ξ - k| := by
      have h1 := abs_add_le (ξ - j) ((k : ℝ) - ξ)
      rw [show (ξ - j) + ((k : ℝ) - ξ) = (k : ℝ) - j by ring, abs_sub_comm (k : ℝ) ξ] at h1
      exact h1
    linarith
  have hξ_pos : 0 < |ξ - j| := by linarith
  have hderiv_le : |(ξ - j) / ((ξ - j) ^ 2 + y ^ 2)| ≤ 2 / |(k : ℝ) - j| := by
    rw [abs_div, abs_of_pos (by nlinarith [sq_pos_of_pos hξ_pos, sq_abs (ξ - j), sq_nonneg y] : 0 < (ξ - j) ^ 2 + y ^ 2)]
    calc |ξ - j| / ((ξ - j) ^ 2 + y ^ 2)
        ≤ |ξ - j| / (ξ - j) ^ 2 := by
          apply div_le_div_of_nonneg_left (abs_nonneg _) (by rw [← sq_abs]; positivity)
          linarith [sq_nonneg y]
      _ = 1 / |ξ - j| := by rw [← sq_abs]; field_simp [hξ_pos.ne']
      _ ≤ 1 / (|(k : ℝ) - j| / 2) := one_div_le_one_div_of_le (by linarith) hξ_j
      _ = 2 / |(k : ℝ) - j| := by ring
  have hba : b - a ≠ 0 := by linarith
  have hdiff : L b - L a = ((ξ - j) / ((ξ - j) ^ 2 + y ^ 2)) * (b - a) := by
    rw [hslope]; field_simp [hba]
  rw [hdiff, abs_mul, abs_of_pos (by linarith : 0 < b - a)]
  exact mul_le_mul_of_nonneg_right hderiv_le (by linarith)

lemma cell_diff_far_bound (L : ℝ → ℝ) (j k : ℕ) (δ y : ℝ)
    (hL_cont : Continuous L)
    (hL_deriv : ∀ ξ : ℝ, HasDerivAt L ((ξ - j) / ((ξ - j) ^ 2 + y ^ 2)) ξ)
    (hδ_lo : -(1 / 4 : ℝ) ≤ δ) (hδ_hi : δ ≤ 5 / 4)
    (hge4 : (4 : ℝ) ≤ |(k : ℝ) - j|) :
    |∫ u in (k : ℝ)..((k : ℝ) + 1), (L ((k : ℝ) + δ) - L u)| ≤ 3 / |(k : ℝ) - j| := by
  have hkj_pos : 0 < |(k : ℝ) - j| := by linarith
  have hpt : ∀ u ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1),
      |L ((k : ℝ) + δ) - L u| ≤ 3 / |(k : ℝ) - j| := by
    intro u hu
    rcases lt_trichotomy ((k : ℝ) + δ) u with hlt | heq | hgt
    · rw [abs_sub_comm]
      calc |L u - L ((k : ℝ) + δ)|
          ≤ (2 / |(k : ℝ) - j|) * (u - ((k : ℝ) + δ)) :=
            cell_mvt_bound L j k y _ _ hL_cont hL_deriv hge4 hlt (by linarith) (by linarith [hu.2])
        _ ≤ (2 / |(k : ℝ) - j|) * (5 / 4) :=
            mul_le_mul_of_nonneg_left (by linarith [hu.2]) (by positivity)
        _ ≤ 3 / |(k : ℝ) - j| := by
            rw [show (2 / |(k : ℝ) - j|) * (5 / 4) = (5 / 2) / |(k : ℝ) - j| by ring]
            exact div_le_div_of_nonneg_right (by norm_num) hkj_pos.le
    · rw [heq, sub_self, abs_zero]; positivity
    · calc |L ((k : ℝ) + δ) - L u|
          ≤ (2 / |(k : ℝ) - j|) * (((k : ℝ) + δ) - u) :=
            cell_mvt_bound L j k y _ _ hL_cont hL_deriv hge4 hgt (by linarith [hu.1]) (by linarith)
        _ ≤ (2 / |(k : ℝ) - j|) * (5 / 4) :=
            mul_le_mul_of_nonneg_left (by linarith [hu.1]) (by positivity)
        _ ≤ 3 / |(k : ℝ) - j| := by
            rw [show (2 / |(k : ℝ) - j|) * (5 / 4) = (5 / 2) / |(k : ℝ) - j| by ring]
            exact div_le_div_of_nonneg_right (by norm_num) hkj_pos.le
  have hcont : Continuous (fun u => L ((k : ℝ) + δ) - L u) := continuous_const.sub hL_cont
  calc |∫ u in (k : ℝ)..((k : ℝ) + 1), (L ((k : ℝ) + δ) - L u)|
      ≤ ∫ u in (k : ℝ)..((k : ℝ) + 1), |L ((k : ℝ) + δ) - L u| :=
        intervalIntegral.abs_integral_le_integral_abs (by linarith)
    _ ≤ ∫ _ in (k : ℝ)..((k : ℝ) + 1), (3 / |(k : ℝ) - j|) :=
        intervalIntegral.integral_mono_on (by linarith) (hcont.abs.intervalIntegrable _ _)
          intervalIntegrable_const hpt
    _ = 3 / |(k : ℝ) - j| := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

lemma cell_diff_bound (n j k : ℕ) (δ y : ℝ) (hn : 1 ≤ n) (hj : j < n)
    (hy0 : 0 < y) (hy : y ≤ 10 * (n : ℝ)) (hk : k ≤ 3 * n)
    (hδ_lo : -(1 / 4 : ℝ) ≤ δ) (hδ_hi : δ ≤ 5 / 4) (hδ_near : (1 / 4 : ℝ) ≤ |(k : ℝ) + δ - j|) :
    |(1 / 2) * Real.log (((k : ℝ) + δ - j) ^ 2 + y ^ 2) -
      (phiV y ((k : ℝ) + 1 - j) - phiV y ((k : ℝ) - j))| ≤
      if |(k : ℝ) - j| ≤ 3 then 4 * Real.log (20 * (n : ℝ))
      else 3 / |(k : ℝ) - j| := by
  have hδ_abs : |δ| ≤ 5 / 4 := abs_le.mpr ⟨by linarith, hδ_hi⟩
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog20 : 2 < Real.log (20 * (n : ℝ)) := by
    have h1 : Real.exp 2 < 20 * (n : ℝ) := by
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have he2 : Real.exp 2 < 9 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
      linarith
    rwa [← Real.exp_lt_exp, Real.exp_log (by positivity)]
  set lam : ℝ → ℝ := fun u => (1 / 2) * Real.log ((u - j) ^ 2 + y ^ 2)
  have hlam_cont : Continuous lam :=
    continuous_const.mul (((continuous_id.sub continuous_const).pow 2).add continuous_const
      |>.log (fun u => by
        have hpos : 0 < (u - j) ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (u - j), sq_pos_of_pos hy0]
        exact hpos.ne'))
  have hcell_int : phiV y ((k : ℝ) + 1 - j) - phiV y ((k : ℝ) - j) =
      ∫ u in (k : ℝ)..((k : ℝ) + 1), lam u := by
    have hderiv : ∀ u ∈ Set.uIcc (k : ℝ) ((k : ℝ) + 1),
        HasDerivAt (fun t => phiV y (t - j)) (lam u) u := by
      intro u _
      have h1 := (hasDerivAt_phiV_t y (u - j) hy0).comp u ((hasDerivAt_id u).sub_const (j : ℝ))
      convert h1 using 1
      · ext t; rfl
      · ring
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hlam_cont.intervalIntegrable _ _)).symm
  rw [hcell_int]
  have hsub_int : lam ((k : ℝ) + δ) - ∫ u in (k : ℝ)..((k : ℝ) + 1), lam u =
      ∫ u in (k : ℝ)..((k : ℝ) + 1), (lam ((k : ℝ) + δ) - lam u) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hlam_cont.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [show (1 / 2) * Real.log (((k : ℝ) + δ - j) ^ 2 + y ^ 2) = lam ((k : ℝ) + δ) from rfl]
  split_ifs with hnear
  · -- Near cell: |k - j| ≤ 3
    have hsample : |lam ((k : ℝ) + δ) - Real.log n| ≤ 2 * Real.log (20 * (n : ℝ)) := by
      dsimp only [lam]
      have hsq_lo : (1 / 16 : ℝ) ≤ ((k : ℝ) + δ - j) ^ 2 + y ^ 2 := by
        have := sq_le_sq' (by linarith [abs_nonneg ((k : ℝ) + δ - j)]) hδ_near
        rw [sq_abs] at this; nlinarith [sq_nonneg y]
      have hsq_hi : ((k : ℝ) + δ - j) ^ 2 + y ^ 2 ≤ (20 * (n : ℝ)) ^ 2 := by
        have habs : |(k : ℝ) + δ - j| ≤ 5 * (n : ℝ) := by
          have : |(k : ℝ) + δ - j| ≤ |(k : ℝ) - j| + |δ| := by
            have := abs_add_le ((k : ℝ) - j) δ
            rwa [show (k : ℝ) - j + δ = (k : ℝ) + δ - j by ring] at this
          linarith
        have hsq1 : ((k : ℝ) + δ - j) ^ 2 ≤ (5 * (n : ℝ)) ^ 2 := by
          rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg ((k : ℝ) + δ - j)]) habs
        nlinarith [sq_nonneg y]
      have hlog_hi : (1 / 2) * Real.log (((k : ℝ) + δ - j) ^ 2 + y ^ 2) ≤ Real.log (20 * (n : ℝ)) := by
        have := Real.log_le_log (by positivity) hsq_hi
        rw [Real.log_pow] at this; push_cast at this; linarith
      have hlog_lo : -Real.log (20 * (n : ℝ)) ≤ (1 / 2) * Real.log (((k : ℝ) + δ - j) ^ 2 + y ^ 2) := by
        have h1 : (20 * (n : ℝ))⁻¹ ^ 2 ≤ (1 / 16 : ℝ) := by
          rw [inv_pow]
          have : (16 : ℝ) ≤ (20 * (n : ℝ)) ^ 2 := by nlinarith
          exact (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by linarith)
        have h2 := Real.log_le_log (by positivity) (h1.trans hsq_lo)
        rw [Real.log_pow, Real.log_inv] at h2; push_cast at h2; linarith
      have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg hnR
      have hlogn_le : Real.log n ≤ Real.log (20 * (n : ℝ)) :=
        Real.log_le_log (by positivity) (by linarith)
      rw [abs_le]; constructor <;> linarith
    have hint_bound : |(∫ u in (k : ℝ)..((k : ℝ) + 1), lam u) - Real.log n| ≤
        2 * Real.log (20 * (n : ℝ)) := by
      have hupper : ∫ u in (k : ℝ)..((k : ℝ) + 1), lam u ≤ Real.log (20 * (n : ℝ)) := by
        calc ∫ u in (k : ℝ)..((k : ℝ) + 1), lam u
            ≤ ∫ _ in (k : ℝ)..((k : ℝ) + 1), Real.log (20 * (n : ℝ)) := by
              refine intervalIntegral.integral_mono_on (by linarith) (hlam_cont.intervalIntegrable _ _)
                intervalIntegrable_const fun u hu => ?_
              have habs : |u - j| ≤ 4 * (n : ℝ) := by
                rw [abs_le] at hnear ⊢; constructor <;> linarith [hu.1, hu.2]
              have hsq : (u - j) ^ 2 + y ^ 2 ≤ (20 * (n : ℝ)) ^ 2 := by
                have h1 : (u - j) ^ 2 ≤ (4 * (n : ℝ)) ^ 2 := by
                  rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (u - j)]) habs
                nlinarith [sq_nonneg y]
              have := Real.log_le_log (by positivity) hsq
              rw [Real.log_pow] at this; push_cast at this; dsimp only [lam]; linarith
          _ = Real.log (20 * (n : ℝ)) := by simp
      have hlower : -2 ≤ ∫ u in (k : ℝ)..((k : ℝ) + 1), lam u := by
        by_cases hfar1 : (1 : ℝ) ≤ (k : ℝ) - j
        · have hnn : 0 ≤ ∫ u in (k : ℝ)..((k : ℝ) + 1), lam u := by
            refine intervalIntegral.integral_nonneg (by linarith) fun u hu => ?_
            dsimp only [lam]
            have : 1 ≤ (u - j) ^ 2 + y ^ 2 := by nlinarith [hu.1, sq_nonneg y]
            exact mul_nonneg (by norm_num) (Real.log_nonneg this)
          linarith
        · by_cases hfar2 : (k : ℝ) + 1 - j ≤ -1
          · have hnn : 0 ≤ ∫ u in (k : ℝ)..((k : ℝ) + 1), lam u := by
              refine intervalIntegral.integral_nonneg (by linarith) fun u hu => ?_
              dsimp only [lam]
              have : 1 ≤ (u - j) ^ 2 + y ^ 2 := by nlinarith [hu.2, sq_nonneg y]
              exact mul_nonneg (by norm_num) (Real.log_nonneg this)
            linarith
          · have hkj_cases : (k : ℝ) = (j : ℝ) ∨ (k : ℝ) + 1 = (j : ℝ) := by
              have h1 : ¬ (j + 1 ≤ k) := fun h => hfar1 (by
                have : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast h
                push_cast at this; linarith)
              have h2 : ¬ (k + 2 ≤ j) := fun h => hfar2 (by
                have : ((k + 2 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast h
                push_cast at this; linarith)
              have : k = j ∨ k + 1 = j := by omega
              rcases this with rfl | h
              · exact Or.inl rfl
              · exact Or.inr (by exact_mod_cast h)
            rw [← hcell_int]
            have hphi1 : -1 ≤ phiV y 1 - phiV y 0 := by
              simp only [phiV, if_neg hy0.ne']
              have hlog : 0 ≤ (1 / 2 : ℝ) * Real.log (1 ^ 2 + y ^ 2) :=
                mul_nonneg (by norm_num) (Real.log_nonneg (by nlinarith [sq_nonneg y]))
              have hatan : 0 ≤ y * Real.arctan (1 / y) :=
                mul_nonneg hy0.le (Real.arctan_nonneg.mpr (by positivity))
              simp only [zero_div, zero_mul, sub_zero, Real.arctan_zero, add_zero, mul_zero]
              linarith
            rcases hkj_cases with h | h
            · rw [h, sub_self, show (j : ℝ) + 1 - j = 1 by ring]; linarith
            · rw [show (k : ℝ) + 1 - j = 0 by linarith,
                show (k : ℝ) - j = -1 by linarith, phiV_neg]
              simp only [phiV, if_neg hy0.ne'] at hphi1 ⊢
              simp only [zero_div, zero_mul, sub_zero, Real.arctan_zero, add_zero, mul_zero] at hphi1 ⊢
              linarith
      have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg hnR
      have hlogn_le : Real.log n ≤ Real.log (20 * (n : ℝ)) :=
        Real.log_le_log (by positivity) (by linarith)
      rw [abs_le]; constructor <;> linarith
    calc |lam ((k : ℝ) + δ) - ∫ u in (k : ℝ)..((k : ℝ) + 1), lam u|
        = |(lam ((k : ℝ) + δ) - Real.log n) - ((∫ u in (k : ℝ)..((k : ℝ) + 1), lam u) - Real.log n)| := by
          ring_nf
      _ ≤ |lam ((k : ℝ) + δ) - Real.log n| + |(∫ u in (k : ℝ)..((k : ℝ) + 1), lam u) - Real.log n| :=
          abs_sub _ _
      _ ≤ 2 * Real.log (20 * (n : ℝ)) + 2 * Real.log (20 * (n : ℝ)) := add_le_add hsample hint_bound
      _ = 4 * Real.log (20 * (n : ℝ)) := by ring
  · -- Far cell: |k - j| > 3, so |k - j| ≥ 4 (since k, j are integers!)
    push Not at hnear
    have hnatAbs_eq : (Int.natAbs ((k : ℤ) - j) : ℝ) = |(k : ℝ) - j| := by
      have h1 : (Int.natAbs ((k : ℤ) - j) : ℤ) = |(k : ℤ) - j| := Int.natCast_natAbs _
      have h2 : ((Int.natAbs ((k : ℤ) - j) : ℤ) : ℝ) = ((|(k : ℤ) - j| : ℤ) : ℝ) := congr_arg Int.cast h1
      simpa [Int.cast_abs] using h2
    have hge4 : (4 : ℝ) ≤ |(k : ℝ) - j| := by
      have : 4 ≤ Int.natAbs ((k : ℤ) - j) := by
        by_contra hlt; push Not at hlt
        have h3 : (Int.natAbs ((k : ℤ) - j) : ℝ) ≤ 3 := by exact_mod_cast (by omega : Int.natAbs ((k : ℤ) - j) ≤ 3)
        linarith
      rw [← hnatAbs_eq]; exact_mod_cast this
    rw [hsub_int]
    have hlam_deriv : ∀ ξ : ℝ, HasDerivAt lam ((ξ - j) / ((ξ - j) ^ 2 + y ^ 2)) ξ := by
      intro ξ
      have hden : (ξ - j) ^ 2 + y ^ 2 ≠ 0 := by positivity
      have h1 : HasDerivAt (fun t : ℝ => t - j) 1 ξ := (hasDerivAt_id ξ).sub_const (j : ℝ)
      have h2 : HasDerivAt (fun t : ℝ => (t - j) ^ 2 + y ^ 2) (2 * (ξ - j) ^ (2 - 1) * 1) ξ :=
        ((hasDerivAt_pow 2 (ξ - j)).comp ξ h1).add_const (y ^ 2)
      have h3 := (h2.log hden).const_mul (1 / 2)
      convert h3 using 1
      ring
    exact cell_diff_far_bound lam j k δ y hlam_cont hlam_deriv hδ_lo hδ_hi hge4

/-! ### 8. Proof of beta_height (Lemma 6) -/

lemma phiV_scale (c v t : ℝ) (hc : 0 < c) (hv : 0 < v) :
    c * phiV (v / c) (t / c) = phiV v t - t * Real.log c := by
  have hvc : 0 < v / c := div_pos hv hc
  simp only [phiV, if_neg hvc.ne', if_neg hv.ne']
  have hsq : (t / c) ^ 2 + (v / c) ^ 2 = (t ^ 2 + v ^ 2) / c ^ 2 := by ring
  have htv_pos : 0 < t ^ 2 + v ^ 2 := by positivity
  have hlog : Real.log ((t / c) ^ 2 + (v / c) ^ 2) = Real.log (t ^ 2 + v ^ 2) - 2 * Real.log c := by
    rw [hsq, Real.log_div htv_pos.ne' (pow_ne_zero 2 hc.ne'), Real.log_pow]; push_cast; ring
  have hdiv : (t / c) / (v / c) = t / v := by field_simp [hc.ne', hv.ne']
  rw [hlog, hdiv]
  field_simp [hc.ne']
  ring

lemma n_mul_Gpot (n j : ℕ) (y : ℝ) (hn : 1 ≤ n) (hy : 0 < y) :
    (n : ℝ) * Gpot ((j : ℝ) / n) (y / n) =
      phiV y (3 * (n : ℝ) - j) - 3 * phiV y ((n : ℝ) - j) - 2 * phiV y (j : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  unfold Gpot
  have h1 : 3 - (j : ℝ) / n = (3 * (n : ℝ) - j) / n := by field_simp [hn0.ne']
  have h2 : 1 - (j : ℝ) / n = ((n : ℝ) - j) / n := by field_simp [hn0.ne']
  rw [h1, h2]
  have s1 := phiV_scale (n : ℝ) y (3 * (n : ℝ) - j) hn0 hy
  have s2 := phiV_scale (n : ℝ) y ((n : ℝ) - j) hn0 hy
  have s3 := phiV_scale (n : ℝ) y (j : ℝ) hn0 hy
  linarith

lemma phiV_telescope (y : ℝ) (j a b : ℕ) (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (phiV y ((k : ℝ) + 1 - j) - phiV y ((k : ℝ) - j)) =
      phiV y ((b : ℝ) - j) - phiV y ((a : ℝ) - j) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]
    push_cast; ring

lemma harmonic_Icc_bound (m : ℕ) (hm : 4 ≤ m) :
    ∑ d ∈ Finset.Icc 4 m, (1 : ℝ) / d ≤ Real.log (m : ℝ) := by
  have hstep : ∀ d ∈ Finset.Icc 4 m, (1 : ℝ) / (d : ℝ) ≤ Real.log (d : ℝ) - Real.log ((d : ℝ) - 1) := by
    intro d hd
    have hd4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
    have hpos : 0 < ((d : ℝ) - 1) / (d : ℝ) := div_pos (by linarith) (by linarith)
    have hle := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_div (by linarith) (by linarith)] at hle
    have hsub : ((d : ℝ) - 1) / (d : ℝ) - 1 = -(1 / (d : ℝ)) := by field_simp; ring
    linarith
  have hsum := Finset.sum_le_sum hstep
  have htel : ∑ d ∈ Finset.Icc 4 m, (Real.log (d : ℝ) - Real.log ((d : ℝ) - 1)) =
      Real.log (m : ℝ) - Real.log 3 := by
    have hIcc : Finset.Icc 4 m = Finset.Ico 4 (m + 1) := rfl
    rw [hIcc]
    have haux : ∀ k : ℕ, 4 ≤ k →
        ∑ d ∈ Finset.Ico 4 k, (Real.log (d : ℝ) - Real.log ((d : ℝ) - 1)) =
          Real.log ((k : ℝ) - 1) - Real.log 3 := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ r hr ih =>
        rw [Finset.sum_Ico_succ_top hr, ih]
        push_cast; ring
    have hres := haux (m + 1) (by omega)
    push_cast at hres
    simpa using hres
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  linarith

lemma cell_err_sum_bound (n j : ℕ) (S : Finset ℕ) (hn : 1 ≤ n) (hj : j < n)
    (hS : S ⊆ Finset.range (3 * n)) :
    ∑ k ∈ S, (if |(k : ℝ) - j| ≤ 3 then 4 * Real.log (20 * (n : ℝ)) else 3 / |(k : ℝ) - j|) ≤
      34 * Real.log (20 * (n : ℝ)) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog20_pos : 0 ≤ Real.log (20 * (n : ℝ)) := Real.log_nonneg (by linarith)
  have hnonneg : ∀ k ∈ Finset.range (3 * n),
      0 ≤ (if |(k : ℝ) - j| ≤ 3 then 4 * Real.log (20 * (n : ℝ)) else 3 / |(k : ℝ) - j|) := by
    intro k _
    split_ifs <;> positivity
  have hsub : ∑ k ∈ S, (if |(k : ℝ) - j| ≤ 3 then 4 * Real.log (20 * (n : ℝ)) else 3 / |(k : ℝ) - j|) ≤
      ∑ k ∈ Finset.range (3 * n),
        (if |(k : ℝ) - j| ≤ 3 then 4 * Real.log (20 * (n : ℝ)) else 3 / |(k : ℝ) - j|) :=
    Finset.sum_le_sum_of_subset_of_nonneg hS fun k hk _ => hnonneg k hk
  refine hsub.trans ?_
  set f_err : ℕ → ℝ := fun k =>
    if |(k : ℝ) - j| ≤ 3 then 4 * Real.log (20 * (n : ℝ)) else 3 / |(k : ℝ) - j|
  set S_near : Finset ℕ := (Finset.range (3 * n)).filter (fun k : ℕ => |(k : ℝ) - j| ≤ 3)
  set S_R : Finset ℕ := (Finset.range (3 * n)).filter (fun k : ℕ => j + 4 ≤ k)
  set S_L : Finset ℕ := (Finset.range (3 * n)).filter (fun k : ℕ => k + 4 ≤ j)
  have hsplit : ∑ k ∈ Finset.range (3 * n), f_err k ≤
      (∑ _k ∈ S_near, 4 * Real.log (20 * (n : ℝ))) +
      (∑ k ∈ S_R, 3 / ((k : ℝ) - j)) +
      (∑ k ∈ S_L, 3 / ((j : ℝ) - k)) := by
    have hfilt := (Finset.sum_filter_add_sum_filter_not (Finset.range (3 * n))
      (fun k : ℕ => |(k : ℝ) - j| ≤ 3) f_err).symm
    rw [hfilt]
    have hnear_eq : ∑ k ∈ S_near, f_err k = ∑ _k ∈ S_near, 4 * Real.log (20 * (n : ℝ)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [f_err, if_pos (Finset.mem_filter.mp hk).2]
    rw [hnear_eq, add_assoc]
    refine add_le_add (le_refl _) ?_
    have hfar_sub : (Finset.range (3 * n)).filter (fun k : ℕ => ¬|(k : ℝ) - j| ≤ 3) ⊆ S_R ∪ S_L := by
      intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkR, hnot⟩
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hkj : j + 4 ≤ k
      · exact Or.inl ⟨hkR, hkj⟩
      · by_cases hjk : k + 4 ≤ j
        · exact Or.inr ⟨hkR, hjk⟩
        · exfalso; apply hnot
          have h1 : (k : ℝ) - j ≤ 3 := by
            have : (k : ℝ) ≤ (j : ℝ) + 3 := by exact_mod_cast (by omega : k ≤ j + 3)
            linarith
          have h2 : -(3 : ℝ) ≤ (k : ℝ) - j := by
            have : (j : ℝ) ≤ (k : ℝ) + 3 := by exact_mod_cast (by omega : j ≤ k + 3)
            linarith
          exact abs_le.mpr ⟨h2, h1⟩
    have hdisj : Disjoint S_R S_L := by
      rw [Finset.disjoint_filter]; intro k _ h1 h2; omega
    have hle1 : ∑ k ∈ (Finset.range (3 * n)).filter (fun k : ℕ => ¬|(k : ℝ) - j| ≤ 3), f_err k ≤
        ∑ k ∈ S_R ∪ S_L, f_err k := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hfar_sub fun k hk _ => ?_
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hk
      rcases hk with ⟨hkR, _⟩ | ⟨hkR, _⟩ <;> exact hnonneg k hkR
    refine hle1.trans ?_
    rw [Finset.sum_union hdisj]
    apply add_le_add
    · refine Finset.sum_le_sum fun k hk => ?_
      have hkj : j + 4 ≤ k := (Finset.mem_filter.mp hk).2
      have hge4 : (4 : ℝ) ≤ (k : ℝ) - j := by
        have : (j : ℝ) + 4 ≤ (k : ℝ) := by exact_mod_cast hkj
        linarith
      have hnot : ¬|(k : ℝ) - j| ≤ 3 := by rw [abs_of_pos (by linarith)]; linarith
      simp only [f_err, if_neg hnot, abs_of_pos (by linarith : 0 < (k : ℝ) - j)]; exact le_refl _
    · refine Finset.sum_le_sum fun k hk => ?_
      have hjk : k + 4 ≤ j := (Finset.mem_filter.mp hk).2
      have hge4 : (4 : ℝ) ≤ (j : ℝ) - k := by
        have : (k : ℝ) + 4 ≤ (j : ℝ) := by exact_mod_cast hjk
        linarith
      have hnot : ¬|(k : ℝ) - j| ≤ 3 := by
        rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
      simp only [f_err, if_neg hnot, abs_sub_comm (k : ℝ) j, abs_of_pos (by linarith : 0 < (j : ℝ) - k)]
      exact le_refl _
  have hnear_card : S_near.card ≤ 7 := by
    have hsub7 : S_near ⊆ Finset.Icc (j - 3) (j + 3) := by
      intro k hk
      have habs := abs_le.mp (Finset.mem_filter.mp hk).2
      rw [Finset.mem_Icc]
      have h1 : k ≤ j + 3 := by
        by_contra h; push Not at h
        have : (j : ℝ) + 4 ≤ (k : ℝ) := by exact_mod_cast h
        linarith
      have h2 : j - 3 ≤ k := by
        by_contra h; push Not at h
        have : (k : ℝ) + 4 ≤ (j : ℝ) := by exact_mod_cast (by omega : k + 4 ≤ j)
        linarith
      exact ⟨h2, h1⟩
    calc S_near.card ≤ (Finset.Icc (j - 3) (j + 3)).card := Finset.card_le_card hsub7
      _ = j + 3 + 1 - (j - 3) := Nat.card_Icc _ _
      _ ≤ 7 := by omega
  have hnear_bound : ∑ _k ∈ S_near, 4 * Real.log (20 * (n : ℝ)) ≤ 28 * Real.log (20 * (n : ℝ)) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc : (S_near.card : ℝ) ≤ 7 := by exact_mod_cast hnear_card
    nlinarith
  have hlog_le : Real.log ((3 * n + 4 : ℕ) : ℝ) ≤ Real.log (20 * (n : ℝ)) := by
    apply Real.log_le_log (by positivity)
    push_cast; linarith
  have hharm := harmonic_Icc_bound (3 * n + 4) (by omega)
  have hright_bound : ∑ k ∈ S_R, 3 / ((k : ℝ) - j) ≤ 3 * Real.log (20 * (n : ℝ)) := by
    have hinj : Set.InjOn (fun k : ℕ => k - j) (S_R : Set ℕ) := by
      intro k1 hk1 k2 hk2 h
      dsimp only at h
      have h1 : j + 4 ≤ k1 := (Finset.mem_filter.mp hk1).2
      have h2 : j + 4 ≤ k2 := (Finset.mem_filter.mp hk2).2
      omega
    have himg : S_R.image (fun k => k - j) ⊆ Finset.Icc 4 (3 * n + 4) := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨k, hk, rfl⟩
      rcases Finset.mem_filter.mp hk with ⟨hkR, hkj⟩
      rw [Finset.mem_range] at hkR
      rw [Finset.mem_Icc]; omega
    have hEq : ∑ k ∈ S_R, 3 / ((k : ℝ) - j) =
        ∑ d ∈ S_R.image (fun k => k - j), 3 * ((1 : ℝ) / (d : ℝ)) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkj : j ≤ k := by have := (Finset.mem_filter.mp hk).2; omega
      rw [Nat.cast_sub hkj]; ring
    rw [hEq]
    calc ∑ d ∈ S_R.image (fun k => k - j), 3 * ((1 : ℝ) / (d : ℝ))
        ≤ ∑ d ∈ Finset.Icc 4 (3 * n + 4), 3 * ((1 : ℝ) / (d : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg fun d _ _ => by positivity
      _ = 3 * ∑ d ∈ Finset.Icc 4 (3 * n + 4), (1 : ℝ) / (d : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 3 * Real.log (20 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (hharm.trans hlog_le) (by norm_num)
  have hleft_bound : ∑ k ∈ S_L, 3 / ((j : ℝ) - k) ≤ 3 * Real.log (20 * (n : ℝ)) := by
    have hinj : Set.InjOn (fun k : ℕ => j - k) (S_L : Set ℕ) := by
      intro k1 hk1 k2 hk2 h
      dsimp only at h
      have h1 : k1 + 4 ≤ j := (Finset.mem_filter.mp hk1).2
      have h2 : k2 + 4 ≤ j := (Finset.mem_filter.mp hk2).2
      omega
    have himg : S_L.image (fun k => j - k) ⊆ Finset.Icc 4 (3 * n + 4) := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨k, hk, rfl⟩
      rcases Finset.mem_filter.mp hk with ⟨hkR, hjk⟩
      rw [Finset.mem_Icc]; omega
    have hEq : ∑ k ∈ S_L, 3 / ((j : ℝ) - k) =
        ∑ d ∈ S_L.image (fun k => j - k), 3 * ((1 : ℝ) / (d : ℝ)) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hjk : k ≤ j := by have := (Finset.mem_filter.mp hk).2; omega
      rw [Nat.cast_sub hjk]; ring
    rw [hEq]
    calc ∑ d ∈ S_L.image (fun k => j - k), 3 * ((1 : ℝ) / (d : ℝ))
        ≤ ∑ d ∈ Finset.Icc 4 (3 * n + 4), 3 * ((1 : ℝ) / (d : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg fun d _ _ => by positivity
      _ = 3 * ∑ d ∈ Finset.Icc 4 (3 * n + 4), (1 : ℝ) / (d : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 3 * Real.log (20 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (hharm.trans hlog_le) (by norm_num)
  linarith

lemma log_norm_lineA_sub (a r y : ℝ) (hy : y ≠ 0) :
    Real.log ‖((a : ℂ) + Complex.I * y) - (r : ℂ)‖ =
      (1 / 2) * Real.log ((r - a) ^ 2 + |y| ^ 2) := by
  have hnorm_sq : ‖((a : ℂ) + Complex.I * y) - (r : ℂ)‖ ^ 2 = (r - a) ^ 2 + |y| ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero,
      Complex.sub_im, Complex.add_im, Complex.mul_im, one_mul, sub_zero, sq_abs]
    ring
  have hnorm_pos : 0 < ‖((a : ℂ) + Complex.I * y) - (r : ℂ)‖ := by
    have hpos : 0 < ‖((a : ℂ) + Complex.I * y) - (r : ℂ)‖ ^ 2 := by
      rw [hnorm_sq]; positivity
    exact lt_of_le_of_ne (norm_nonneg _) (fun h => by rw [← h] at hpos; norm_num at hpos)
  have h := congr_arg Real.log hnorm_sq
  rw [Real.log_pow] at h
  push_cast at h
  linarith

lemma Kij0_norm_eq (n j : ℕ) (z : ℂ) :
    ‖Kij n j 0 z‖ =
      (∏ k ∈ Finset.Ico n (3 * n), ‖z - (((k : ℝ) + 1 : ℝ) : ℂ)‖) /
      (((∏ k ∈ Finset.Ico j n, ‖z - (k : ℂ)‖) ^ 2) *
       ((∏ k ∈ Finset.range j, ‖z - (((k : ℝ) - 1 / 2 : ℝ) : ℂ)‖) ^ 2) *
       ‖z - (((j : ℝ) - 1 / 2 : ℝ) : ℂ)‖ ^ 2) := by
  have hN0_eq : (N n 0).eval₂ (Rat.castHom ℂ) z =
      ∏ k ∈ Finset.Ico n (3 * n), (z - (((k : ℝ) + 1 : ℝ) : ℂ)) := by
    unfold N P
    simp only [↓reduceIte, eval2_finset_prod, Polynomial.eval₂_sub, Polynomial.eval₂_X,
      Polynomial.eval₂_C, eq_ratCast, Rat.cast_natCast]
    refine Finset.prod_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_Ico]; omega
    · intro m1 hm1 m2 hm2 h; rw [Finset.mem_Icc] at hm1 hm2; omega
    · intro k hk; rw [Finset.mem_Ico] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro m hm; rw [Finset.mem_Icc] at hm
      have h1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [h1]; push_cast; rfl
  unfold Kij
  rw [hN0_eq, norm_div, norm_mul, norm_prod, norm_prod, norm_prod]
  have hD1 : (∏ k ∈ Finset.Ico j n, ‖(z - (k : ℂ)) ^ 2‖) =
      (∏ k ∈ Finset.Ico j n, ‖z - (k : ℂ)‖) ^ 2 := by
    rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun _ _ => norm_pow _ 2
  have hD2 : (∏ k ∈ Finset.range (j + 1), ‖(z + 1 / 2 - (k : ℂ)) ^ 2‖) =
      (∏ k ∈ Finset.range j, ‖z - (((k : ℝ) - 1 / 2 : ℝ) : ℂ)‖) ^ 2 *
        ‖z - (((j : ℝ) - 1 / 2 : ℝ) : ℂ)‖ ^ 2 := by
    rw [Finset.prod_range_succ, norm_pow, ← Finset.prod_pow]
    congr 1
    · refine Finset.prod_congr rfl fun k _ => ?_
      rw [norm_pow]; congr 1; push_cast; ring_nf
    · congr 1; push_cast; ring_nf
  rw [hD1, hD2, mul_assoc]

lemma Kij0_log_norm (n j : ℕ) (y : ℝ) (hy_ne : y ≠ 0) :
    0 < ‖Kij n j 0 (lineA j + Complex.I * y)‖ ∧
    Real.log ‖Kij n j 0 (lineA j + Complex.I * y)‖ =
      (∑ k ∈ Finset.Ico n (3 * n), (1 / 2) * Real.log (((k : ℝ) + (5 / 4) - j) ^ 2 + |y| ^ 2)) -
      2 * (∑ k ∈ Finset.Ico j n, (1 / 2) * Real.log (((k : ℝ) + (1 / 4) - j) ^ 2 + |y| ^ 2)) -
      2 * (∑ k ∈ Finset.range j, (1 / 2) * Real.log (((k : ℝ) + (-(1 / 4)) - j) ^ 2 + |y| ^ 2)) -
      Real.log ((1 / 4 : ℝ) ^ 2 + |y| ^ 2) := by
  set z : ℂ := (lineA j : ℂ) + Complex.I * y
  have hz_sub_ne : ∀ r : ℝ, z - (r : ℂ) ≠ 0 := by
    intro r h0
    have him := congr_arg Complex.im h0
    simp [z] at him
    exact hy_ne him
  have hK0_norm := Kij0_norm_eq n j z
  have hp1_pos : 0 < ∏ k ∈ Finset.Ico n (3 * n), ‖z - (((k : ℝ) + 1 : ℝ) : ℂ)‖ :=
    Finset.prod_pos fun k _ => norm_pos_iff.mpr (hz_sub_ne _)
  have hp2_pos : 0 < ∏ k ∈ Finset.Ico j n, ‖z - (k : ℂ)‖ :=
    Finset.prod_pos fun k _ => norm_pos_iff.mpr (by simpa using hz_sub_ne (k : ℝ))
  have hp3_pos : 0 < ∏ k ∈ Finset.range j, ‖z - (((k : ℝ) - 1 / 2 : ℝ) : ℂ)‖ :=
    Finset.prod_pos fun k _ => norm_pos_iff.mpr (hz_sub_ne _)
  have hp4_pos : 0 < ‖z - (((j : ℝ) - 1 / 2 : ℝ) : ℂ)‖ := norm_pos_iff.mpr (hz_sub_ne _)
  refine ⟨by rw [hK0_norm]; positivity, ?_⟩
  rw [hK0_norm]
  rw [Real.log_div hp1_pos.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_prod (fun k _ => norm_ne_zero_iff.mpr (hz_sub_ne _)),
    Real.log_prod (fun k _ => norm_ne_zero_iff.mpr (by simpa using hz_sub_ne (k : ℝ))),
    Real.log_prod (fun k _ => norm_ne_zero_iff.mpr (hz_sub_ne _))]
  have h1 : ∀ k ∈ Finset.Ico n (3 * n),
      Real.log ‖z - (((k : ℝ) + 1 : ℝ) : ℂ)‖ =
        (1 / 2) * Real.log (((k : ℝ) + (5 / 4) - j) ^ 2 + |y| ^ 2) := by
    intro k _
    rw [log_norm_lineA_sub (lineA j) ((k : ℝ) + 1) y hy_ne]
    exact congrArg ((1 / 2 : ℝ) * Real.log ·) (by unfold lineA; ring)
  have h2 : ∀ k ∈ Finset.Ico j n,
      Real.log ‖z - (k : ℂ)‖ =
        (1 / 2) * Real.log (((k : ℝ) + (1 / 4) - j) ^ 2 + |y| ^ 2) := by
    intro k _
    have := log_norm_lineA_sub (lineA j) (k : ℝ) y hy_ne
    rw [show ((k : ℝ) : ℂ) = (k : ℂ) by push_cast; rfl] at this
    rw [this]
    exact congrArg ((1 / 2 : ℝ) * Real.log ·) (by unfold lineA; ring)
  have h3 : ∀ k ∈ Finset.range j,
      Real.log ‖z - (((k : ℝ) - 1 / 2 : ℝ) : ℂ)‖ =
        (1 / 2) * Real.log (((k : ℝ) + (-(1 / 4)) - j) ^ 2 + |y| ^ 2) := by
    intro k _
    rw [log_norm_lineA_sub (lineA j) ((k : ℝ) - 1 / 2) y hy_ne]
    exact congrArg ((1 / 2 : ℝ) * Real.log ·) (by unfold lineA; ring)
  have h4 : Real.log ‖z - (((j : ℝ) - 1 / 2 : ℝ) : ℂ)‖ =
      (1 / 2) * Real.log ((1 / 4 : ℝ) ^ 2 + |y| ^ 2) := by
    rw [log_norm_lineA_sub (lineA j) ((j : ℝ) - 1 / 2) y hy_ne]
    exact congrArg ((1 / 2 : ℝ) * Real.log ·) (by unfold lineA; ring)
  have hs1 := Finset.sum_congr rfl h1
  have hs2 := Finset.sum_congr rfl h2
  have hs3 := Finset.sum_congr rfl h3
  rw [hs1, hs2, hs3, h4]
  simp only [Nat.cast_ofNat]; ring

lemma Kij0_norm_bound (n j : ℕ) (y : ℝ) (hn : 1 ≤ n) (hj : j < n)
    (hy0 : 0 < |y|) (hy : |y| ≤ 10 * (n : ℝ)) :
    ‖Kij n j 0 (lineA j + Complex.I * y)‖ ≤
      ((20 * (n : ℝ)) ^ 15) ^ 20 * Real.exp ((n : ℝ) * f ((j : ℝ) / n)) := by
  set y' : ℝ := |y|
  have hy_ne : y ≠ 0 := abs_pos.mp hy0
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by positivity
  have hlog20_nn : 0 ≤ Real.log (20 * (n : ℝ)) := Real.log_nonneg (by linarith)
  set z : ℂ := (lineA j : ℂ) + Complex.I * y
  obtain ⟨hK0_pos, hlogK⟩ := Kij0_log_norm n j y hy_ne
  set Δphi : ℕ → ℝ := fun k => phiV y' ((k : ℝ) + 1 - j) - phiV y' ((k : ℝ) - j)
  have hGpot_tel : (n : ℝ) * Gpot ((j : ℝ) / n) (y' / n) =
      (∑ k ∈ Finset.Ico n (3 * n), Δphi k) -
      2 * (∑ k ∈ Finset.Ico j n, Δphi k) -
      2 * (∑ k ∈ Finset.range j, Δphi k) := by
    rw [n_mul_Gpot n j y' hn hy0]
    have t1 := phiV_telescope y' j n (3 * n) (by omega)
    have t2 := phiV_telescope y' j j n (by omega)
    have t3 := phiV_telescope y' j 0 j (by omega)
    have hrange : Finset.range j = Finset.Ico 0 j := by ext k; simp
    rw [hrange]
    have hphi0 : phiV y' 0 = 0 := by simp [phiV, if_neg hy0.ne']
    have hphi_neg : phiV y' (0 - (j : ℝ)) = -phiV y' (j : ℝ) := by
      rw [zero_sub, phiV_neg]
    rw [t1, t2, t3, Nat.cast_zero, sub_self, hphi0, hphi_neg]
    push_cast; ring
  have herr1 : |∑ k ∈ Finset.Ico n (3 * n),
      ((1 / 2) * Real.log (((k : ℝ) + (5 / 4) - j) ^ 2 + y' ^ 2) - Δphi k)| ≤
      34 * Real.log (20 * (n : ℝ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun k hk => ?_).trans (cell_err_sum_bound n j (Finset.Ico n (3 * n)) hn hj
      (fun k hk => Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2))
    rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
    have hnear : (1 / 4 : ℝ) ≤ |(k : ℝ) + (5 / 4) - j| := by
      have hjk : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ k)
      rw [abs_of_pos (by linarith)]; linarith
    exact cell_diff_bound n j k (5 / 4) y' hn hj hy0 hy (by omega) (by norm_num) (by norm_num) hnear
  have herr2 : |∑ k ∈ Finset.Ico j n,
      ((1 / 2) * Real.log (((k : ℝ) + (1 / 4) - j) ^ 2 + y' ^ 2) - Δphi k)| ≤
      34 * Real.log (20 * (n : ℝ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun k hk => ?_).trans (cell_err_sum_bound n j (Finset.Ico j n) hn hj
      (fun k hk => Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hk).2; omega)))
    rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
    have hnear : (1 / 4 : ℝ) ≤ |(k : ℝ) + (1 / 4) - j| := by
      have hjk : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      rw [abs_of_pos (by linarith)]; linarith
    exact cell_diff_bound n j k (1 / 4) y' hn hj hy0 hy (by omega) (by norm_num) (by norm_num) hnear
  have herr3 : |∑ k ∈ Finset.range j,
      ((1 / 2) * Real.log (((k : ℝ) + (-(1 / 4)) - j) ^ 2 + y' ^ 2) - Δphi k)| ≤
      34 * Real.log (20 * (n : ℝ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun k hk => ?_).trans (cell_err_sum_bound n j (Finset.range j) hn hj
      (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)))
    have hkj : k < j := Finset.mem_range.mp hk
    have hnear : (1 / 4 : ℝ) ≤ |(k : ℝ) + (-(1 / 4)) - j| := by
      have h1 : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ j)
      rw [abs_of_neg (by linarith)]; linarith
    exact cell_diff_bound n j k (-(1 / 4)) y' hn hj hy0 hy (by omega) (by norm_num) (by norm_num) hnear
  have hkj_term : -Real.log ((1 / 4 : ℝ) ^ 2 + y' ^ 2) ≤ Real.log (20 * (n : ℝ)) := by
    have h1 : (20 * (n : ℝ))⁻¹ ≤ (1 / 4 : ℝ) ^ 2 + y' ^ 2 := by
      have : (20 * (n : ℝ))⁻¹ ≤ 1 / 16 := (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by linarith)
      nlinarith [sq_nonneg y']
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_inv] at h2; linarith
  have hlog_bound : Real.log ‖Kij n j 0 z‖ ≤
      300 * Real.log (20 * (n : ℝ)) + (n : ℝ) * f ((j : ℝ) / n) := by
    have hG_le : (n : ℝ) * Gpot ((j : ℝ) / n) (y' / n) ≤ (n : ℝ) * f ((j : ℝ) / n) :=
      mul_le_mul_of_nonneg_left
        (Gpot_le_f ((j : ℝ) / n) (y' / n) (by positivity) (by rw [div_le_one hn0]; exact_mod_cast hj.le)
          (by positivity)) hn0.le
    have hdiff_eq : Real.log ‖Kij n j 0 z‖ - (n : ℝ) * Gpot ((j : ℝ) / n) (y' / n) =
        (∑ k ∈ Finset.Ico n (3 * n), ((1 / 2) * Real.log (((k : ℝ) + (5 / 4) - j) ^ 2 + y' ^ 2) - Δphi k)) -
        2 * (∑ k ∈ Finset.Ico j n, ((1 / 2) * Real.log (((k : ℝ) + (1 / 4) - j) ^ 2 + y' ^ 2) - Δphi k)) -
        2 * (∑ k ∈ Finset.range j, ((1 / 2) * Real.log (((k : ℝ) + (-(1 / 4)) - j) ^ 2 + y' ^ 2) - Δphi k)) -
        Real.log ((1 / 4 : ℝ) ^ 2 + y' ^ 2) := by
      have hs1 : ∑ k ∈ Finset.Ico n (3 * n), ((1 / 2) * Real.log (((k : ℝ) + (5 / 4) - j) ^ 2 + y' ^ 2) - Δphi k) =
          (∑ k ∈ Finset.Ico n (3 * n), (1 / 2) * Real.log (((k : ℝ) + (5 / 4) - j) ^ 2 + y' ^ 2)) -
            ∑ k ∈ Finset.Ico n (3 * n), Δphi k := Finset.sum_sub_distrib _ _
      have hs2 : ∑ k ∈ Finset.Ico j n, ((1 / 2) * Real.log (((k : ℝ) + (1 / 4) - j) ^ 2 + y' ^ 2) - Δphi k) =
          (∑ k ∈ Finset.Ico j n, (1 / 2) * Real.log (((k : ℝ) + (1 / 4) - j) ^ 2 + y' ^ 2)) -
            ∑ k ∈ Finset.Ico j n, Δphi k := Finset.sum_sub_distrib _ _
      have hs3 : ∑ k ∈ Finset.range j, ((1 / 2) * Real.log (((k : ℝ) + (-(1 / 4)) - j) ^ 2 + y' ^ 2) - Δphi k) =
          (∑ k ∈ Finset.range j, (1 / 2) * Real.log (((k : ℝ) + (-(1 / 4)) - j) ^ 2 + y' ^ 2)) -
            ∑ k ∈ Finset.range j, Δphi k := Finset.sum_sub_distrib _ _
      rw [hs1, hs2, hs3]
      dsimp only [z, y']
      rw [hlogK, hGpot_tel]
      ring
    have h1 := (abs_le.mp herr1).2
    have h2 := (abs_le.mp herr2).1
    have h3 := (abs_le.mp herr3).1
    linarith
  have h300_pos : (0 : ℝ) < ((20 * (n : ℝ)) ^ 15) ^ 20 := by positivity
  calc ‖Kij n j 0 z‖ = Real.exp (Real.log ‖Kij n j 0 z‖) := (Real.exp_log hK0_pos).symm
    _ ≤ Real.exp (300 * Real.log (20 * (n : ℝ)) + (n : ℝ) * f ((j : ℝ) / n)) :=
        Real.exp_le_exp.mpr hlog_bound
    _ = ((20 * (n : ℝ)) ^ 15) ^ 20 * Real.exp ((n : ℝ) * f ((j : ℝ) / n)) := by
        rw [Real.exp_add,
          show (300 : ℝ) * Real.log (20 * (n : ℝ)) = Real.log (((20 * (n : ℝ)) ^ 15) ^ 20) by
            rw [Real.log_pow, Real.log_pow]; push_cast; ring,
          Real.exp_log h300_pos]

lemma f_ge_two_log_two (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    2 * Real.log 2 ≤ f x := by
  have hf0 : 2 * Real.log 2 ≤ f 0 := by
    unfold f
    simp only [sub_zero, mul_one, zero_mul, Real.log_one, sub_self]
    have h1 : (2 : ℝ) ^ 2 ≤ (3 : ℝ) ^ 3 := by norm_num
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow, Real.log_pow] at h2; push_cast at h2; linarith
  have hf1 : f 1 = 2 * Real.log 2 := by
    unfold f
    simp only [sub_self, mul_zero, Real.log_zero, zero_mul, sub_zero, one_mul, Real.log_one, mul_one]
    norm_num
  rcases eq_or_lt_of_le hx0 with rfl | hx0'
  · exact hf0
  rcases eq_or_lt_of_le hx1 with rfl | hx1'
  · linarith
  by_contra hlt
  push Not at hlt
  set df : ℝ → ℝ := fun t => -Real.log (3 - t) + 3 * Real.log (1 - t) - 2 * Real.log t
  have hdf : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (df t) t := by
    intro t ht
    have h := hasDerivAt_f16 t ht.1 ht.2
    have hlin : HasDerivAt (fun u : ℝ => u * Real.log 16 + (bstar + u * Real.log (343 / 368)))
        (Real.log 16 + Real.log (343 / 368)) t := by
      have h1 : HasDerivAt (fun u : ℝ => u * Real.log 16) (1 * Real.log 16) t :=
        (hasDerivAt_id t).mul_const (Real.log 16)
      have h2 : HasDerivAt (fun u : ℝ => bstar + u * Real.log (343 / 368)) (1 * Real.log (343 / 368)) t :=
        ((hasDerivAt_id t).mul_const (Real.log (343 / 368))).const_add bstar
      convert h1.add h2 using 1
      ring
    have hsum := h.add hlin
    convert hsum using 1
    · ext u; simp only [Pi.add_apply]; ring
    · dsimp only [df]; ring
  have hdf_anti : AntitoneOn df (Set.Ioo (0 : ℝ) 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo 0 1)
      (f' := fun t => 1 / (3 - t) + (-3 / (1 - t)) - 2 / t) ?_ ?_ ?_
    · have hc1 : ContinuousOn (fun t : ℝ => -Real.log (3 - t)) (Set.Ioo 0 1) :=
        (ContinuousOn.log (f := fun t : ℝ => 3 - t) (continuous_const.sub continuous_id).continuousOn
          (fun t ht => by simp only [Set.mem_Ioo] at ht; linarith)).neg
      have hc2 : ContinuousOn (fun t : ℝ => 3 * Real.log (1 - t)) (Set.Ioo 0 1) :=
        (ContinuousOn.log (f := fun t : ℝ => 1 - t) (continuous_const.sub continuous_id).continuousOn
          (fun t ht => by simp only [Set.mem_Ioo] at ht; linarith)).const_mul 3
      have hc3 : ContinuousOn (fun t : ℝ => 2 * Real.log t) (Set.Ioo 0 1) :=
        (ContinuousOn.log (f := fun t : ℝ => t) continuousOn_id
          (fun t ht => by simp only [Set.mem_Ioo] at ht; linarith)).const_mul 2
      exact (hc1.add hc2).sub hc3
    · intro t ht
      rw [interior_Ioo] at ht
      have h3t : 3 - t ≠ 0 := by linarith [ht.2]
      have h1t : 1 - t ≠ 0 := by linarith [ht.2]
      have ht0 : t ≠ 0 := ht.1.ne'
      have d1 : HasDerivAt (fun u => -Real.log (3 - u)) (1 / (3 - t)) t := by
        have ha : HasDerivAt (fun u : ℝ => 3 - u) (-1) t := (hasDerivAt_id t).const_sub 3
        convert (ha.log h3t).neg using 1; ring
      have d2 : HasDerivAt (fun u => 3 * Real.log (1 - u)) (-3 / (1 - t)) t := by
        have ha : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := (hasDerivAt_id t).const_sub 1
        convert (ha.log h1t).const_mul 3 using 1; ring
      have d3 : HasDerivAt (fun u => 2 * Real.log u) (2 / t) t := by
        convert (Real.hasDerivAt_log ht0).const_mul 2 using 1; ring
      exact ((d1.add d2).sub d3).hasDerivWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      have hpos1 : 1 / (3 - t) ≤ 1 := by rw [div_le_one (by linarith [ht.2])]; linarith [ht.2]
      have hpos2 : (3 : ℝ) ≤ 3 / (1 - t) := by rw [le_div_iff₀ (by linarith [ht.2])]; linarith [ht.1]
      have hpos3 : (0 : ℝ) ≤ 2 / t := div_nonneg (by norm_num) ht.1.le
      have hneg : -3 / (1 - t) = -(3 / (1 - t)) := neg_div _ _
      linarith
  obtain ⟨c1, hc1, hslope1⟩ := exists_hasDerivAt_eq_slope f df hx0'
    (f_continuousOn.mono (Set.Icc_subset_Icc le_rfl hx1))
    (fun t ht => hdf t ⟨ht.1, lt_trans ht.2 hx1'⟩)
  obtain ⟨c2, hc2, hslope2⟩ := exists_hasDerivAt_eq_slope f df hx1'
    (f_continuousOn.mono (Set.Icc_subset_Icc hx0 le_rfl))
    (fun t ht => hdf t ⟨lt_trans hx0' ht.1, ht.2⟩)
  have hc1_neg : df c1 < 0 := by
    rw [hslope1, sub_zero]; exact div_neg_of_neg_of_pos (by linarith) hx0'
  have hc2_pos : 0 < df c2 := by
    rw [hslope2]; exact div_pos (by linarith) (by linarith)
  have hle : df c2 ≤ df c1 :=
    hdf_anti ⟨hc1.1, lt_trans hc1.2 hx1'⟩ ⟨lt_trans hx0' hc2.1, hc2.2⟩ (lt_trans hc1.2 hc2.1).le
  linarith

lemma partialBeta_bound (n j : ℕ) (i : Fin 2) (hn : 1 ≤ n) (hj : j ≤ n) :
    |(partialBeta n j i : ℝ)| ≤
      (20 * (n : ℝ)) ^ 4 * ((20 * (n : ℝ)) ^ 15) ^ 20 * Real.exp ((n : ℝ) * f ((j : ℝ) / n)) := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by positivity
  set M : ℝ := 20 * (n : ℝ)
  have hM20 : (20 : ℝ) ≤ M := by dsimp only [M]; linarith
  have hM1 : (1 : ℝ) ≤ M := by linarith
  have hM0 : 0 < M := by positivity
  have hfx_ge : 2 * Real.log 2 ≤ f ((j : ℝ) / n) :=
    f_ge_two_log_two ((j : ℝ) / n) (by positivity) (by rw [div_le_one hn0]; exact_mod_cast hj)
  set E : ℝ := Real.exp ((n : ℝ) * f ((j : ℝ) / n))
  have hE_ge1 : 1 ≤ E := by
    dsimp only [E]
    rw [Real.one_le_exp_iff]
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith
  have hE_pos : 0 < E := by linarith
  have h53_le_E : (53 / 36 : ℝ) ^ (2 * n) ≤ E := by
    have h1 : (53 / 36 : ℝ) ^ (2 * n) ≤ (2 : ℝ) ^ (2 * n) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) (2 * n)
    have h2 : (2 : ℝ) ^ (2 * n) = Real.exp ((n : ℝ) * (2 * Real.log 2)) := by
      rw [show (n : ℝ) * (2 * Real.log 2) = (2 * n : ℕ) * Real.log 2 by push_cast; ring,
        ← Real.log_pow, Real.exp_log (by positivity)]
    rw [h2] at h1
    exact h1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hfx_ge hn0.le))
  have hbdry : |vInf n j i - lineA j * uInf i| ≤ M ^ 2 := by
    dsimp only [M]
    fin_cases i
    · simp [vInf, uInf]; nlinarith
    · simp [vInf, uInf, lineA]
      rw [show -(3 * (n : ℝ) ^ 2) - 5 * n + j - 2 - ((j : ℝ) - 4⁻¹) =
          -(3 * (n : ℝ) ^ 2 + 5 * n + 7 / 4) by ring, abs_neg, abs_of_pos (by positivity)]
      nlinarith
  have hnum0_le : 2 * (10 / 9 : ℝ) ^ 2 ≤ M ^ 2 := by dsimp only [M]; nlinarith
  have hnum1_le : 20 * (n : ℝ) * (57 / 40 : ℝ) * (10 / 9 : ℝ) ^ 2 ≤ M ^ 2 := by dsimp only [M]; nlinarith
  have h10n_le_M2 : 10 * (n : ℝ) ≤ M ^ 2 := by dsimp only [M]; nlinarith
  have h150_le_M2 : 150 * (n : ℝ) ^ 2 + 1 ≤ M ^ 2 := by dsimp only [M]; nlinarith
  set P300 : ℝ := (M ^ 15) ^ 20
  set P302 : ℝ := M ^ 2 * P300
  set P303 : ℝ := M * P302
  set P304 : ℝ := M ^ 4 * P300
  have hP300_ge1 : 1 ≤ P300 := by dsimp only [P300]; exact one_le_pow₀ (one_le_pow₀ hM1)
  have hP300_pos : 0 < P300 := by dsimp only [P300]; positivity
  have hP302_eq : M ^ 2 * P300 = P302 := rfl
  have hP303_eq : M * P302 = P303 := rfl
  have hP304_eq : M * P303 = P304 := by dsimp only [P304, P303, P302]; ring
  have hP302_pos : 0 < P302 := by dsimp only [P302]; positivity
  have hP303_pos : 0 < P303 := by dsimp only [P303]; positivity
  have hP304_pos : 0 < P304 := by dsimp only [P304]; positivity
  have hM2_le_P303 : M ^ 2 ≤ P303 := by
    calc M ^ 2 = M ^ 2 * 1 := (mul_one _).symm
      _ ≤ M ^ 2 * (M * P300) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = P303 := by dsimp only [P303, P302]; ring
  have hM2_le_P304 : M ^ 2 ≤ P304 := by
    calc M ^ 2 ≤ P303 := hM2_le_P303
      _ ≤ M * P303 := le_mul_of_one_le_left hP303_pos.le hM1
      _ = P304 := hP304_eq
  rcases eq_or_lt_of_le hj with hjn | hj_lt
  · rw [hjn] at hbdry ⊢
    rw [partialBeta_at_n n i hn]
    calc |vInf n n i - lineA n * uInf i| ≤ M ^ 2 := hbdry
      _ ≤ P304 := hM2_le_P304
      _ ≤ P304 * E := le_mul_of_one_le_right hP304_pos.le hE_ge1
  · obtain ⟨hint, hform⟩ := partial_beta_real_integral n j i hn hj_lt
    rw [hform]
    set S_tail : Set ℝ := {y : ℝ | 10 * (n : ℝ) ≤ |y|}
    have hS_meas : MeasurableSet S_tail :=
      measurableSet_le measurable_const continuous_abs.measurable
    have hsplit_int : ∫ y : ℝ, |Jreal n j i y| =
        (∫ y in S_tail, |Jreal n j i y|) + (∫ y in S_tailᶜ, |Jreal n j i y|) :=
      (MeasureTheory.integral_add_compl hS_meas hint.abs).symm
    have htail_bound : ∫ y in S_tail, |Jreal n j i y| ≤ M ^ 2 * E := by
      have hrt := real_integral_tail n j i hn hj_lt
      fin_cases i
      · simp only [Fin.zero_eta, ↓reduceIte] at hrt
        have hc : 2 * ((10 / 9 : ℝ) ^ 2 * (53 / 36 : ℝ) ^ (2 * n)) ≤ M ^ 2 * E := by
          have hnn : 0 ≤ (53 / 36 : ℝ) ^ (2 * n) := by positivity
          calc 2 * ((10 / 9 : ℝ) ^ 2 * (53 / 36 : ℝ) ^ (2 * n))
              = (2 * (10 / 9 : ℝ) ^ 2) * (53 / 36 : ℝ) ^ (2 * n) := by ring
            _ ≤ M ^ 2 * E := mul_le_mul hnum0_le h53_le_E hnn (sq_nonneg M)
        exact hrt.trans hc
      · simp only [Fin.mk_one, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte] at hrt
        have hc : 20 * (n : ℝ) * (57 / 40 : ℝ) * ((10 / 9 : ℝ) ^ 2 * (53 / 36 : ℝ) ^ (2 * n)) ≤
            M ^ 2 * E := by
          have hnn : 0 ≤ (53 / 36 : ℝ) ^ (2 * n) := by positivity
          calc 20 * (n : ℝ) * (57 / 40 : ℝ) * ((10 / 9 : ℝ) ^ 2 * (53 / 36 : ℝ) ^ (2 * n))
              = (20 * (n : ℝ) * (57 / 40 : ℝ) * (10 / 9 : ℝ) ^ 2) * (53 / 36 : ℝ) ^ (2 * n) := by ring
            _ ≤ M ^ 2 * E := mul_le_mul hnum1_le h53_le_E hnn (sq_nonneg M)
        exact hrt.trans hc
    have hcentral_pt : ∀ y ∈ Set.Icc (-(10 * (n : ℝ))) (10 * (n : ℝ)),
        |Jreal n j i y| ≤ P302 * E := by
      intro y hy
      have hy_abs : |y| ≤ 10 * (n : ℝ) := abs_le.mpr hy
      by_cases hy0 : y = 0
      · subst hy0
        unfold Jreal
        simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, Complex.neg_re,
          Complex.ofReal_re, abs_neg]
        have hu : |uInf i| ≤ 1 := by fin_cases i <;> simp [uInf]
        exact hu.trans (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM1) hP300_ge1) hE_ge1)
      · have hy_pos : 0 < |y| := abs_pos.mpr hy0
        have hK0 : ‖Kij n j 0 (lineA j + Complex.I * y)‖ ≤ P300 * E :=
          Kij0_norm_bound n j y hn hj_lt hy_pos hy_abs
        fin_cases i
        · unfold Jreal uInf
          simp only [Fin.zero_eta, ↓reduceIte, Complex.ofReal_zero, sub_zero]
          calc |(Complex.I * (y : ℂ) * Kij n j 0 (lineA j + Complex.I * y)).re|
              ≤ ‖Complex.I * (y : ℂ) * Kij n j 0 (lineA j + Complex.I * y)‖ :=
                Complex.abs_re_le_norm _
            _ = |y| * ‖Kij n j 0 (lineA j + Complex.I * y)‖ := by
                rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
            _ ≤ (10 * (n : ℝ)) * (P300 * E) :=
                mul_le_mul hy_abs hK0 (norm_nonneg _) (by positivity)
            _ ≤ P302 * E := by
                calc (10 * (n : ℝ)) * (P300 * E) = (10 * (n : ℝ)) * P300 * E := by ring
                  _ ≤ (M ^ 2 * P300) * E :=
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h10n_le_M2 hP300_pos.le) hE_pos.le
                  _ = P302 * E := by rw [hP302_eq]
        · unfold Jreal uInf
          simp only [Fin.mk_one, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, Complex.ofReal_one]
          have hK1 : Kij n j 1 (lineA j + Complex.I * y) =
              ((lineA j : ℂ) + Complex.I * y - ((3 * (n : ℝ) + 1 : ℝ) : ℂ)) *
                Kij n j 0 (lineA j + Complex.I * y) := by
            unfold Kij N
            simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, Polynomial.eval₂_mul,
              Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, eq_ratCast]
            push_cast; rw [mul_div_assoc]
          have hfac_norm : ‖(lineA j : ℂ) + Complex.I * y - ((3 * (n : ℝ) + 1 : ℝ) : ℂ)‖ ≤
              15 * (n : ℝ) := by
            have h1 : (lineA j : ℂ) + Complex.I * y - ((3 * (n : ℝ) + 1 : ℝ) : ℂ) =
                ((lineA j - (3 * (n : ℝ) + 1) : ℝ) : ℂ) + Complex.I * y := by push_cast; ring
            rw [h1]
            calc ‖((lineA j - (3 * (n : ℝ) + 1) : ℝ) : ℂ) + Complex.I * y‖
                ≤ ‖((lineA j - (3 * (n : ℝ) + 1) : ℝ) : ℂ)‖ + ‖Complex.I * (y : ℂ)‖ :=
                  norm_add_le _ _
              _ = |lineA j - (3 * (n : ℝ) + 1)| + |y| := by
                  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
                    Complex.norm_real, Real.norm_eq_abs]
              _ ≤ 5 * (n : ℝ) + 10 * (n : ℝ) := by
                  have hjR : (j : ℝ) ≤ n := by exact_mod_cast hj_lt.le
                  have habs : |lineA j - (3 * (n : ℝ) + 1)| ≤ 5 * (n : ℝ) := by
                    unfold lineA; rw [abs_le]; constructor <;> linarith
                  linarith
              _ = 15 * (n : ℝ) := by ring
          calc |(Complex.I * (y : ℂ) * Kij n j 1 (lineA j + Complex.I * y) - 1).re|
              ≤ ‖Complex.I * (y : ℂ) * Kij n j 1 (lineA j + Complex.I * y) - 1‖ :=
                Complex.abs_re_le_norm _
            _ ≤ ‖Complex.I * (y : ℂ) * Kij n j 1 (lineA j + Complex.I * y)‖ + ‖(1 : ℂ)‖ :=
                norm_sub_le _ _
            _ = |y| * (‖(lineA j : ℂ) + Complex.I * y - ((3 * (n : ℝ) + 1 : ℝ) : ℂ)‖ *
                  ‖Kij n j 0 (lineA j + Complex.I * y)‖) + 1 := by
                rw [hK1, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
                  Complex.norm_real, Real.norm_eq_abs, norm_one]
            _ ≤ (10 * (n : ℝ)) * ((15 * (n : ℝ)) * (P300 * E)) + 1 := by
                have hm1 := mul_le_mul hfac_norm hK0 (norm_nonneg _) (by positivity)
                have hm2 := mul_le_mul hy_abs hm1 (by positivity) (by positivity)
                linarith
            _ ≤ P302 * E := by
                have h1le : 1 ≤ P300 * E := one_le_mul_of_one_le_of_one_le hP300_ge1 hE_ge1
                calc (10 * (n : ℝ)) * ((15 * (n : ℝ)) * (P300 * E)) + 1
                    ≤ 150 * (n : ℝ) ^ 2 * (P300 * E) + 1 * (P300 * E) := by linarith
                  _ = (150 * (n : ℝ) ^ 2 + 1) * (P300 * E) := by ring
                  _ ≤ M ^ 2 * (P300 * E) :=
                      mul_le_mul_of_nonneg_right h150_le_M2 (mul_nonneg hP300_pos.le hE_pos.le)
                  _ = (M ^ 2 * P300) * E := by ring
                  _ = P302 * E := by rw [hP302_eq]
    have hcentral_bound : ∫ y in S_tailᶜ, |Jreal n j i y| ≤ P303 * E := by
      have hsub : S_tailᶜ ⊆ Set.Icc (-(10 * (n : ℝ))) (10 * (n : ℝ)) := by
        intro y hy
        simp only [S_tail, Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hy
        exact abs_le.mp hy.le
      have hmono1 : ∫ y in S_tailᶜ, |Jreal n j i y| ≤
          ∫ y in Set.Icc (-(10 * (n : ℝ))) (10 * (n : ℝ)), |Jreal n j i y| :=
        MeasureTheory.setIntegral_mono_set hint.abs.integrableOn
          (ae_of_all _ fun y => abs_nonneg _) (Filter.Eventually.of_forall hsub)
      have hmono2 : ∫ y in Set.Icc (-(10 * (n : ℝ))) (10 * (n : ℝ)), |Jreal n j i y| ≤
          ∫ _ in Set.Icc (-(10 * (n : ℝ))) (10 * (n : ℝ)), (P302 * E) :=
        MeasureTheory.setIntegral_mono_on hint.abs.integrableOn
          continuousOn_const.integrableOn_Icc
          measurableSet_Icc hcentral_pt
      have hconst : ∫ _ in Set.Icc (-(10 * (n : ℝ))) (10 * (n : ℝ)), (P302 * E) = P303 * E := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith),
          show 10 * (n : ℝ) - -(10 * (n : ℝ)) = M by dsimp only [M]; ring,
          ← mul_assoc, hP303_eq]
      linarith
    have h2pi : (1 : ℝ) / (2 * Real.pi) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Real.two_le_pi]
    have habs_int : |∫ y : ℝ, Jreal n j i y| ≤ ∫ y : ℝ, |Jreal n j i y| := by
      simpa [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm (Jreal n j i)
    calc |(vInf n j i - lineA j * uInf i) / 2 + 1 / (2 * Real.pi) * ∫ y : ℝ, Jreal n j i y|
        ≤ |(vInf n j i - lineA j * uInf i) / 2| + |1 / (2 * Real.pi) * ∫ y : ℝ, Jreal n j i y| :=
          abs_add_le _ _
      _ = |vInf n j i - lineA j * uInf i| / 2 + (1 / (2 * Real.pi)) * |∫ y : ℝ, Jreal n j i y| := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul,
            abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
      _ ≤ M ^ 2 * E + 1 * (M ^ 2 * E + P303 * E) := by
          have h1 : |vInf n j i - lineA j * uInf i| / 2 ≤ M ^ 2 * E := by
            have hM2E : 0 ≤ M ^ 2 * E := by positivity
            have : |vInf n j i - lineA j * uInf i| ≤ M ^ 2 * E :=
              hbdry.trans (le_mul_of_one_le_right (by positivity) hE_ge1)
            linarith
          have h2 : (1 / (2 * Real.pi)) * |∫ y : ℝ, Jreal n j i y| ≤
              1 * (M ^ 2 * E + P303 * E) :=
            mul_le_mul h2pi (habs_int.trans (by rw [hsplit_int]; linarith)) (abs_nonneg _) (by norm_num)
          linarith
      _ ≤ P304 * E := by
          have h1 : M ^ 2 * E ≤ P303 * E := mul_le_mul_of_nonneg_right hM2_le_P303 hE_pos.le
          have h2 : 3 * (P303 * E) ≤ M * (P303 * E) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hP303_pos.le hE_pos.le)
          rw [← mul_assoc M P303 E, hP304_eq] at h2
          linarith

lemma abel_summation_beta (n : ℕ) (i : Fin 2) (z : ℝ) :
    evalReal (betaPoly n i) z =
      (1 - z) * (∑ j ∈ Finset.range n, (partialBeta n j i : ℝ) * z ^ j) +
        (partialBeta n n i : ℝ) * z ^ n := by
  have heval : evalReal (betaPoly n i) z =
      ∑ k ∈ Finset.range (n + 1), (((b n i k - 3 / 4 * c n i k : ℚ) : ℝ) * z ^ k) := by
    unfold evalReal betaPoly B Cpoly
    have hsum_eval : ∀ s : Finset ℕ, ∀ f : ℕ → Polynomial ℚ,
        (∑ k ∈ s, f k).eval₂ (Rat.castHom ℝ) z = ∑ k ∈ s, (f k).eval₂ (Rat.castHom ℝ) z := fun s f => by
      change (Polynomial.eval₂RingHom (Rat.castHom ℝ) z) (∑ k ∈ s, f k) = _
      rw [map_sum]; rfl
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      hsum_eval, hsum_eval, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, eq_ratCast]
    push_cast; ring
  rw [heval]
  set a : ℕ → ℝ := fun k => ((b n i k - 3 / 4 * c n i k : ℚ) : ℝ)
  have hpart : ∀ j : ℕ, (partialBeta n j i : ℝ) = ∑ k ∈ Finset.range (j + 1), a k := by
    intro j; unfold partialBeta; rw [Rat.cast_sum]
  simp_rw [hpart]
  have hgen : ∀ m : ℕ,
      ∑ k ∈ Finset.range (m + 1), a k * z ^ k =
        (1 - z) * (∑ j ∈ Finset.range m, (∑ k ∈ Finset.range (j + 1), a k) * z ^ j) +
          (∑ k ∈ Finset.range (m + 1), a k) * z ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ (fun k => a k * z ^ k) (m + 1), ih,
        Finset.sum_range_succ (fun j => (∑ k ∈ Finset.range (j + 1), a k) * z ^ j) m,
        Finset.sum_range_succ a (m + 1)]
      ring
  exact hgen n

theorem beta_height (n : ℕ) (hn : 1 ≤ n) (q : ℝ) (hq : 1 < q) :
    |evalReal (betaPoly n 0) (1/q)| + |evalReal (betaPoly n 1) (1/q)| ≤
      (20*(n : ℝ))^306 * Real.exp ((n : ℝ)*bq q) := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by positivity
  set M : ℝ := 20 * (n : ℝ)
  have hM1 : 1 ≤ M := by dsimp only [M]; linarith
  have hM0 : 0 < M := by dsimp only [M]; positivity
  have h2n : 2 * ((n : ℝ) + 1) ≤ M ^ 2 := by dsimp only [M]; nlinarith
  set P304 : ℝ := M ^ 4 * (M ^ 15) ^ 20
  set P306 : ℝ := M ^ 6 * (M ^ 15) ^ 20
  have hP304_pos : 0 < P304 := by dsimp only [P304]; positivity
  have hP306_eq : M ^ 2 * P304 = P306 := by dsimp only [P304, P306]; ring
  have hq_pos : 0 < q := by linarith
  have hz_pos : 0 < 1 / q := div_pos one_pos hq_pos
  have hz_lt1 : 1 / q < 1 := (div_lt_one hq_pos).mpr hq
  have hbdd : BddAbove ((fun x : ℝ => f x - x * Real.log q) '' Set.Icc 0 1) := by
    have hcont : ContinuousOn (fun x : ℝ => f x - x * Real.log q) (Set.Icc 0 1) :=
      f_continuousOn.sub (continuousOn_id.mul continuousOn_const)
    exact (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  have hterm : ∀ i : Fin 2, ∀ j : ℕ, j ≤ n →
      |(partialBeta n j i : ℝ) * (1 / q) ^ j| ≤ P304 * Real.exp ((n : ℝ) * bq q) := by
    intro i j hj
    rw [abs_mul, abs_of_pos (pow_pos hz_pos j)]
    have hpb : |(partialBeta n j i : ℝ)| ≤ P304 * Real.exp ((n : ℝ) * f ((j : ℝ) / n)) :=
      partialBeta_bound n j i hn hj
    have hqpow : (1 / q) ^ j = Real.exp (-((j : ℝ) * Real.log q)) := by
      rw [one_div, inv_pow, ← Real.exp_log (pow_pos hq_pos j), ← Real.exp_neg, Real.log_pow]
    have hxj : (j : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn0).mpr (by exact_mod_cast hj)⟩
    have hle_bq : f ((j : ℝ) / n) - ((j : ℝ) / n) * Real.log q ≤ bq q :=
      le_csSup hbdd ⟨(j : ℝ) / n, hxj, rfl⟩
    calc |(partialBeta n j i : ℝ)| * (1 / q) ^ j
        ≤ (P304 * Real.exp ((n : ℝ) * f ((j : ℝ) / n))) *
            Real.exp (-((j : ℝ) * Real.log q)) := by
          rw [← hqpow]; exact mul_le_mul_of_nonneg_right hpb (pow_pos hz_pos j).le
      _ = P304 * Real.exp ((n : ℝ) * (f ((j : ℝ) / n) - ((j : ℝ) / n) * Real.log q)) := by
          rw [mul_assoc, ← Real.exp_add]
          exact congrArg (P304 * ·) (congrArg Real.exp (by field_simp [hn0.ne']; ring))
      _ ≤ P304 * Real.exp ((n : ℝ) * bq q) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle_bq hn0.le)) hP304_pos.le
  have hsingle : ∀ i : Fin 2,
      |evalReal (betaPoly n i) (1 / q)| ≤
        ((n : ℝ) + 1) * P304 * Real.exp ((n : ℝ) * bq q) := by
    intro i
    rw [abel_summation_beta n i (1 / q)]
    have hsum_le : |∑ j ∈ Finset.range n, (partialBeta n j i : ℝ) * (1 / q) ^ j| ≤
        (n : ℝ) * (P304 * Real.exp ((n : ℝ) * bq q)) := by
      calc |∑ j ∈ Finset.range n, (partialBeta n j i : ℝ) * (1 / q) ^ j|
          ≤ ∑ j ∈ Finset.range n, |(partialBeta n j i : ℝ) * (1 / q) ^ j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.range n, (P304 * Real.exp ((n : ℝ) * bq q)) :=
            Finset.sum_le_sum fun j hj => hterm i j (Finset.mem_range.mp hj).le
        _ = (n : ℝ) * (P304 * Real.exp ((n : ℝ) * bq q)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc |(1 - 1 / q) * (∑ j ∈ Finset.range n, (partialBeta n j i : ℝ) * (1 / q) ^ j) +
            (partialBeta n n i : ℝ) * (1 / q) ^ n|
        ≤ |(1 - 1 / q) * (∑ j ∈ Finset.range n, (partialBeta n j i : ℝ) * (1 / q) ^ j)| +
            |(partialBeta n n i : ℝ) * (1 / q) ^ n| := abs_add_le _ _
      _ = (1 - 1 / q) * |∑ j ∈ Finset.range n, (partialBeta n j i : ℝ) * (1 / q) ^ j| +
            |(partialBeta n n i : ℝ) * (1 / q) ^ n| := by
          rw [abs_mul, abs_of_pos (by linarith)]
      _ ≤ 1 * ((n : ℝ) * (P304 * Real.exp ((n : ℝ) * bq q))) +
            P304 * Real.exp ((n : ℝ) * bq q) := by
          have h1 := mul_le_mul (by linarith : 1 - 1 / q ≤ 1) hsum_le (abs_nonneg _) (by norm_num)
          have h2 := hterm i n (le_refl n)
          linarith
      _ = ((n : ℝ) + 1) * P304 * Real.exp ((n : ℝ) * bq q) := by ring
  have h0 := hsingle 0
  have h1 := hsingle 1
  have hcoef : 2 * ((n : ℝ) + 1) * P304 ≤ P306 := by
    calc 2 * ((n : ℝ) + 1) * P304 ≤ M ^ 2 * P304 :=
          mul_le_mul_of_nonneg_right h2n hP304_pos.le
      _ = P306 := hP306_eq
  have hP306_pow : P306 = M ^ 306 := by dsimp only [P306]; rw [← pow_mul, ← pow_add]
  calc |evalReal (betaPoly n 0) (1 / q)| + |evalReal (betaPoly n 1) (1 / q)|
      ≤ (2 * ((n : ℝ) + 1) * P304) * Real.exp ((n : ℝ) * bq q) := by linarith
    _ ≤ P306 * Real.exp ((n : ℝ) * bq q) :=
        mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
    _ = (20 * (n : ℝ)) ^ 306 * Real.exp ((n : ℝ) * bq q) := by rw [hP306_pow]

end CentralBinomial

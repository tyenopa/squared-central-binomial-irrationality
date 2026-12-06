import CentralBinomialLean.Chebyshev
import CentralBinomialLean.Height
import CentralBinomialLean.Nonzero
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
open scoped BigOperators
open Polynomial Filter MeasureTheory
namespace CentralBinomial

/-! ### 1. Pointwise remainder bound without Stirling (§8) -/

def entF (u : ℝ) : ℝ := u * Real.log u - u

lemma log_le_entF_sub (u : ℝ) (hu : 1 ≤ u) :
    Real.log u ≤ entF (u + 1) - entF u := by
  have hu0 : 0 < u := by linarith
  have hu1 : 0 < u + 1 := by linarith
  have h1 : Real.log ((u + 1) / u) ≤ (u + 1) / u - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hu1 hu0)
  have h2 : u * Real.log ((u + 1) / u) ≤ 1 := by
    calc u * Real.log ((u + 1) / u)
        ≤ u * ((u + 1) / u - 1) := mul_le_mul_of_nonneg_left h1 hu0.le
      _ = 1 := by field_simp; ring
  have h3 : Real.log (u + 1) - Real.log u = Real.log ((u + 1) / u) :=
    (Real.log_div hu1.ne' hu0.ne').symm
  unfold entF
  have hlow : 1 / (u + 1) ≤ Real.log ((u + 1) / u) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hu0 hu1)
    have hinv : Real.log (u / (u + 1)) = -Real.log ((u + 1) / u) := by
      rw [Real.log_div hu0.ne' hu1.ne', Real.log_div hu1.ne' hu0.ne']; ring
    have heq : u / (u + 1) - 1 = -(1 / (u + 1)) := by field_simp; ring
    linarith
  have h4 : 1 ≤ (u + 1) * Real.log ((u + 1) / u) := by
    calc (1 : ℝ) = (u + 1) * (1 / (u + 1)) := by field_simp
      _ ≤ (u + 1) * Real.log ((u + 1) / u) := mul_le_mul_of_nonneg_left hlow hu1.le
  nlinarith

lemma entF_sub_le_log (u : ℝ) (hu : 1 < u) :
    entF u - entF (u - 1) ≤ Real.log u := by
  have hu0 : 0 < u := by linarith
  have hu1 : 0 < u - 1 := by linarith
  have h1 : Real.log (u / (u - 1)) ≤ u / (u - 1) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hu0 hu1)
  have h2 : (u - 1) * Real.log (u / (u - 1)) ≤ 1 := by
    calc (u - 1) * Real.log (u / (u - 1))
        ≤ (u - 1) * (u / (u - 1) - 1) := mul_le_mul_of_nonneg_left h1 hu1.le
      _ = 1 := by field_simp; ring
  have h3 : Real.log u - Real.log (u - 1) = Real.log (u / (u - 1)) :=
    (Real.log_div hu0.ne' hu1.ne').symm
  unfold entF
  nlinarith

lemma sum_Icc_log_le_entF (m a b : ℕ) (hab : a ≤ b) (hbm : b + 1 ≤ m) :
    ∑ k ∈ Finset.Icc (a + 1) b, Real.log ((m : ℝ) - k) ≤
      entF ((m : ℝ) - a) - entF ((m : ℝ) - b) := by
  induction b, hab using Nat.le_induction with
  | base =>
    have : Finset.Icc (a + 1) a = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, Finset.sum_empty, sub_self]
  | succ k hak ih =>
    have hkm : k + 1 ≤ m := by omega
    have hstep := log_le_entF_sub ((m : ℝ) - (k + 1 : ℕ)) (by
      have : ((k + 1 : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hbm
      linarith)
    have hsplit : Finset.Icc (a + 1) (k + 1) = insert (k + 1) (Finset.Icc (a + 1) k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : k + 1 ∉ Finset.Icc (a + 1) k := by simp
    rw [hsplit, Finset.sum_insert hnotmem]
    have heq : (m : ℝ) - ((k + 1 : ℕ) : ℝ) + 1 = (m : ℝ) - (k : ℝ) := by push_cast; ring
    rw [heq] at hstep
    linarith [ih hkm]

lemma entF_le_sum_range_log (m n : ℕ) (hnm : n + 1 ≤ m) :
    entF (m : ℝ) - entF ((m : ℝ) - n) ≤
      ∑ k ∈ Finset.range n, Real.log ((m : ℝ) - k) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hstep := entF_sub_le_log ((m : ℝ) - (k : ℝ)) (by
      have : ((k + 1 : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hnm
      push_cast at this; linarith)
    have heq : (m : ℝ) - (k : ℝ) - 1 = (m : ℝ) - ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [heq] at hstep
    linarith [ih (by omega)]

/-- §8, integral comparison without Stirling. -/
theorem pointwise_remainder (n m : ℕ) (hn : 1 ≤ n) (hm : 3*n+1 ≤ m)
    (q : ℝ) (hq : 1 < q) :
    (((P n).eval (m : ℚ) / (D n).eval (m : ℚ) : ℚ) : ℝ) * q^(-(m : ℤ)) ≤
      Real.exp ((n : ℝ) * Phi q ((m : ℝ)/n)) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hq0 : 0 < q := by linarith
  have hP_eval : (((P n).eval (m : ℚ) : ℚ) : ℝ) =
      ∏ k ∈ Finset.Icc (n + 1) (3 * n), ((m : ℝ) - k) := by
    unfold P
    rw [Polynomial.eval_prod]
    push_cast
    refine Finset.prod_congr rfl fun k _ => ?_
    simp
  have hD_eval : (((D n).eval (m : ℚ) : ℚ) : ℝ) =
      ∏ k ∈ Finset.range n, ((m : ℝ) - k) ^ 2 := by
    unfold D
    rw [Polynomial.eval_prod]
    push_cast
    refine Finset.prod_congr rfl fun k _ => ?_
    simp
  have hP_pos : 0 < (((P n).eval (m : ℚ) : ℚ) : ℝ) := by
    rw [hP_eval]
    refine Finset.prod_pos fun k hk => ?_
    have hk' : k ≤ 3 * n := (Finset.mem_Icc.mp hk).2
    have : (k : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : k < m)
    linarith
  have hD_pos : 0 < (((D n).eval (m : ℚ) : ℚ) : ℝ) := by
    rw [hD_eval]
    refine Finset.prod_pos fun k hk => ?_
    have hk' : k < n := Finset.mem_range.mp hk
    have : (k : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : k < m)
    positivity
  have hlhs_pos : 0 < (((P n).eval (m : ℚ) / (D n).eval (m : ℚ) : ℚ) : ℝ) * q ^ (-(m : ℤ)) := by
    rw [Rat.cast_div]
    exact mul_pos (div_pos hP_pos hD_pos) (zpow_pos hq0 _)
  rw [← Real.log_le_iff_le_exp hlhs_pos]
  rw [Rat.cast_div, Real.log_mul (div_pos hP_pos hD_pos).ne' (zpow_pos hq0 _).ne',
    Real.log_div hP_pos.ne' hD_pos.ne', Real.log_zpow, hP_eval, hD_eval,
    Real.log_prod (fun k hk => by
      have hk' : k ≤ 3 * n := (Finset.mem_Icc.mp hk).2
      have : (k : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : k < m)
      linarith),
    Real.log_prod (fun k hk => by
      have hk' : k < n := Finset.mem_range.mp hk
      have : (k : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : k < m)
      positivity)]
  have hD_log : ∑ k ∈ Finset.range n, Real.log (((m : ℝ) - k) ^ 2) =
      2 * ∑ k ∈ Finset.range n, Real.log ((m : ℝ) - k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.log_pow]; push_cast; ring
  rw [hD_log]
  have hsumP := sum_Icc_log_le_entF m n (3 * n) (by omega) (by omega)
  have hsumD := entF_le_sum_range_log m n (by omega)
  have h3n_cast : ((3 * n : ℕ) : ℝ) = 3 * (n : ℝ) := by push_cast; ring
  rw [h3n_cast] at hsumP
  have hmn_pos : 0 < (m : ℝ) - n := by
    have : (n : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : n < m)
    linarith
  have hm3n_pos : 0 < (m : ℝ) - 3 * n := by
    have : (3 * n : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 3 * n < m)
    linarith
  have hm_pos : 0 < (m : ℝ) := by
    exact_mod_cast (by omega : 0 < m)
  have hPhi_eq : 3 * entF ((m : ℝ) - n) - entF ((m : ℝ) - 3 * n) - 2 * entF (m : ℝ) +
      (-(m : ℤ) : ℝ) * Real.log q = (n : ℝ) * Phi q ((m : ℝ) / n) := by
    unfold entF Phi
    have h1 : (m : ℝ) / n - 1 = ((m : ℝ) - n) / n := by field_simp
    have h2 : (m : ℝ) / n - 3 = ((m : ℝ) - 3 * n) / n := by field_simp
    rw [h1, h2, Real.log_div hmn_pos.ne' hnR.ne', Real.log_div hm3n_pos.ne' hnR.ne',
      Real.log_div hm_pos.ne' hnR.ne']
    push_cast
    field_simp
    ring
  push_cast at hPhi_eq ⊢
  linarith

/-! ### 2. Concavity and tangent bound for Φ₁₆ -/

lemma hasDerivAt_Phi16 (x : ℝ) (hx : 3 < x) :
    HasDerivAt (fun t => Phi 16 t - (phistar + (t - 3) * Real.log rho))
      (3 * Real.log (x - 1) - Real.log (x - 3) - 2 * Real.log x -
        Real.log 16 - Real.log rho) x := by
  have hx1 : x - 1 ≠ 0 := by linarith
  have hx3 : x - 3 ≠ 0 := by linarith
  have hx0 : x ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t => 3 * (t - 1) * Real.log (t - 1))
      (3 * Real.log (x - 1) + 3) x := by
    have ha : HasDerivAt (fun t => t - 1) 1 x := (hasDerivAt_id x).sub_const 1
    have hb : HasDerivAt (fun t => Real.log (t - 1)) (1 / (x - 1)) x := by
      simpa using ha.log hx1
    have hc : HasDerivAt (fun t => (t - 1) * Real.log (t - 1))
        (1 * Real.log (x - 1) + (x - 1) * (1 / (x - 1))) x := ha.mul hb
    have hd := hc.const_mul 3
    convert hd using 1
    · ext t; ring
    · field_simp
  have h2 : HasDerivAt (fun t => (t - 3) * Real.log (t - 3))
      (Real.log (x - 3) + 1) x := by
    have ha : HasDerivAt (fun t => t - 3) 1 x := (hasDerivAt_id x).sub_const 3
    have hb : HasDerivAt (fun t => Real.log (t - 3)) (1 / (x - 3)) x := by
      simpa using ha.log hx3
    have hc := ha.mul hb
    convert hc using 1
    field_simp
  have h3 : HasDerivAt (fun t => 2 * t * Real.log t) (2 * Real.log x + 2) x := by
    have ha : HasDerivAt (fun t => t) 1 x := hasDerivAt_id x
    have hb : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
    have hc := (ha.mul hb).const_mul 2
    convert hc using 1
    · ext t; simp only [Pi.mul_apply]; ring
    · field_simp
  have h4 : HasDerivAt (fun t => t * Real.log 16) (Real.log 16) x := by
    simpa using (hasDerivAt_id x).mul_const (Real.log 16)
  have h5 : HasDerivAt (fun t => phistar + (t - 3) * Real.log rho) (Real.log rho) x := by
    simpa using (((hasDerivAt_id x).sub_const 3).mul_const (Real.log rho)).const_add phistar
  have hcomb := (((h1.sub h2).sub h3).sub h4).sub h5
  convert hcomb using 1
  · ext t; simp only [Pi.sub_apply]; unfold Phi; ring
  · ring

lemma deriv_Phi16_antitone :
    AntitoneOn (fun x => 3 * Real.log (x - 1) - Real.log (x - 3) - 2 * Real.log x -
      Real.log 16 - Real.log rho) (Set.Ioi 3) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 3)
  · have hc1 : ContinuousOn (fun x : ℝ => 3 * Real.log (x - 1)) (Set.Ioi 3) :=
      (ContinuousOn.log (f := fun x : ℝ => x - 1) (continuous_id.sub continuous_const).continuousOn
        (fun x hx => by simp only [Set.mem_Ioi] at hx; linarith)).const_mul 3
    have hc2 : ContinuousOn (fun x : ℝ => Real.log (x - 3)) (Set.Ioi 3) :=
      ContinuousOn.log (f := fun x : ℝ => x - 3) (continuous_id.sub continuous_const).continuousOn
        (fun x hx => by simp only [Set.mem_Ioi] at hx; linarith)
    have hc3 : ContinuousOn (fun x : ℝ => 2 * Real.log x) (Set.Ioi 3) :=
      (ContinuousOn.log (f := fun x : ℝ => x) continuousOn_id
        (fun x hx => by simp only [Set.mem_Ioi] at hx; linarith)).const_mul 2
    exact (((hc1.sub hc2).sub hc3).sub continuousOn_const).sub continuousOn_const
  · intro x hx
    simp only [interior_Ioi, Set.mem_Ioi] at hx
    have h1 : HasDerivAt (fun t => 3 * Real.log (t - 1)) (3 / (x - 1)) x := by
      have ha : HasDerivAt (fun t => t - 1) 1 x := (hasDerivAt_id x).sub_const 1
      convert (ha.log (by linarith)).const_mul 3 using 1; ring
    have h2 : HasDerivAt (fun t => Real.log (t - 3)) (1 / (x - 3)) x := by
      have ha : HasDerivAt (fun t => t - 3) 1 x := (hasDerivAt_id x).sub_const 3
      simpa using ha.log (by linarith)
    have h3 : HasDerivAt (fun t => 2 * Real.log t) (2 / x) x := by
      convert (Real.hasDerivAt_log (by linarith : x ≠ 0)).const_mul 2 using 1; ring
    exact ((((h1.sub h2).sub h3).sub_const _).sub_const _).differentiableAt.differentiableWithinAt
  · intro x hx
    simp only [interior_Ioi, Set.mem_Ioi] at hx
    have h1 : HasDerivAt (fun t => 3 * Real.log (t - 1)) (3 / (x - 1)) x := by
      have ha : HasDerivAt (fun t => t - 1) 1 x := (hasDerivAt_id x).sub_const 1
      convert (ha.log (by linarith)).const_mul 3 using 1; ring
    have h2 : HasDerivAt (fun t => Real.log (t - 3)) (1 / (x - 3)) x := by
      have ha : HasDerivAt (fun t => t - 3) 1 x := (hasDerivAt_id x).sub_const 3
      simpa using ha.log (by linarith)
    have h3 : HasDerivAt (fun t => 2 * Real.log t) (2 / x) x := by
      convert (Real.hasDerivAt_log (by linarith : x ≠ 0)).const_mul 2 using 1; ring
    have hcomb : HasDerivAt (fun t => 3 * Real.log (t - 1) - Real.log (t - 3) - 2 * Real.log t -
        Real.log 16 - Real.log rho) (3 / (x - 1) - 1 / (x - 3) - 2 / x) x :=
      (((h1.sub h2).sub h3).sub_const (Real.log 16)).sub_const (Real.log rho)
    rw [hcomb.deriv]
    have hval : 3 / (x - 1) - 1 / (x - 3) - 2 / x = -6 / (x * (x - 1) * (x - 3)) := by
      have hx0 : x ≠ 0 := by linarith
      have hx1 : x - 1 ≠ 0 := by linarith
      have hx3 : x - 3 ≠ 0 := by linarith
      field_simp
      ring
    rw [hval]
    have hden : 0 < x * (x - 1) * (x - 3) := by
      have : 0 < x := by linarith
      have : 0 < x - 1 := by linarith
      have : 0 < x - 3 := by linarith
      positivity
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hden.le

theorem phi_tangent (x : ℝ) (hx : 3 ≤ x) :
    Phi 16 x ≤ phistar + (x-3)*Real.log rho := by
  set g : ℝ → ℝ := fun t => Phi 16 t - (phistar + (t - 3) * Real.log rho)
  set g' : ℝ → ℝ := fun t => 3 * Real.log (t - 1) - Real.log (t - 3) - 2 * Real.log t -
    Real.log 16 - Real.log rho
  have hlog_rho : Real.log rho = 3 * Real.log 33 - 2 * Real.log 49 - Real.log 16 := by
    unfold rho
    rw [Real.log_div (by norm_num) (by norm_num),
      show (35937 : ℝ) = 33 ^ 3 by norm_num,
      show (38416 : ℝ) = 49 ^ 2 * 16 by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    push_cast; ring
  have hg'_zero : g' (49 / 16) = 0 := by
    unfold g'
    rw [show (49 / 16 : ℝ) - 1 = 33 / 16 by norm_num,
      show (49 / 16 : ℝ) - 3 = 1 / 16 by norm_num,
      Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num),
      Real.log_one, hlog_rho]
    ring
  have hg_zero : g (49 / 16) = 0 := by
    unfold g Phi phistar
    rw [show (49 / 16 : ℝ) - 1 = 33 / 16 by norm_num,
      show (49 / 16 : ℝ) - 3 = 1 / 16 by norm_num,
      Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num),
      Real.log_one, hlog_rho]
    ring
  have hg_cont : ContinuousOn g (Set.Ici 3) := by
    have h1 : ContinuousOn (fun t : ℝ => 3 * (t - 1) * Real.log (t - 1)) (Set.Ici 3) :=
      ((continuous_id.sub continuous_const).continuousOn.const_mul 3).mul
        (ContinuousOn.log (f := fun t : ℝ => t - 1) (continuous_id.sub continuous_const).continuousOn
          (fun t ht => by simp only [Set.mem_Ici] at ht; linarith))
    have h2 : ContinuousOn (fun t : ℝ => (t - 3) * Real.log (t - 3)) (Set.Ici 3) :=
      (Real.continuous_mul_log.comp (continuous_id.sub continuous_const)).continuousOn
    have h3 : ContinuousOn (fun t : ℝ => 2 * t * Real.log t) (Set.Ici 3) :=
      (continuousOn_id.const_mul 2).mul
        (ContinuousOn.log (f := fun t : ℝ => t) continuousOn_id
          (fun t ht => by simp only [Set.mem_Ici] at ht; linarith))
    have h4 : ContinuousOn (fun t : ℝ => t * Real.log 16) (Set.Ici 3) :=
      continuousOn_id.mul continuousOn_const
    have h5 : ContinuousOn (fun t : ℝ => phistar + (t - 3) * Real.log rho) (Set.Ici 3) :=
      continuousOn_const.add ((continuousOn_id.sub continuousOn_const).mul continuousOn_const)
    exact (((h1.sub h2).sub h3).sub h4).sub h5
  have hle : g x ≤ 0 := by
    by_cases hxc : x ≤ 49 / 16
    · have hmono : MonotoneOn g (Set.Icc 3 (49 / 16)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 3 (49 / 16))
        · exact hg_cont.mono (fun t ht => ht.1)
        · intro t ht
          rw [interior_Icc] at ht
          exact (hasDerivAt_Phi16 t ht.1).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          rw [(hasDerivAt_Phi16 t ht.1).deriv]
          have hanti := deriv_Phi16_antitone (by exact ht.1) (by norm_num : (3 : ℝ) < 49 / 16) ht.2.le
          dsimp only [g'] at hg'_zero
          linarith
      have := hmono ⟨hx, hxc⟩ ⟨by norm_num, le_refl _⟩ hxc
      linarith [hg_zero]
    · push Not at hxc
      have hanti_g : AntitoneOn g (Set.Ici (49 / 16)) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ici (49 / 16))
        · exact hg_cont.mono (fun t ht => by simp only [Set.mem_Ici] at ht ⊢; linarith)
        · intro t ht
          simp only [interior_Ici, Set.mem_Ioi] at ht
          exact (hasDerivAt_Phi16 t (by linarith)).differentiableAt.differentiableWithinAt
        · intro t ht
          simp only [interior_Ici, Set.mem_Ioi] at ht
          rw [(hasDerivAt_Phi16 t (by linarith)).deriv]
          have hanti := deriv_Phi16_antitone (Set.mem_Ioi.mpr (by norm_num : (3 : ℝ) < 49 / 16))
            (Set.mem_Ioi.mpr (by linarith : (3 : ℝ) < t)) ht.le
          dsimp only [g'] at hg'_zero
          linarith
      have := hanti_g (Set.mem_Ici.mpr (le_refl _)) (Set.mem_Ici.mpr hxc.le) hxc.le
      linarith [hg_zero]
  unfold g at hle
  linarith

/-! ### 3. Explicit remainder bound -/

lemma a_pos_and_le_one (m : ℕ) : 0 < (a m : ℝ) ∧ (a m : ℝ) ≤ 1 := by
  induction m with
  | zero =>
    unfold a risingQ
    norm_num
  | succ k ih =>
    have hratio : a (k + 1) = a k * ((k + 1 : ℚ) / (k + 3 / 2 : ℚ)) ^ 2 := by
      unfold a risingQ
      rw [Nat.factorial_succ, Finset.prod_range_succ]
      push_cast
      have hne : (3 / 2 : ℚ) + k ≠ 0 := by positivity
      have hprod_ne : (∏ x ∈ Finset.range k, ((3 / 2 : ℚ) + x)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ => by positivity
      field_simp
      ring
    have hratioR : (a (k + 1) : ℝ) = (a k : ℝ) * (((k : ℝ) + 1) / ((k : ℝ) + 3 / 2)) ^ 2 := by
      rw [hratio]; push_cast; rfl
    rw [hratioR]
    have hfrac_pos : 0 < ((k : ℝ) + 1) / ((k : ℝ) + 3 / 2) := by positivity
    have hfrac_le : ((k : ℝ) + 1) / ((k : ℝ) + 3 / 2) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    constructor
    · exact mul_pos ih.1 (sq_pos_of_pos hfrac_pos)
    · have hsq : (((k : ℝ) + 1) / ((k : ℝ) + 3 / 2)) ^ 2 ≤ 1 := by nlinarith
      nlinarith [ih.1, ih.2]

lemma hasSum_rho_shifted :
    HasSum (fun r : ℕ => rho ^ (r + 1)) (rho / (1 - rho)) := by
  have hrho0 : 0 ≤ rho := by unfold rho; norm_num
  have hrho1 : rho < 1 := by unfold rho; norm_num
  have h := (hasSum_geometric_of_lt_one hrho0 hrho1).mul_left rho
  convert h using 1
  · ext r; rw [pow_succ']
  · ring

lemma sum_range_arith_geom (r : ℝ) (hr : r ≠ 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * r ^ (k + 1) =
      (r - ((N : ℝ) + 1) * r ^ (N + 1) + (N : ℝ) * r ^ (N + 2)) / (1 - r) ^ 2 := by
  have hne : (1 - r) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hr.symm)
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    field_simp
    push_cast
    ring

lemma hasSum_arith_geom_rho :
    HasSum (fun r : ℕ => ((r : ℝ) + 1) * rho ^ (r + 1)) (rho / (1 - rho) ^ 2) := by
  have hrho0 : 0 < rho := by unfold rho; norm_num
  have hrho1 : rho < 1 := by unfold rho; norm_num
  have hne : rho ≠ 1 := hrho1.ne
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun r => by positivity)]
  have heq : (fun N : ℕ => ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * rho ^ (k + 1)) =
      (fun N : ℕ => (rho - ((N : ℝ) + 1) * rho ^ (N + 1) + (N : ℝ) * rho ^ (N + 2)) /
        (1 - rho) ^ 2) := by
    ext N; exact sum_range_arith_geom rho hne N
  rw [heq]
  have h1 : Tendsto (fun N : ℕ => (N : ℝ) * rho ^ N) atTop (nhds 0) := by
    simpa [pow_one] using tendsto_self_mul_const_pow_of_lt_one hrho0.le hrho1
  have h2 : Tendsto (fun N : ℕ => rho ^ N) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hrho0.le hrho1
  have hN1 : Tendsto (fun N : ℕ => ((N : ℝ) + 1) * rho ^ (N + 1)) atTop (nhds 0) := by
    have h := ((h1.mul_const rho).add (h2.mul_const rho))
    simp only [zero_mul, add_zero] at h
    convert h using 1
    ext N; rw [pow_succ]; ring
  have hN2 : Tendsto (fun N : ℕ => (N : ℝ) * rho ^ (N + 2)) atTop (nhds 0) := by
    have h := h1.mul_const (rho ^ 2)
    simp only [zero_mul] at h
    convert h using 1
    ext N; rw [pow_add]; ring
  have hnum : Tendsto (fun N : ℕ => rho - ((N : ℝ) + 1) * rho ^ (N + 1) +
      (N : ℝ) * rho ^ (N + 2)) atTop (nhds rho) := by
    have h0 : Tendsto (fun _ : ℕ => rho) atTop (nhds rho) := tendsto_const_nhds
    have := (h0.sub hN1).add hN2
    simpa using this
  exact hnum.div_const ((1 - rho) ^ 2)

theorem explicit_remainder (n : ℕ) (i : Fin 2) (hn : 1 ≤ n) :
    0 < R n i t ∧ R n i t ≤ Real.exp ((n : ℝ)*phistar) *
      (3*n*rho/(1-rho) + rho/(1-rho)^2) := by
  have ht_abs : |(t : ℝ)| < 1 := by unfold t; norm_num
  have hR := remainder_series n i hn (t : ℝ) ht_abs
  set u : ℕ → ℝ := fun k =>
    let m := n + 1 + k
    (a m : ℝ) * ((N n i).eval (m : ℚ) / (D n).eval (m : ℚ) : ℚ) * (t : ℝ) ^ m
  have hu_nonneg : ∀ k : ℕ, 0 ≤ u k := by
    intro k
    dsimp only [u]
    set m := n + 1 + k
    have ha_pos : 0 < (a m : ℝ) := (a_pos_and_le_one m).1
    have ht_pos : 0 < (t : ℝ) ^ m := by unfold t; positivity
    have hD_pos : 0 < (((D n).eval (m : ℚ) : ℚ) : ℝ) := by
      unfold D; rw [Polynomial.eval_prod]; push_cast
      refine Finset.prod_pos fun j hj => ?_
      have hj' : j < n := Finset.mem_range.mp hj
      have : (j : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : j < m)
      simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      push_cast; positivity
    have hN_nonneg : 0 ≤ (((N n i).eval (m : ℚ) : ℚ) : ℝ) := by
      by_cases hm3 : m ≤ 3 * n
      · have hP0 : (P n).eval (m : ℚ) = 0 := by
          unfold P; rw [Polynomial.eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨by omega, hm3⟩) (by simp)
        unfold N
        split_ifs <;> simp [hP0]
      · push Not at hm3
        have hP_pos : 0 < (((P n).eval (m : ℚ) : ℚ) : ℝ) := by
          unfold P; rw [Polynomial.eval_prod]; push_cast
          refine Finset.prod_pos fun j hj => ?_
          have hj' : j ≤ 3 * n := (Finset.mem_Icc.mp hj).2
          have : (j : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : j < m)
          simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          push_cast; linarith
        unfold N
        split_ifs
        · exact hP_pos.le
        · rw [Polynomial.eval_mul, Rat.cast_mul]
          have hfac : 0 ≤ (((X - C (3 * n + 1 : ℚ)).eval (m : ℚ) : ℚ) : ℝ) := by
            simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
            push_cast
            have : (3 * n + 1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 3 * n + 1 ≤ m)
            linarith
          exact mul_nonneg hfac hP_pos.le
    rw [Rat.cast_div]
    exact mul_nonneg (mul_nonneg ha_pos.le (div_nonneg hN_nonneg hD_pos.le)) ht_pos.le
  have hu_pos_idx : 0 < u (2 * n + 1) := by
    dsimp only [u]
    set m := n + 1 + (2 * n + 1)
    have ha_pos : 0 < (a m : ℝ) := (a_pos_and_le_one m).1
    have ht_pos : 0 < (t : ℝ) ^ m := by unfold t; positivity
    have hD_pos : 0 < (((D n).eval (m : ℚ) : ℚ) : ℝ) := by
      unfold D; rw [Polynomial.eval_prod]; push_cast
      refine Finset.prod_pos fun j hj => ?_
      have hj' : j < n := Finset.mem_range.mp hj
      have : (j : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : j < m)
      simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      push_cast; positivity
    have hP_pos : 0 < (((P n).eval (m : ℚ) : ℚ) : ℝ) := by
      unfold P; rw [Polynomial.eval_prod]; push_cast
      refine Finset.prod_pos fun j hj => ?_
      have hj' : j ≤ 3 * n := (Finset.mem_Icc.mp hj).2
      have : (j : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : j < m)
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      push_cast; linarith
    have hN_pos : 0 < (((N n i).eval (m : ℚ) : ℚ) : ℝ) := by
      unfold N
      split_ifs
      · exact hP_pos
      · rw [Polynomial.eval_mul, Rat.cast_mul]
        have hfac : 0 < (((X - C (3 * n + 1 : ℚ)).eval (m : ℚ) : ℚ) : ℝ) := by
          simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          push_cast
          have : (3 * n + 1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 3 * n + 1 < m)
          linarith
        exact mul_pos hfac hP_pos
    rw [Rat.cast_div]
    exact mul_pos (mul_pos ha_pos (div_pos hN_pos hD_pos)) ht_pos
  constructor
  · have hle : u (2 * n + 1) ≤ R n i t := by
      rw [← hR.tsum_eq]
      exact hR.summable.le_tsum (2 * n + 1) (fun k _ => hu_nonneg k)
    linarith
  · have hzero : ∀ k < 2 * n, u k = 0 := by
      intro k hk
      dsimp only [u]
      set m := n + 1 + k
      have hP0 : (P n).eval (m : ℚ) = 0 := by
        unfold P; rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero (i := m) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by simp)
      have hN0 : (N n i).eval (m : ℚ) = 0 := by
        unfold N; split_ifs <;> simp [hP0]
      simp [hN0]
    have hshift : HasSum (fun r : ℕ => u (2 * n + r)) (R n i t) := by
      have hfin : ∑ k ∈ Finset.range (2 * n), u k = 0 :=
        Finset.sum_eq_zero fun k hk => hzero k (Finset.mem_range.mp hk)
      have h1 := (hasSum_nat_add_iff' (2 * n)).mpr hR
      rw [hfin, sub_zero] at h1
      convert h1 using 1
      ext r; rw [add_comm]
    set v : ℕ → ℝ := fun r =>
      Real.exp ((n : ℝ) * phistar) * ((3 * (n : ℝ) + ((r : ℝ) + 1)) * rho ^ (r + 1))
    have hv_sum : HasSum v (Real.exp ((n : ℝ) * phistar) *
        (3 * n * rho / (1 - rho) + rho / (1 - rho) ^ 2)) := by
      have h1 := hasSum_rho_shifted.mul_left (3 * (n : ℝ))
      have h2 := hasSum_arith_geom_rho
      have h3 := (h1.add h2).mul_left (Real.exp ((n : ℝ) * phistar))
      convert h3 using 1
      · ext r; dsimp only [v]; ring
      · ring
    have hle_term : ∀ r : ℕ, u (2 * n + r) ≤ v r := by
      intro r
      dsimp only [u, v]
      set m := n + 1 + (2 * n + r)
      have hm_eq : m = 3 * n + 1 + r := by omega
      have hm3 : 3 * n + 1 ≤ m := by omega
      have ha_le : (a m : ℝ) ≤ 1 := (a_pos_and_le_one m).2
      have ha_pos : 0 < (a m : ℝ) := (a_pos_and_le_one m).1
      have hD_pos : 0 < (((D n).eval (m : ℚ) : ℚ) : ℝ) := by
        unfold D; rw [Polynomial.eval_prod]; push_cast
        refine Finset.prod_pos fun j hj => ?_
        have hj' : j < n := Finset.mem_range.mp hj
        have : (j : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : j < m)
        simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        push_cast; positivity
      have hP_pos : 0 < (((P n).eval (m : ℚ) : ℚ) : ℝ) := by
        unfold P; rw [Polynomial.eval_prod]; push_cast
        refine Finset.prod_pos fun j hj => ?_
        have hj' : j ≤ 3 * n := (Finset.mem_Icc.mp hj).2
        have : (j : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : j < m)
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        push_cast; linarith
      have hN_le : (((N n i).eval (m : ℚ) : ℚ) : ℝ) ≤
          (m : ℝ) * (((P n).eval (m : ℚ) : ℚ) : ℝ) := by
        unfold N
        split_ifs
        · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
          nlinarith
        · rw [Polynomial.eval_mul, Rat.cast_mul]
          have hfac : (((X - C (3 * n + 1 : ℚ)).eval (m : ℚ) : ℚ) : ℝ) ≤ (m : ℝ) := by
            simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
            push_cast; linarith
          exact mul_le_mul_of_nonneg_right hfac hP_pos.le
      have ht_pow : (t : ℝ) ^ m = (16 : ℝ) ^ (-(m : ℤ)) := by
        unfold t
        rw [zpow_neg, zpow_natCast, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, one_div, inv_pow]
      have hpt := pointwise_remainder n m hn hm3 16 (by norm_num)
      have htan := phi_tangent ((m : ℝ) / n) (by
        have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        rw [le_div_iff₀ hnR]
        exact_mod_cast (by omega : 3 * n ≤ m))
      have hrho_pos : 0 < rho := by unfold rho; norm_num
      have hexp_eq : Real.exp ((n : ℝ) * (phistar + ((m : ℝ) / n - 3) * Real.log rho)) =
          Real.exp ((n : ℝ) * phistar) * rho ^ (r + 1) := by
        have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have harg : (n : ℝ) * (phistar + ((m : ℝ) / n - 3) * Real.log rho) =
            (n : ℝ) * phistar + ((r + 1 : ℕ) : ℝ) * Real.log rho := by
          have hmR : (m : ℝ) = 3 * (n : ℝ) + ((r + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : m = 3 * n + (r + 1))
          rw [hmR]
          field_simp
          ring
        rw [harg, Real.exp_add, ← Real.log_pow, Real.exp_log (pow_pos hrho_pos _)]
      have hstep1 : (a m : ℝ) * (((N n i).eval (m : ℚ) / (D n).eval (m : ℚ) : ℚ) : ℝ) *
          (t : ℝ) ^ m ≤
          (m : ℝ) * ((((P n).eval (m : ℚ) / (D n).eval (m : ℚ) : ℚ) : ℝ) * (16 : ℝ) ^ (-(m : ℤ))) := by
        rw [ht_pow, Rat.cast_div, Rat.cast_div]
        have h1 : (((N n i).eval (m : ℚ) : ℚ) : ℝ) / (((D n).eval (m : ℚ) : ℚ) : ℝ) ≤
            (m : ℝ) * ((((P n).eval (m : ℚ) : ℚ) : ℝ) / (((D n).eval (m : ℚ) : ℚ) : ℝ)) := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right hN_le hD_pos.le
        have h2 : 0 ≤ (((N n i).eval (m : ℚ) : ℚ) : ℝ) / (((D n).eval (m : ℚ) : ℚ) : ℝ) := by
          unfold N
          split_ifs
          · exact div_nonneg hP_pos.le hD_pos.le
          · rw [Polynomial.eval_mul, Rat.cast_mul]
            have hfac : 0 ≤ (((X - C (3 * n + 1 : ℚ)).eval (m : ℚ) : ℚ) : ℝ) := by
              simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
              push_cast
              have : (3 * n + 1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
              linarith
            exact div_nonneg (mul_nonneg hfac hP_pos.le) hD_pos.le
        have h3 : (a m : ℝ) * ((((N n i).eval (m : ℚ) : ℚ) : ℝ) / (((D n).eval (m : ℚ) : ℚ) : ℝ)) ≤
            1 * ((m : ℝ) * ((((P n).eval (m : ℚ) : ℚ) : ℝ) / (((D n).eval (m : ℚ) : ℚ) : ℝ))) :=
          mul_le_mul ha_le h1 h2 (by norm_num)
        rw [one_mul] at h3
        have h16pos : 0 ≤ (16 : ℝ) ^ (-(m : ℤ)) := (zpow_pos (by norm_num) _).le
        have := mul_le_mul_of_nonneg_right h3 h16pos
        linarith
      have hstep2 : Real.exp ((n : ℝ) * Phi 16 ((m : ℝ) / n)) ≤
          Real.exp ((n : ℝ) * phistar) * rho ^ (r + 1) := by
        rw [← hexp_eq]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htan (Nat.cast_nonneg n))
      have hm_cast : (m : ℝ) = 3 * (n : ℝ) + ((r : ℝ) + 1) := by
        have : m = 3 * n + (r + 1) := by omega
        rw [this]; push_cast; ring
      calc (a m : ℝ) * (((N n i).eval (m : ℚ) / (D n).eval (m : ℚ) : ℚ) : ℝ) * (t : ℝ) ^ m
          ≤ (m : ℝ) * ((((P n).eval (m : ℚ) / (D n).eval (m : ℚ) : ℚ) : ℝ) *
              (16 : ℝ) ^ (-(m : ℤ))) := hstep1
        _ ≤ (m : ℝ) * Real.exp ((n : ℝ) * Phi 16 ((m : ℝ) / n)) :=
            mul_le_mul_of_nonneg_left hpt (Nat.cast_nonneg m)
        _ ≤ (m : ℝ) * (Real.exp ((n : ℝ) * phistar) * rho ^ (r + 1)) :=
            mul_le_mul_of_nonneg_left hstep2 (Nat.cast_nonneg m)
        _ = Real.exp ((n : ℝ) * phistar) * ((3 * (n : ℝ) + ((r : ℝ) + 1)) * rho ^ (r + 1)) := by
            rw [hm_cast]; ring
    exact hasSum_le hle_term hshift hv_sum

/-! ### 4. Decay of integer linear forms (M4) -/

theorem integer_forms_decay :
    Tendsto (fun n : ℕ => |(e n : ℝ)*L n|) atTop (nhds 0) := by
  have heta : eta < 0 := eta_negative
  set δ : ℝ := -eta / 2
  have hδ : 0 < δ := by unfold δ; linarith
  have hden := denominator_upper δ hδ
  have hbound : ∀ᶠ n : ℕ in atTop,
      |(e n : ℝ) * L n| ≤
        (20 : ℝ) ^ 306 * (3 * rho / (1 - rho) + rho / (1 - rho) ^ 2) *
          ((n : ℝ) ^ 307 * Real.exp (-δ * (n : ℝ))) := by
    filter_upwards [hden, eventually_ge_atTop 1] with n hdn hn
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hL := elimination n hn
    have hbeta := beta_height n hn 16 (by norm_num)
    have hb16 := b16_bound
    have hR0 := explicit_remainder n 0 hn
    have hR1 := explicit_remainder n 1 hn
    have ht_eq : (1 / (16 : ℝ)) = (t : ℝ) := by unfold t; norm_num
    rw [ht_eq] at hbeta
    have hbeta0_eq : evalReal (betaPoly n 0) (t : ℝ) = (beta n 0 : ℝ) := by
      unfold evalReal beta
      exact Polynomial.eval₂_hom (Rat.castHom ℝ) t
    have hbeta1_eq : evalReal (betaPoly n 1) (t : ℝ) = (beta n 1 : ℝ) := by
      unfold evalReal beta
      exact Polynomial.eval₂_hom (Rat.castHom ℝ) t
    rw [hbeta0_eq, hbeta1_eq] at hbeta
    have hbeta_bstar : |(beta n 0 : ℝ)| + |(beta n 1 : ℝ)| ≤
        (20 * (n : ℝ)) ^ 306 * Real.exp ((n : ℝ) * bstar) :=
      hbeta.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb16 (Nat.cast_nonneg n)))
        (by positivity))
    set M : ℝ := Real.exp ((n : ℝ) * phistar) * (3 * (n : ℝ) * rho / (1 - rho) + rho / (1 - rho) ^ 2)
    have hM_nn : 0 ≤ M := by
      have hrho0 : 0 < rho := by unfold rho; norm_num
      have hrho1 : 0 < 1 - rho := by unfold rho; norm_num
      positivity
    have hL_abs : |L n| ≤ (|(beta n 0 : ℝ)| + |(beta n 1 : ℝ)|) * M := by
      rw [hL]
      calc |(beta n 1 : ℝ) * R n 0 t - (beta n 0 : ℝ) * R n 1 t|
          ≤ |(beta n 1 : ℝ) * R n 0 t| + |(beta n 0 : ℝ) * R n 1 t| := abs_sub _ _
        _ = |(beta n 1 : ℝ)| * |R n 0 t| + |(beta n 0 : ℝ)| * |R n 1 t| := by
            rw [abs_mul, abs_mul]
        _ = |(beta n 1 : ℝ)| * R n 0 t + |(beta n 0 : ℝ)| * R n 1 t := by
            rw [abs_of_pos hR0.1, abs_of_pos hR1.1]
        _ ≤ |(beta n 1 : ℝ)| * M + |(beta n 0 : ℝ)| * M :=
            add_le_add (mul_le_mul_of_nonneg_left hR0.2 (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hR1.2 (abs_nonneg _))
        _ = (|(beta n 0 : ℝ)| + |(beta n 1 : ℝ)|) * M := by ring
    have he_pos : 0 < (e n : ℝ) := by
      unfold e
      exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.lcm_ne_zero (U n).den_nz (Vstar n).den_nz))
    have he_le : (e n : ℝ) ≤ Real.exp ((4 * cstar + 4 * Real.log 2 + δ) * (n : ℝ)) := by
      rw [← Real.log_le_iff_le_exp he_pos]
      exact hdn
    have hM_le : M ≤ (3 * rho / (1 - rho) + rho / (1 - rho) ^ 2) * (n : ℝ) *
        Real.exp ((n : ℝ) * phistar) := by
      have hrho0 : 0 < rho := by unfold rho; norm_num
      have hrho1 : 0 < 1 - rho := by unfold rho; norm_num
      have h1 : 3 * (n : ℝ) * rho / (1 - rho) + rho / (1 - rho) ^ 2 ≤
          (3 * rho / (1 - rho) + rho / (1 - rho) ^ 2) * (n : ℝ) := by
        have h2 : rho / (1 - rho) ^ 2 ≤ rho / (1 - rho) ^ 2 * (n : ℝ) :=
          le_mul_of_one_le_right (by positivity) hnR
        have h3 : (3 * rho / (1 - rho) + rho / (1 - rho) ^ 2) * (n : ℝ) =
            3 * (n : ℝ) * rho / (1 - rho) + rho / (1 - rho) ^ 2 * (n : ℝ) := by ring
        linarith
      dsimp only [M]
      calc Real.exp ((n : ℝ) * phistar) * (3 * (n : ℝ) * rho / (1 - rho) + rho / (1 - rho) ^ 2)
          ≤ Real.exp ((n : ℝ) * phistar) * ((3 * rho / (1 - rho) + rho / (1 - rho) ^ 2) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = (3 * rho / (1 - rho) + rho / (1 - rho) ^ 2) * (n : ℝ) * Real.exp ((n : ℝ) * phistar) := by
            ring
    have hexp_comb : Real.exp ((4 * cstar + 4 * Real.log 2 + δ) * (n : ℝ)) *
        (Real.exp ((n : ℝ) * bstar) * Real.exp ((n : ℝ) * phistar)) =
        Real.exp (-δ * (n : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      unfold δ eta
      ring
    rw [abs_mul, abs_of_pos he_pos]
    calc (e n : ℝ) * |L n|
        ≤ Real.exp ((4 * cstar + 4 * Real.log 2 + δ) * (n : ℝ)) *
            ((|(beta n 0 : ℝ)| + |(beta n 1 : ℝ)|) * M) :=
          mul_le_mul he_le hL_abs (abs_nonneg _) (Real.exp_pos _).le
      _ ≤ Real.exp ((4 * cstar + 4 * Real.log 2 + δ) * (n : ℝ)) *
            (((20 * (n : ℝ)) ^ 306 * Real.exp ((n : ℝ) * bstar)) *
              ((3 * rho / (1 - rho) + rho / (1 - rho) ^ 2) * (n : ℝ) *
                Real.exp ((n : ℝ) * phistar))) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          exact mul_le_mul hbeta_bstar hM_le hM_nn (by positivity)
      _ = (20 : ℝ) ^ 306 * (3 * rho / (1 - rho) + rho / (1 - rho) ^ 2) *
            ((n : ℝ) ^ 307 *
              (Real.exp ((4 * cstar + 4 * Real.log 2 + δ) * (n : ℝ)) *
                (Real.exp ((n : ℝ) * bstar) * Real.exp ((n : ℝ) * phistar)))) := by
          have hpow : (n : ℝ) ^ 306 * (n : ℝ) = (n : ℝ) ^ 307 := (pow_succ (n : ℝ) 306).symm
          rw [mul_pow]
          set c20 : ℝ := (20 : ℝ) ^ 306
          set n306 : ℝ := (n : ℝ) ^ 306
          set n307 : ℝ := (n : ℝ) ^ 307
          linear_combination ((3 * rho / (1 - rho) + rho / (1 - rho) ^ 2) * c20 *
            Real.exp ((4 * cstar + 4 * Real.log 2 + δ) * (n : ℝ)) *
            Real.exp ((n : ℝ) * bstar) * Real.exp ((n : ℝ) * phistar)) * hpow
      _ = (20 : ℝ) ^ 306 * (3 * rho / (1 - rho) + rho / (1 - rho) ^ 2) *
            ((n : ℝ) ^ 307 * Real.exp (-δ * (n : ℝ))) := by
          rw [hexp_comb]
  have htend_core : Tendsto (fun n : ℕ => (n : ℝ) ^ 307 * Real.exp (-δ * (n : ℝ))) atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ => x ^ 307 * Real.exp (-x)) atTop (nhds 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 307
    have h2 : Tendsto (fun n : ℕ => δ * (n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hδ tendsto_natCast_atTop_atTop
    have h3 : Tendsto (fun n : ℕ => (δ * (n : ℝ)) ^ 307 * Real.exp (-(δ * (n : ℝ)))) atTop (nhds 0) :=
      h1.comp h2
    have h4 := h3.const_mul (δ ^ 307)⁻¹
    simp only [mul_zero] at h4
    convert h4 using 1
    ext n
    rw [mul_pow]
    have hδne : δ ^ 307 ≠ 0 := pow_ne_zero 307 hδ.ne'
    field_simp
  have htend_rhs : Tendsto (fun n : ℕ =>
      (20 : ℝ) ^ 306 * (3 * rho / (1 - rho) + rho / (1 - rho) ^ 2) *
        ((n : ℝ) ^ 307 * Real.exp (-δ * (n : ℝ)))) atTop (nhds 0) := by
    simpa using htend_core.const_mul ((20 : ℝ) ^ 306 * (3 * rho / (1 - rho) + rho / (1 - rho) ^ 2))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
    (Eventually.of_forall fun _ => abs_nonneg _) hbound

/-! ### 5. Summability of the target series -/

lemma two_pow_le_centralBinom (m : ℕ) : 2 ^ m ≤ Nat.centralBinom m := by
  induction m with
  | zero => norm_num [Nat.centralBinom]
  | succ k ih =>
    have hrec := Nat.succ_mul_centralBinom_succ k
    have h1 : (k + 1) * 2 ^ (k + 1) ≤ (k + 1) * Nat.centralBinom (k + 1) := by
      calc (k + 1) * 2 ^ (k + 1) = 2 * (k + 1) * 2 ^ k := by ring
        _ ≤ 2 * (2 * k + 1) * 2 ^ k := by
            have : k + 1 ≤ 2 * k + 1 := by omega
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 this)
        _ ≤ 2 * (2 * k + 1) * Nat.centralBinom k := Nat.mul_le_mul_left _ ih
        _ = (k + 1) * Nat.centralBinom (k + 1) := by rw [← hrec]
    exact Nat.le_of_mul_le_mul_left h1 (Nat.succ_pos k)

/-- Explicitly check summability because tsum is totalized. -/
theorem target_summable : Summable (fun m : ℕ => ((Nat.centralBinom m : ℝ)^2)⁻¹) := by
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1))
  have h2 : (2 : ℝ) ^ m ≤ (Nat.centralBinom m : ℝ) := by
    exact_mod_cast two_pow_le_centralBinom m
  have h4 : (4 : ℝ) ^ m ≤ (Nat.centralBinom m : ℝ) ^ 2 := by
    have : (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm]
    rw [this]
    exact sq_le_sq' (by linarith [pow_pos (by norm_num : (0 : ℝ) < 2) m]) h2
  calc ((Nat.centralBinom m : ℝ) ^ 2)⁻¹ ≤ ((4 : ℝ) ^ m)⁻¹ :=
        inv_anti₀ (by positivity) h4
    _ = (1 / 4 : ℝ) ^ m := by rw [one_div, inv_pow]

end CentralBinomial

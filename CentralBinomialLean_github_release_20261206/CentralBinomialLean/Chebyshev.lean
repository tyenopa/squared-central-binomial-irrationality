import CentralBinomialLean.Arith
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section
open scoped BigOperators
open Polynomial Filter MeasureTheory ArithmeticFunction
namespace CentralBinomial

/-! ### 1. 30-periodic weight function -/

lemma int_floor_div_natCast (u : ℝ) (d : ℕ) (hd : 0 < d) :
    ⌊u / (d : ℝ)⌋ = ⌊u⌋ / (d : ℤ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdZ : (0 : ℤ) < (d : ℤ) := Nat.cast_pos.mpr hd
  rw [Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ hdR]
    calc ((⌊u⌋ / (d : ℤ) : ℤ) : ℝ) * (d : ℝ)
        = (((⌊u⌋ / (d : ℤ)) * (d : ℤ) : ℤ) : ℝ) := by push_cast; rfl
      _ ≤ (⌊u⌋ : ℝ) := by exact_mod_cast Int.ediv_mul_le ⌊u⌋ hdZ.ne'
      _ ≤ u := Int.floor_le u
  · rw [div_lt_iff₀ hdR]
    have hlt : ⌊u⌋ + 1 ≤ (⌊u⌋ / (d : ℤ) + 1) * (d : ℤ) := by
      have h1 := Int.mul_ediv_add_emod ⌊u⌋ (d : ℤ)
      have h2 := Int.emod_lt_of_pos ⌊u⌋ hdZ
      nlinarith
    calc u < (⌊u⌋ : ℝ) + 1 := Int.lt_floor_add_one u
      _ = ((⌊u⌋ + 1 : ℤ) : ℝ) := by push_cast; rfl
      _ ≤ (((⌊u⌋ / (d : ℤ) + 1) * (d : ℤ) : ℤ) : ℝ) := by exact_mod_cast hlt
      _ = ((⌊u⌋ / (d : ℤ) : ℤ) + 1) * (d : ℝ) := by push_cast; ring

lemma weight_eq_int (u : ℝ) :
    weight u = ⌊u⌋ - ⌊u⌋ / 2 - ⌊u⌋ / 3 - ⌊u⌋ / 5 + ⌊u⌋ / 30 := by
  unfold weight
  have h2 := int_floor_div_natCast u 2 (by norm_num)
  have h3 := int_floor_div_natCast u 3 (by norm_num)
  have h5 := int_floor_div_natCast u 5 (by norm_num)
  have h30 := int_floor_div_natCast u 30 (by norm_num)
  norm_num at h2 h3 h5 h30
  rw [h2, h3, h5, h30]

theorem weight_periodic (u : ℝ) : weight (u+30) = weight u := by
  rw [weight_eq_int, weight_eq_int]
  have h : ⌊u + 30⌋ = ⌊u⌋ + 30 := by
    have := Int.floor_add_intCast u 30
    simp
  rw [h]
  omega

theorem weight_bounds (u : ℝ) : 0 ≤ weight u ∧ weight u ≤ 1 := by
  rw [weight_eq_int]
  omega

lemma weight_eq_one_of_one_to_five {u : ℝ} (h1 : 1 ≤ ⌊u⌋) (h6 : ⌊u⌋ < 6) :
    weight u = 1 := by
  rw [weight_eq_int]
  omega

lemma weight_eq_one_of_seven_to_nine {u : ℝ} (h7 : 7 ≤ ⌊u⌋) (h10 : ⌊u⌋ < 10) :
    weight u = 1 := by
  rw [weight_eq_int]
  omega

/-! ### 2. Chebyshev recurrence for ψ via E(x) -/

lemma card_multiples_Ioc (N m : ℕ) (hm : 0 < m) :
    ((Finset.Ioc 0 N).filter (fun k => m ∣ k)).card = N / m := by
  have hbij : ((Finset.Ioc 0 N).filter (fun k => m ∣ k)).card = (Finset.Ioc 0 (N / m)).card := by
    refine Finset.card_bij (fun k _ => k / m) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hk ⊢
      rcases hk with ⟨⟨hk0, hkN⟩, ⟨q, rfl⟩⟩
      have hq0 : 0 < q := Nat.pos_of_mul_pos_left hk0
      rw [Nat.mul_div_cancel_left q hm]
      exact ⟨hq0, (Nat.le_div_iff_mul_le hm).mpr (by simpa [mul_comm] using hkN)⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_filter] at hk₁ hk₂
      rw [← Nat.mul_div_cancel' hk₁.2, ← Nat.mul_div_cancel' hk₂.2, heq]
    · intro q hq
      simp only [Finset.mem_Ioc] at hq
      refine ⟨m * q, ?_, Nat.mul_div_cancel_left q hm⟩
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨Nat.mul_pos hm hq.1, ?_⟩, dvd_mul_right m q⟩
      have := (Nat.le_div_iff_mul_le hm).mp hq.2
      simpa [mul_comm] using this
  rw [hbij, Nat.card_Ioc, Nat.sub_zero]

lemma log_factorial_eq_sum_log (N : ℕ) :
    Real.log (N.factorial : ℝ) = ∑ k ∈ Finset.Ioc 0 N, Real.log (k : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le N), ← ih, Nat.factorial_succ]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), add_comm]

lemma log_factorial_eq_sum_vonMangoldt (N : ℕ) :
    Real.log (N.factorial : ℝ) = ∑ m ∈ Finset.Ioc 0 N, Λ m * ((N / m : ℕ) : ℝ) := by
  rw [log_factorial_eq_sum_log]
  have h1 : ∀ k ∈ Finset.Ioc 0 N,
      Real.log (k : ℝ) = ∑ m ∈ Finset.Ioc 0 N, if m ∣ k then Λ m else 0 := by
    intro k hk
    have hk0 : k ≠ 0 := (Finset.mem_Ioc.mp hk).1.ne'
    have hkN : k ≤ N := (Finset.mem_Ioc.mp hk).2
    rw [← ArithmeticFunction.vonMangoldt_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext m
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨hmk, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hmk (Nat.pos_of_ne_zero hk0),
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hmk).trans hkN⟩, hmk⟩
    · rintro ⟨_, hmk⟩
      exact ⟨hmk, hk0⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm0 : 0 < m := (Finset.mem_Ioc.mp hm).1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_multiples_Ioc N m hm0, mul_comm]

lemma nat_floor_div_eq_div (x : ℝ) (d : ℕ) :
    ⌊x / (d : ℝ)⌋₊ = ⌊x⌋₊ / d := by
  by_cases hx : 0 ≤ x
  · by_cases hd : d = 0
    · subst hd; simp
    · have hd0 : 0 < d := Nat.pos_of_ne_zero hd
      have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd0
      rw [Nat.floor_eq_iff (div_nonneg hx hdR.le)]
      constructor
      · rw [le_div_iff₀ hdR]
        calc ((⌊x⌋₊ / d : ℕ) : ℝ) * (d : ℝ)
            = (((⌊x⌋₊ / d) * d : ℕ) : ℝ) := by push_cast; rfl
          _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ d
          _ ≤ x := Nat.floor_le hx
      · rw [div_lt_iff₀ hdR]
        calc x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
          _ = ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by push_cast; rfl
          _ ≤ (((⌊x⌋₊ / d + 1) * d : ℕ) : ℝ) := by
              exact_mod_cast (by
                have h1 := Nat.div_add_mod ⌊x⌋₊ d
                have h2 := Nat.mod_lt ⌊x⌋₊ hd0
                nlinarith : ⌊x⌋₊ + 1 ≤ (⌊x⌋₊ / d + 1) * d)
          _ = ((⌊x⌋₊ / d : ℕ) + 1) * (d : ℝ) := by push_cast; ring
  · push Not at hx
    have h1 : ⌊x⌋₊ = 0 := Nat.floor_of_nonpos hx.le
    have h2 : ⌊x / (d : ℝ)⌋₊ = 0 :=
      Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg hx.le (Nat.cast_nonneg d))
    rw [h1, h2, Nat.zero_div]

lemma factorialLog_div_eq_sum (x : ℝ) (d : ℕ) (_hd : 0 < d) :
    factorialLog (x / (d : ℝ)) =
      ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, Λ m * (((⌊x⌋₊ / m) / d : ℕ) : ℝ) := by
  unfold factorialLog
  rw [nat_floor_div_eq_div, log_factorial_eq_sum_vonMangoldt]
  have hsub : Finset.Ioc 0 (⌊x⌋₊ / d) ⊆ Finset.Ioc 0 ⌊x⌋₊ :=
    Finset.Ioc_subset_Ioc_right (Nat.div_le_self ⌊x⌋₊ d)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [Nat.div_div_eq_div_mul, mul_comm d m, ← Nat.div_div_eq_div_mul]
  · intro m hm hmnot
    simp only [Finset.mem_Ioc, not_and, not_le] at hm hmnot
    have hlt : ⌊x⌋₊ / d < m := hmnot hm.1
    rw [Nat.div_div_eq_div_mul, mul_comm m d, ← Nat.div_div_eq_div_mul,
      Nat.div_eq_of_lt hlt, Nat.cast_zero, mul_zero]

lemma E_eq_sum_weight (x : ℝ) (hx : 0 ≤ x) :
    E x = ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, Λ m * (weight (x / (m : ℝ)) : ℝ) := by
  unfold E
  have h1 := factorialLog_div_eq_sum x 1 (by norm_num)
  have h2 := factorialLog_div_eq_sum x 2 (by norm_num)
  have h3 := factorialLog_div_eq_sum x 3 (by norm_num)
  have h5 := factorialLog_div_eq_sum x 5 (by norm_num)
  have h30 := factorialLog_div_eq_sum x 30 (by norm_num)
  norm_num at h1 h2 h3 h5 h30
  rw [h1, h2, h3, h5, h30]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm0 : 0 < m := (Finset.mem_Ioc.mp hm).1
  have hxm_nonneg : 0 ≤ x / (m : ℝ) := div_nonneg hx (Nat.cast_nonneg m)
  have hfl : ⌊x / (m : ℝ)⌋ = ((⌊x⌋₊ / m : ℕ) : ℤ) := by
    rw [← nat_floor_div_eq_div, Int.natCast_floor_eq_floor hxm_nonneg]
  rw [weight_eq_int, hfl]
  have hd2 : (((⌊x⌋₊ / m : ℕ) : ℤ) / 2 : ℤ) = (((⌊x⌋₊ / m) / 2 : ℕ) : ℤ) := rfl
  have hd3 : (((⌊x⌋₊ / m : ℕ) : ℤ) / 3 : ℤ) = (((⌊x⌋₊ / m) / 3 : ℕ) : ℤ) := rfl
  have hd5 : (((⌊x⌋₊ / m : ℕ) : ℤ) / 5 : ℤ) = (((⌊x⌋₊ / m) / 5 : ℕ) : ℤ) := rfl
  have hd30 : (((⌊x⌋₊ / m : ℕ) : ℤ) / 30 : ℤ) = (((⌊x⌋₊ / m) / 30 : ℕ) : ℤ) := rfl
  rw [hd2, hd3, hd5, hd30]
  simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast]
  ring

theorem psi_recurrence (x : ℝ) (hx : 0 ≤ x) :
    E x ≤ Chebyshev.psi x ∧ Chebyshev.psi x ≤
      E x + Chebyshev.psi (x/6) - Chebyshev.psi (x/7) + Chebyshev.psi (x/10) := by
  have hE := E_eq_sum_weight x hx
  constructor
  · rw [hE, Chebyshev.psi]
    refine Finset.sum_le_sum fun m _ => ?_
    have hw : (weight (x / (m : ℝ)) : ℝ) ≤ 1 := by exact_mod_cast (weight_bounds (x / (m : ℝ))).2
    have hΛ : 0 ≤ Λ m := ArithmeticFunction.vonMangoldt_nonneg
    nlinarith
  · have hpsi_div : ∀ d : ℕ, 1 ≤ d →
        Chebyshev.psi (x / (d : ℝ)) =
          ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, if m ≤ ⌊x / (d : ℝ)⌋₊ then Λ m else 0 := by
      intro d hd
      rw [Chebyshev.psi, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext m
      simp only [Finset.mem_Ioc, Finset.mem_filter]
      have hle : ⌊x / (d : ℝ)⌋₊ ≤ ⌊x⌋₊ := by
        rw [nat_floor_div_eq_div]
        exact Nat.div_le_self ⌊x⌋₊ d
      constructor
      · rintro ⟨hm0, hmd⟩; exact ⟨⟨hm0, hmd.trans hle⟩, hmd⟩
      · rintro ⟨⟨hm0, _⟩, hmd⟩; exact ⟨hm0, hmd⟩
    have h6 := hpsi_div 6 (by norm_num)
    have h7 := hpsi_div 7 (by norm_num)
    have h10 := hpsi_div 10 (by norm_num)
    norm_num at h6 h7 h10
    rw [hE, Chebyshev.psi, h6, h7, h10]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun m hm => ?_
    have hm0 : 0 < m := (Finset.mem_Ioc.mp hm).1
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
    have hΛ : 0 ≤ Λ m := ArithmeticFunction.vonMangoldt_nonneg
    have hw0 : (0 : ℝ) ≤ (weight (x / (m : ℝ)) : ℝ) := by exact_mod_cast (weight_bounds _).1
    have h10_7 : ⌊x / 10⌋₊ ≤ ⌊x / 7⌋₊ := Nat.floor_mono (by linarith)
    have h7_6 : ⌊x / 7⌋₊ ≤ ⌊x / 6⌋₊ := Nat.floor_mono (by linarith)
    by_cases hm10 : m ≤ ⌊x / 10⌋₊
    · have hm7 : m ≤ ⌊x / 7⌋₊ := hm10.trans h10_7
      have hm6 : m ≤ ⌊x / 6⌋₊ := hm7.trans h7_6
      simp only [hm10, hm7, hm6, ↓reduceIte]
      nlinarith
    · by_cases hm7 : m ≤ ⌊x / 7⌋₊
      · have hm6 : m ≤ ⌊x / 6⌋₊ := hm7.trans h7_6
        simp only [hm10, hm7, hm6, ↓reduceIte]
        have hlt10 : x / 10 < (m : ℝ) := (Nat.floor_lt (by linarith)).mp (Nat.lt_of_not_ge hm10)
        have hle7 : (m : ℝ) ≤ x / 7 := (Nat.le_floor_iff (by linarith)).mp hm7
        have h7le : (7 : ℝ) ≤ x / (m : ℝ) := (le_div_iff₀ hmR).mpr (by linarith)
        have hlt10' : x / (m : ℝ) < 10 := (div_lt_iff₀ hmR).mpr (by linarith)
        have hfl7 : 7 ≤ ⌊x / (m : ℝ)⌋ := Int.le_floor.mpr (by exact_mod_cast h7le)
        have hfl10 : ⌊x / (m : ℝ)⌋ < 10 := Int.floor_lt.mpr (by exact_mod_cast hlt10')
        have hw1 : (weight (x / (m : ℝ)) : ℝ) = 1 := by
          exact_mod_cast weight_eq_one_of_seven_to_nine hfl7 hfl10
        rw [hw1]; linarith
      · by_cases hm6 : m ≤ ⌊x / 6⌋₊
        · simp only [hm10, hm7, hm6, ↓reduceIte]
          nlinarith
        · simp only [hm10, hm7, hm6, ↓reduceIte]
          have hlt6 : x / 6 < (m : ℝ) := (Nat.floor_lt (by linarith)).mp (Nat.lt_of_not_ge hm6)
          have hle1 : (m : ℝ) ≤ x := (Nat.le_floor_iff hx).mp (Finset.mem_Ioc.mp hm).2
          have h1le : (1 : ℝ) ≤ x / (m : ℝ) := (le_div_iff₀ hmR).mpr (by linarith)
          have hlt6' : x / (m : ℝ) < 6 := (div_lt_iff₀ hmR).mpr (by linarith)
          have hfl1 : 1 ≤ ⌊x / (m : ℝ)⌋ := Int.le_floor.mpr (by exact_mod_cast h1le)
          have hfl6 : ⌊x / (m : ℝ)⌋ < 6 := Int.floor_lt.mpr (by exact_mod_cast hlt6')
          have hw1 : (weight (x / (m : ℝ)) : ℝ) = 1 := by
            exact_mod_cast weight_eq_one_of_one_to_five hfl1 hfl6
          rw [hw1]; linarith

/-! ### 3. Elementary Stirling-free asymptotic for E(x) -/

lemma log_factorial_bounds (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) * Real.log N - N ≤ Real.log (N.factorial : ℝ) ∧
    Real.log (N.factorial : ℝ) ≤ (N : ℝ) * Real.log N - N + 1 + Real.log N := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    rw [Nat.factorial_succ]
    push_cast
    rw [Real.log_mul hk1pos.ne' (by positivity)]
    have hlog_upper : Real.log (((k : ℝ) + 1) / (k : ℝ)) ≤ 1 / (k : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hk1pos hkpos)
      have heq : ((k : ℝ) + 1) / (k : ℝ) - 1 = 1 / (k : ℝ) := by field_simp; ring
      linarith
    have hlog_lower : 1 / ((k : ℝ) + 1) ≤ Real.log (((k : ℝ) + 1) / (k : ℝ)) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hkpos hk1pos)
      have hinv : Real.log ((k : ℝ) / ((k : ℝ) + 1)) = -Real.log (((k : ℝ) + 1) / (k : ℝ)) := by
        rw [Real.log_div hkpos.ne' hk1pos.ne', Real.log_div hk1pos.ne' hkpos.ne']
        ring
      have heq : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) := by field_simp; ring
      linarith
    have hdiff : Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) =
        Real.log (((k : ℝ) + 1) / (k : ℝ)) :=
      (Real.log_div hk1pos.ne' hkpos.ne').symm
    constructor
    · have hmul : (k : ℝ) * Real.log (((k : ℝ) + 1) / (k : ℝ)) ≤ 1 := by
        calc (k : ℝ) * Real.log (((k : ℝ) + 1) / (k : ℝ))
            ≤ (k : ℝ) * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left hlog_upper hkpos.le
          _ = 1 := by field_simp
      nlinarith [ih.1, hdiff, hmul]
    · have hmul : 1 ≤ ((k : ℝ) + 1) * Real.log (((k : ℝ) + 1) / (k : ℝ)) := by
        calc (1 : ℝ) = ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1)) := by field_simp
          _ ≤ ((k : ℝ) + 1) * Real.log (((k : ℝ) + 1) / (k : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog_lower hk1pos.le
      nlinarith [ih.2, hdiff, hmul]

lemma factorialLog_approx (y x : ℝ) (hy0 : 0 ≤ y) (hx1 : 1 ≤ x) (hyx : y ≤ x) :
    |factorialLog y - (y * Real.log y - y)| ≤ 2 + 2 * Real.log (2 * x) := by
  have hlog2x_nonneg : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  by_cases hy1 : y < 1
  · have hfl : ⌊y⌋₊ = 0 := Nat.floor_eq_zero.mpr hy1
    unfold factorialLog
    rw [hfl, Nat.factorial_zero, Nat.cast_one, Real.log_one, zero_sub, abs_neg]
    by_cases hy_eq0 : y = 0
    · subst hy_eq0; simp; linarith
    · have hypos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hy_eq0)
      have hlog_neg : Real.log y ≤ 0 := Real.log_nonpos hy0 hy1.le
      have hylog_ge : -1 ≤ y * Real.log y := by
        have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hypos)
        rw [Real.log_inv] at h
        have hmul := mul_le_mul_of_nonneg_left h hy0
        rw [mul_sub, mul_inv_cancel₀ hypos.ne', mul_one] at hmul
        linarith
      rw [abs_le]
      constructor <;> nlinarith
  · push Not at hy1
    have hN1 : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy1)
    have hNpos : (0 : ℝ) < (⌊y⌋₊ : ℝ) := Nat.cast_pos.mpr hN1
    have hNle : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0
    have hylt : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
    have hlogN : Real.log (⌊y⌋₊ : ℝ) ≤ Real.log (2 * x) :=
      Real.log_le_log hNpos (by linarith)
    have hlogy : Real.log y ≤ Real.log (2 * x) :=
      Real.log_le_log (by linarith) (by linarith)
    have hlogy_nonneg : 0 ≤ Real.log y := Real.log_nonneg hy1
    have hbounds := log_factorial_bounds ⌊y⌋₊ hN1
    have hNlog_diff_upper : (⌊y⌋₊ : ℝ) * (Real.log y - Real.log (⌊y⌋₊ : ℝ)) ≤ y - (⌊y⌋₊ : ℝ) := by
      rw [← Real.log_div (by linarith) hNpos.ne']
      have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < y) hNpos)
      have hmul := mul_le_mul_of_nonneg_left h hNpos.le
      have heq : (⌊y⌋₊ : ℝ) * (y / (⌊y⌋₊ : ℝ) - 1) = y - (⌊y⌋₊ : ℝ) := by field_simp
      linarith
    have hNlog_diff_nonneg : 0 ≤ (⌊y⌋₊ : ℝ) * (Real.log y - Real.log (⌊y⌋₊ : ℝ)) :=
      mul_nonneg hNpos.le (sub_nonneg.mpr (Real.log_le_log hNpos hNle))
    have hstep_lower : -1 ≤ (y * Real.log y - y) -
        ((⌊y⌋₊ : ℝ) * Real.log (⌊y⌋₊ : ℝ) - (⌊y⌋₊ : ℝ)) := by
      have hid : (y * Real.log y - y) - ((⌊y⌋₊ : ℝ) * Real.log (⌊y⌋₊ : ℝ) - (⌊y⌋₊ : ℝ)) =
          (y - (⌊y⌋₊ : ℝ)) * Real.log y + (⌊y⌋₊ : ℝ) * (Real.log y - Real.log (⌊y⌋₊ : ℝ)) -
          (y - (⌊y⌋₊ : ℝ)) := by ring
      have h1 : 0 ≤ (y - (⌊y⌋₊ : ℝ)) * Real.log y := mul_nonneg (by linarith) hlogy_nonneg
      linarith
    have hstep_upper : (y * Real.log y - y) - ((⌊y⌋₊ : ℝ) * Real.log (⌊y⌋₊ : ℝ) - (⌊y⌋₊ : ℝ)) ≤
        Real.log (2 * x) := by
      have hid : (y * Real.log y - y) - ((⌊y⌋₊ : ℝ) * Real.log (⌊y⌋₊ : ℝ) - (⌊y⌋₊ : ℝ)) =
          (y - (⌊y⌋₊ : ℝ)) * Real.log y + (⌊y⌋₊ : ℝ) * (Real.log y - Real.log (⌊y⌋₊ : ℝ)) -
          (y - (⌊y⌋₊ : ℝ)) := by ring
      have h1 : (y - (⌊y⌋₊ : ℝ)) * Real.log y ≤ 1 * Real.log y :=
        mul_le_mul_of_nonneg_right (by linarith) hlogy_nonneg
      linarith
    unfold factorialLog
    rw [abs_le]
    constructor <;> linarith [hbounds.1, hbounds.2]

theorem E_asymptotic : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
    |E x - chebA*x| ≤ C * Real.log (2*x) := by
  refine ⟨30, by norm_num, fun x hx => ?_⟩
  have h1 := factorialLog_approx x x (by linarith) hx (le_refl x)
  have h2 := factorialLog_approx (x / 2) x (by linarith) hx (by linarith)
  have h3 := factorialLog_approx (x / 3) x (by linarith) hx (by linarith)
  have h5 := factorialLog_approx (x / 5) x (by linarith) hx (by linarith)
  have h30 := factorialLog_approx (x / 30) x (by linarith) hx (by linarith)
  have hxpos : 0 < x := by linarith
  have hmain : (x * Real.log x - x) -
      ((x / 2) * Real.log (x / 2) - x / 2) -
      ((x / 3) * Real.log (x / 3) - x / 3) -
      ((x / 5) * Real.log (x / 5) - x / 5) +
      ((x / 30) * Real.log (x / 30) - x / 30) = chebA * x := by
    rw [Real.log_div hxpos.ne' (by norm_num), Real.log_div hxpos.ne' (by norm_num),
      Real.log_div hxpos.ne' (by norm_num), Real.log_div hxpos.ne' (by norm_num)]
    unfold chebA
    ring
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
    rw [Real.log_inv] at h
    linarith
  have hlog2x : (1 / 2 : ℝ) ≤ Real.log (2 * x) :=
    hlog2.trans (Real.log_le_log (by norm_num) (by linarith))
  have hsplit : E x - chebA * x =
      (factorialLog x - (x * Real.log x - x)) -
      (factorialLog (x / 2) - ((x / 2) * Real.log (x / 2) - x / 2)) -
      (factorialLog (x / 3) - ((x / 3) * Real.log (x / 3) - x / 3)) -
      (factorialLog (x / 5) - ((x / 5) * Real.log (x / 5) - x / 5)) +
      (factorialLog (x / 30) - ((x / 30) * Real.log (x / 30) - x / 30)) := by
    unfold E
    linarith
  rw [hsplit]
  rw [abs_le] at h1 h2 h3 h5 h30 ⊢
  constructor <;> linarith

/-! ### 4. Eventual upper bound ψ(x) ≤ (c_* + ε) x via contraction -/

lemma log_le_two_sqrt {t : ℝ} (ht : 0 < t) : Real.log t ≤ 2 * Real.sqrt t := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have h1 : Real.log (Real.sqrt t) ≤ Real.sqrt t - 1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log t = ((2 : ℕ) : ℝ) * Real.log (Real.sqrt t) := by
    rw [← Real.log_pow, Real.sq_sqrt ht.le]
  norm_num at h2
  linarith

theorem psi_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, Chebyshev.psi x ≤ (cstar+ε)*x := by
  obtain ⟨C, hCpos, hE⟩ := E_asymptotic
  set δ : ℝ := 77 * ε / 240 with hδ_def
  have hδpos : 0 < δ := by positivity
  set X₀ : ℝ := max 7 (7 * (32 * C ^ 2 / δ ^ 2)) with hX₀_def
  have hX₀_ge7 : 7 ≤ X₀ := le_max_left _ _
  have hX₀_pos : 0 < X₀ := by linarith
  have hE_err : ∀ y : ℝ, X₀ / 7 ≤ y → |E y - chebA * y| ≤ δ * y := by
    intro y hy
    have hy1 : 1 ≤ y := by linarith
    have hy_big : 32 * C ^ 2 / δ ^ 2 ≤ y := by
      have : 7 * (32 * C ^ 2 / δ ^ 2) ≤ X₀ := le_max_right _ _
      linarith
    have hlog : Real.log (2 * y) ≤ 2 * Real.sqrt (2 * y) := log_le_two_sqrt (by linarith)
    have hsqrt_le : 2 * C * Real.sqrt (2 * y) ≤ δ * y := by
      have hsq : (2 * C * Real.sqrt (2 * y)) ^ 2 ≤ (δ * y) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
        have h1 : 8 * C ^ 2 ≤ δ ^ 2 * y := by
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < δ ^ 2)).mp hy_big
          nlinarith
        nlinarith
      nlinarith [sq_nonneg (2 * C * Real.sqrt (2 * y) - δ * y),
        mul_nonneg hCpos.le (Real.sqrt_nonneg (2 * y)), mul_nonneg hδpos.le (by linarith : 0 ≤ y)]
    calc |E y - chebA * y| ≤ C * Real.log (2 * y) := hE y hy1
      _ ≤ C * (2 * Real.sqrt (2 * y)) := mul_le_mul_of_nonneg_left hlog hCpos.le
      _ = 2 * C * Real.sqrt (2 * y) := by ring
      _ ≤ δ * y := hsqrt_le
  set M₀ : ℝ := Real.log 4 + 4
  set Bstar : ℝ := cstar + ε / 2
  set D₀ : ℝ := max (M₀ - Bstar) 0
  have hD₀_nonneg : 0 ≤ D₀ := le_max_right _ _
  have hiter : ∀ k : ℕ, ∀ x : ℝ, (10 : ℝ) ^ k * X₀ ≤ x →
      Chebyshev.psi x ≤ (Bstar + (4 / 15 : ℝ) ^ k * D₀) * x := by
    intro k
    induction k with
    | zero =>
      intro x hx
      simp only [pow_zero, one_mul] at hx ⊢
      have hx0 : 0 ≤ x := by linarith
      have hpsi := Chebyshev.psi_le_const_mul_self hx0
      have hM : M₀ ≤ Bstar + D₀ := by
        have := le_max_left (M₀ - Bstar) 0
        linarith
      exact hpsi.trans (mul_le_mul_of_nonneg_right hM hx0)
    | succ k ih =>
      intro x hx
      have hx0 : 0 ≤ x := by
        have : (0 : ℝ) ≤ (10 : ℝ) ^ (k + 1) * X₀ := by positivity
        linarith
      have hrec := (psi_recurrence x hx0).2
      have h10k : (10 : ℝ) ^ k * X₀ ≤ x / 10 := by
        rw [pow_succ] at hx
        linarith
      have h6 : (10 : ℝ) ^ k * X₀ ≤ x / 6 := by linarith
      have h7_E : X₀ / 7 ≤ x / 7 := by
        have h1 : (1 : ℝ) ≤ (10 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        nlinarith
      have hx_E : X₀ / 7 ≤ x := by linarith
      have hEx_up : E x ≤ (chebA + δ) * x := by
        have := (abs_le.mp (hE_err x hx_E)).2
        linarith
      have hE7_lo : (chebA - δ) * (x / 7) ≤ Chebyshev.psi (x / 7) := by
        have h1 := (abs_le.mp (hE_err (x / 7) h7_E)).1
        have h2 := (psi_recurrence (x / 7) (by linarith)).1
        linarith
      have hpsi6 := ih (x / 6) h6
      have hpsi10 := ih (x / 10) h10k
      have hcoef : (chebA + δ) * x + (Bstar + (4 / 15 : ℝ) ^ k * D₀) * (x / 6) -
          (chebA - δ) * (x / 7) + (Bstar + (4 / 15 : ℝ) ^ k * D₀) * (x / 10) =
          (Bstar + (4 / 15 : ℝ) ^ (k + 1) * D₀) * x := by
        rw [pow_succ]
        unfold Bstar cstar
        rw [hδ_def]
        ring
      linarith
  have hpow_small : ∃ k : ℕ, (4 / 15 : ℝ) ^ k * D₀ ≤ ε / 2 := by
    by_cases hD0 : D₀ = 0
    · exact ⟨0, by rw [hD0, mul_zero]; linarith⟩
    · have hDpos : 0 < D₀ := lt_of_le_of_ne hD₀_nonneg (Ne.symm hD0)
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos (half_pos hε) hDpos)
        (by norm_num : (4 / 15 : ℝ) < 1)
      refine ⟨k, ?_⟩
      exact ((lt_div_iff₀ hDpos).mp hk).le
  obtain ⟨k, hk⟩ := hpow_small
  rw [Filter.eventually_atTop]
  refine ⟨(10 : ℝ) ^ k * X₀, fun x hx => ?_⟩
  have hx0 : 0 ≤ x := by
    have : (0 : ℝ) ≤ (10 : ℝ) ^ k * X₀ := by positivity
    linarith
  calc Chebyshev.psi x ≤ (Bstar + (4 / 15 : ℝ) ^ k * D₀) * x := hiter k x hx
    _ ≤ (cstar + ε) * x := by
        apply mul_le_mul_of_nonneg_right _ hx0
        unfold Bstar
        linarith

/-! ### 5. Odd-band prime sum bound -/

lemma prime_dvd_centralBinom_of_odd_div {n p : ℕ} (hp : p.Prime)
    (hodd : Odd (2 * n / p)) : p ∣ Nat.choose (2 * n) n := by
  have : Fact p.Prime := ⟨hp⟩
  have hch_ne : Nat.choose (2 * n) n ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hfac_eq : Nat.choose (2 * n) n * n.factorial * n.factorial = (2 * n).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
    simpa [show 2 * n - n = n by omega] using h
  have hval_eq : multiplicity p (Nat.choose (2 * n) n) + 2 * multiplicity p n.factorial =
      multiplicity p (2 * n).factorial := by
    have h1 := congrArg (multiplicity p) hfac_eq
    rw [Nat.multiplicity_mul (mul_ne_zero hch_ne (Nat.factorial_ne_zero n))
        (Nat.factorial_ne_zero n),
      Nat.multiplicity_mul hch_ne (Nat.factorial_ne_zero n)] at h1
    omega
  set b := Nat.log p (2 * n) + 1
  have hb2 : Nat.log p (2 * n) < b := Nat.lt_succ_self _
  have hb1 : Nat.log p n < b :=
    lt_of_le_of_lt (Nat.log_mono_right (by omega : n ≤ 2 * n)) hb2
  rw [multiplicity_factorial hb2, multiplicity_factorial hb1] at hval_eq
  have hterm_le : ∀ i ∈ Finset.Ico 1 b, 2 * (n / p ^ i) ≤ (2 * n) / p ^ i := by
    intro i _
    have hpi : 0 < p ^ i := pow_pos hp.pos i
    rw [Nat.le_div_iff_mul_le hpi]
    have h := Nat.div_mul_le_self n (p ^ i)
    linarith
  have h1_mem : 1 ∈ Finset.Ico 1 b := by
    rw [Finset.mem_Ico]
    refine ⟨le_refl 1, ?_⟩
    have hpos : 0 < 2 * n / p := by
      rcases hodd with ⟨q, hq⟩; omega
    have hple : p ≤ 2 * n := by
      by_contra hlt
      push Not at hlt
      rw [Nat.div_eq_of_lt hlt] at hpos
      omega
    have : 1 ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp.one_lt (by simpa using hple)
    omega
  have hterm1 : 2 * (n / p ^ 1) + 1 ≤ (2 * n) / p ^ 1 := by
    rw [pow_one]
    rcases hodd with ⟨q, hq⟩
    have hdiv_n : n / p = q := by
      have h1 : (2 * q + 1) * p ≤ 2 * n := by
        rw [← hq]; exact Nat.div_mul_le_self (2 * n) p
      have h2 : 2 * n < (2 * q + 2) * p := by
        have := Nat.lt_mul_div_succ (2 * n) hp.pos
        rw [hq] at this
        linarith
      exact Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
    omega
  have hsum_lt : 2 * ∑ i ∈ Finset.Ico 1 b, n / p ^ i + 1 ≤
      ∑ i ∈ Finset.Ico 1 b, (2 * n) / p ^ i := by
    rw [Finset.mul_sum]
    rw [← Finset.add_sum_erase _ _ h1_mem, ← Finset.add_sum_erase _ _ h1_mem]
    have hrest : ∑ i ∈ (Finset.Ico 1 b).erase 1, 2 * (n / p ^ i) ≤
        ∑ i ∈ (Finset.Ico 1 b).erase 1, (2 * n) / p ^ i :=
      Finset.sum_le_sum fun i hi => hterm_le i (Finset.mem_of_mem_erase hi)
    omega
  have hval_pos : 1 ≤ multiplicity p (Nat.choose (2 * n) n) := by omega
  have hp_dvd : p ^ 1 ∣ Nat.choose (2 * n) n :=
    (multiplicity_dvd_iff_le hch_ne).mpr hval_pos
  simpa using hp_dvd

theorem odd_band_bound (n : ℕ) : oddBand n ≤ 2*(n : ℝ)*Real.log 2 := by
  unfold oddBand
  set S := (Finset.range (2 * n + 1)).filter (fun p => p.Prime ∧ Odd (2 * n / p))
  have hprod_dvd : (∏ p ∈ S, p) ∣ Nat.choose (2 * n) n := by
    refine Finset.prod_primes_dvd (Nat.choose (2 * n) n) ?_ ?_
    · intro p hp
      exact (Finset.mem_filter.mp hp).2.1.prime
    · intro p hp
      exact prime_dvd_centralBinom_of_odd_div
        (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2
  have hprod_pos : 0 < ∏ p ∈ S, p :=
    Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.1.pos
  have hch_pos : 0 < Nat.choose (2 * n) n := Nat.choose_pos (by omega)
  have hch_le : Nat.choose (2 * n) n ≤ 4 ^ n := by
    simpa [Nat.centralBinom] using Nat.centralBinom_le_four_pow n
  have hprod_le : (∏ p ∈ S, p) ≤ 4 ^ n :=
    (Nat.le_of_dvd hch_pos hprod_dvd).trans hch_le
  have hsum_eq : ∑ p ∈ S, Real.log (p : ℝ) = Real.log ((∏ p ∈ S, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.1.ne_zero
  rw [hsum_eq]
  calc Real.log ((∏ p ∈ S, p : ℕ) : ℝ)
      ≤ Real.log ((4 ^ n : ℕ) : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hprod_pos) (by exact_mod_cast hprod_le)
    _ = Real.log ((2 : ℝ) ^ (2 * n)) := by
        push_cast
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    _ = 2 * (n : ℝ) * Real.log 2 := by
        rw [Real.log_pow]
        push_cast
        ring

/-! ### 6. Final denominator asymptotic bound -/

theorem denominator_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Real.log (e n) ≤ (4*cstar + 4*Real.log 2 + ε)*n := by
  have hpsi := psi_upper (ε / 8) (by positivity)
  rw [Filter.eventually_atTop] at hpsi
  obtain ⟨X, hX⟩ := hpsi
  set N₁ : ℕ := Nat.ceil (max 1 X) + 1
  set N₂ : ℕ := Nat.ceil ((2 * (cstar + ε / 8) + 8 * Real.log 2 + 8) / (ε / 8)) + 1
  set N₃ : ℕ := Nat.ceil ((96 / (ε / 4)) ^ 4) + 1
  set N₄ : ℕ := Nat.ceil ((32 / (ε / 8)) ^ 4) + 1
  rw [Filter.eventually_atTop]
  refine ⟨max N₁ (max N₂ (max N₃ N₄)), fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by
    have : N₁ ≤ n := le_trans (le_max_left _ _) hn
    omega
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have h2n1_ge_X : X ≤ (2 * (n : ℝ) + 1) := by
    have h1 : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
    have h2 : max 1 X ≤ (Nat.ceil (max 1 X) : ℝ) := Nat.le_ceil _
    have h3 : X ≤ max 1 X := le_max_right _ _
    have h4 : (Nat.ceil (max 1 X) : ℝ) ≤ (N₁ : ℝ) := by
      unfold N₁; push_cast; linarith
    linarith
  have hden := denominator_log_bound n hn1
  have htheta : Chebyshev.theta (2 * (n : ℝ) + 1) ≤ (cstar + ε / 8) * (2 * (n : ℝ) + 1) :=
    (Chebyshev.theta_le_psi _).trans (hX _ h2n1_ge_X)
  have hodd := odd_band_bound n
  have hell_le : ((ell n : ℝ)) * Real.log 2 ≤ Real.log (4 * (n : ℝ) + 1) + Real.log 2 := by
    unfold ell
    push_cast
    have hpow : (2 : ℝ) ^ Nat.log 2 (4 * n + 1) ≤ (4 * n + 1 : ℕ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : 4 * n + 1 ≠ 0)
    have hlog_le : (Nat.log 2 (4 * n + 1) : ℝ) * Real.log 2 ≤ Real.log (4 * (n : ℝ) + 1) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by push_cast at hpow; exact hpow)
    linarith
  have hlog4n1 : Real.log (4 * (n : ℝ) + 1) ≤ 4 * (4 * (n : ℝ) + 1) ^ ((1 : ℝ) / 4) := by
    have hpos : (0 : ℝ) < 4 * (n : ℝ) + 1 := by positivity
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos ((1 : ℝ) / 4))
    rw [Real.log_rpow hpos] at h1
    linarith
  have h4n1_le : (4 * (n : ℝ) + 1) ^ ((1 : ℝ) / 4) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
    calc (4 * (n : ℝ) + 1) ^ ((1 : ℝ) / 4)
        ≤ (16 * (n : ℝ)) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ = (16 : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ = 2 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
          congr 1
          rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
  have hsmall_odd : 4 * Real.sqrt (6 * (n : ℝ) + 3) * Real.log (4 * (n : ℝ) + 1) ≤
      (ε / 4) * (n : ℝ) := by
    have h6n3 : Real.sqrt (6 * (n : ℝ) + 3) ≤ 3 * Real.sqrt (n : ℝ) := by
      rw [show (3 : ℝ) * Real.sqrt (n : ℝ) = Real.sqrt (9 * (n : ℝ)) by
        rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have hprod_le : 4 * Real.sqrt (6 * (n : ℝ) + 3) * Real.log (4 * (n : ℝ) + 1) ≤
        96 * ((n : ℝ) ^ ((3 : ℝ) / 4)) := by
      have h1 : 4 * Real.sqrt (6 * (n : ℝ) + 3) * Real.log (4 * (n : ℝ) + 1) ≤
          4 * (3 * Real.sqrt (n : ℝ)) * (4 * (2 * (n : ℝ) ^ ((1 : ℝ) / 4))) := by
        have hlog_nn : 0 ≤ Real.log (4 * (n : ℝ) + 1) := Real.log_nonneg (by linarith)
        gcongr
        exact hlog4n1.trans (mul_le_mul_of_nonneg_left h4n1_le (by norm_num))
      have hpow34 : Real.sqrt (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 4) = (n : ℝ) ^ ((3 : ℝ) / 4) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]
        norm_num
      linarith
    have hN3_le : (96 / (ε / 4)) ^ 4 ≤ (n : ℝ) := by
      have h1 : (N₃ : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (le_max_left N₃ N₄)
          (le_trans (le_max_right N₂ _) (le_trans (le_max_right N₁ _) hn))
      have h2 : (96 / (ε / 4)) ^ 4 ≤ (Nat.ceil ((96 / (ε / 4)) ^ 4) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil ((96 / (ε / 4)) ^ 4) : ℝ) ≤ (N₃ : ℝ) := by unfold N₃; push_cast; linarith
      linarith
    have h96 : 96 / (ε / 4) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
      calc 96 / (ε / 4) = ((96 / (ε / 4)) ^ 4) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow (by positivity) hN3_le (by norm_num)
    have h96_mul : 96 ≤ (ε / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < ε / 4)).mp h96
      linarith
    have hpow_add : (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 4) = (n : ℝ) := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    calc 4 * Real.sqrt (6 * (n : ℝ) + 3) * Real.log (4 * (n : ℝ) + 1)
        ≤ 96 * (n : ℝ) ^ ((3 : ℝ) / 4) := hprod_le
      _ ≤ ((ε / 4) * (n : ℝ) ^ ((1 : ℝ) / 4)) * (n : ℝ) ^ ((3 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right h96_mul (by positivity)
      _ = (ε / 4) * (n : ℝ) := by rw [mul_assoc, hpow_add]
  have hlog_small : 4 * Real.log (4 * (n : ℝ) + 1) ≤ (ε / 8) * (n : ℝ) := by
    have h32 : 4 * Real.log (4 * (n : ℝ) + 1) ≤ 32 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
      have := hlog4n1.trans (mul_le_mul_of_nonneg_left h4n1_le (by norm_num))
      linarith
    have hN4_le : (32 / (ε / 8)) ^ 4 ≤ (n : ℝ) := by
      have h1 : (N₄ : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (le_max_right N₃ N₄)
          (le_trans (le_max_right N₂ _) (le_trans (le_max_right N₁ _) hn))
      have h2 : (32 / (ε / 8)) ^ 4 ≤ (Nat.ceil ((32 / (ε / 8)) ^ 4) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil ((32 / (ε / 8)) ^ 4) : ℝ) ≤ (N₄ : ℝ) := by unfold N₄; push_cast; linarith
      linarith
    have h32_le : 32 / (ε / 8) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
      calc 32 / (ε / 8) = ((32 / (ε / 8)) ^ 4) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow (by positivity) hN4_le (by norm_num)
    have h32_mul : 32 ≤ (ε / 8) * (n : ℝ) ^ ((1 : ℝ) / 4) := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < ε / 8)).mp h32_le
      linarith
    have hpow_le : (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (n : ℝ) := by
      rw [← Real.rpow_add (by positivity)]
      calc (n : ℝ) ^ ((1 : ℝ) / 4 + 1 / 4) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
        _ = (n : ℝ) := Real.rpow_one _
    calc 4 * Real.log (4 * (n : ℝ) + 1) ≤ 32 * (n : ℝ) ^ ((1 : ℝ) / 4) := h32
      _ ≤ ((ε / 8) * (n : ℝ) ^ ((1 : ℝ) / 4)) * (n : ℝ) ^ ((1 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right h32_mul (by positivity)
      _ ≤ (ε / 8) * (n : ℝ) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
  have hconst_small : 2 * (cstar + ε / 8) + 8 * Real.log 2 ≤ (ε / 8) * (n : ℝ) := by
    have h1 : (N₂ : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (le_max_left N₂ _) (le_trans (le_max_right N₁ _) hn)
    have h2 : (2 * (cstar + ε / 8) + 8 * Real.log 2 + 8) / (ε / 8) ≤ (N₂ : ℝ) := by
      have ha := Nat.le_ceil ((2 * (cstar + ε / 8) + 8 * Real.log 2 + 8) / (ε / 8))
      unfold N₂; push_cast; linarith
    have h3 := (div_le_iff₀ (by positivity : (0 : ℝ) < ε / 8)).mp (h2.trans h1)
    linarith
  linarith

/-! ### 7. Kernel-checked integer certificate and η_* < 0 -/

/-- M2 must replace this M0 hole by a kernel-checked proof. -/
theorem exponent_integer_certificate :
    (3:ℕ)^570 * 5^60 * 23^231 * 11^462 < 2^448 * 7^1155 := by
  set_option exponentiation.threshold 2000 in
  norm_num

lemma log_cert_helper {a b c d e f : ℕ}
    (h : 3 ^ a * 5 ^ b * 23 ^ c * 11 ^ d < 2 ^ e * 7 ^ f) :
    (a : ℝ) * Real.log 3 + (b : ℝ) * Real.log 5 + (c : ℝ) * Real.log 23 +
    (d : ℝ) * Real.log 11 < (e : ℝ) * Real.log 2 + (f : ℝ) * Real.log 7 := by
  have hR : ((3 : ℝ) ^ a * (5 : ℝ) ^ b * (23 : ℝ) ^ c * (11 : ℝ) ^ d) <
      (2 : ℝ) ^ e * (7 : ℝ) ^ f := by
    have := (Nat.cast_lt (α := ℝ)).mpr h
    push_cast at this
    exact this
  have hposL : (0 : ℝ) < (3 : ℝ) ^ a * (5 : ℝ) ^ b * (23 : ℝ) ^ c * (11 : ℝ) ^ d := by positivity
  have hlt := Real.log_lt_log hposL hR
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlt
  exact hlt

theorem eta_negative : eta < 0 := by
  have hlog_lt := log_cert_helper exponent_integer_certificate
  norm_num at hlog_lt
  have h30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  have h33 : Real.log 33 = Real.log 3 + Real.log 11 := by
    rw [show (33 : ℝ) = 3 * 11 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h49 : Real.log 49 = 2 * Real.log 7 := by
    rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have h77 : 77 * eta =
      (570 * Real.log 3 + 60 * Real.log 5 + 231 * Real.log 23 + 462 * Real.log 11) -
      (448 * Real.log 2 + 1155 * Real.log 7) := by
    simp only [eta, cstar, chebA, bstar, phistar,
      Real.log_div (by norm_num : (23 : ℝ) ≠ 0) (by norm_num : (7 : ℝ) ≠ 0),
      Real.log_div (by norm_num : (33 : ℝ) ≠ 0) (by norm_num : (49 : ℝ) ≠ 0),
      h30, h33, h49, h16]
    ring
  linarith

end CentralBinomial

module

public import CentralBinomialLean.Nonzero
public import CentralBinomialLean.ArithOdd
@[expose] public section

noncomputable section
open scoped BigOperators
open Polynomial Filter MeasureTheory
namespace CentralBinomial

theorem two_denominator (n : ℕ) (hn : 1 ≤ n) :
    padicValNat 2 (e n) ≤ 4 + 4*ell n := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hds (m : ℕ) (hm : m ≤ 4*n+1) : digitSum m ≤ ell n :=
    (digitSum_le_bound (ell n) m (hm.trans_lt (Nat.lt_pow_succ_log_self (by decide) _))).1
  have hM (j : ℕ) (hj : j ≤ 2*n) :
      -((2+2*ell n : ℕ) : ℤ) ≤ padicValRat 2 ((M n).coeff j * t^j) := by
    push_cast
    rw [minor_closed n j hn hj, (val_two_dClosed_scaled n j hj).2, padicValRat.of_nat]
    have hd := hds (2*n) (by omega)
    omega
  have hG (m : ℕ) (hm : m ≤ 2*n) :
      -((2+2*ell n : ℕ) : ℤ) ≤ padicValRat 2 (g m * t^m) := by
    push_cast
    rw [val_two_g]
    have hd := hds m (by omega)
    omega
  have hme := valuation_eval_lower 2 (2*n) (M n) t (minor_degree n) _ hM
  have hwe := valuation_eval_lower 2 (2*n) (W n) t (W_degree n hn) (4+4*ell n)
    (fun k hk => by
      rw [show 4+4*ell n = (2+2*ell n)+(2+2*ell n) by omega]
      exact W_scaled_valuation_lower 2 n k hn hk _ _ hM hG)
  have hcoeff : padicValRat 2 (15/4 : ℚ) = -2 := by
    rw [show (15/4 : ℚ) = ((15 : ℕ) : ℚ)/4 by norm_num,
      padicValRat.div (by norm_num) (by norm_num), val_two_of_odd_nat _ (by decide),
      val_two_four]
    rfl
  apply common_denominator_of_evaluations 2 n Nat.prime_two _ hwe
  · by_cases hm : (M n).eval t = 0
    · rw [hm, mul_zero, padicValRat.zero]
      omega
    rw [padicValRat.mul (by norm_num) hm, val_two_four]
    push_cast at hme ⊢
    omega
  · by_cases hm : (M n).eval t = 0
    · rw [hm, mul_zero, padicValRat.zero]
      omega
    rw [padicValRat.mul (by norm_num) hm, hcoeff]
    push_cast at hme ⊢
    omega

theorem denominator_log_bound (n : ℕ) (hn : 1 ≤ n) :
    Real.log (e n) ≤ (4+4*(ell n : ℝ))*Real.log 2 +
      4*Real.sqrt (6*n+3)*Real.log (4*n+1) +
      2*Chebyshev.theta (2*n+1) + 2*oddBand n := by
  let S := Nat.primesLE (2*n+1)
  let x : ℝ := Real.sqrt (6*n+3)
  let D : ℝ := 4*Real.log (4*n+1)
  let b2 : ℝ := (4+4*(ell n : ℝ))*Real.log 2
  let f2 (p : ℕ) : ℝ := if p = 2 then b2 else 0
  let fs (p : ℕ) : ℝ := if (p : ℝ) ≤ x then D else 0
  let fo (p : ℕ) : ℝ := if Odd (2*n/p) then Real.log p else 0
  have hlogp (p : ℕ) (hp : p.Prime) : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hp.one_le)
  have hD : 0 ≤ D := by
    dsimp [D]
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hsupport : (e n).factorization.support ⊆ S := by
    intro p hm
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (by simpa only [Nat.support_factorization] using hm)
    refine Nat.mem_primesLE.mpr ⟨?_,hp⟩
    by_contra! hl
    have hz := denominator_prime_support n p hn hp hl
    rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp] at hz
    exact (Finsupp.mem_support_iff.mp hm) hz
  have hsum : Real.log (e n) =
      ∑ p ∈ S, ((e n).factorization p : ℝ)*Real.log p := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
    apply Finset.sum_subset hsupport
    intro p _ hp
    rw [Finsupp.notMem_support_iff.mp hp, Nat.cast_zero, zero_mul]
  have log_log (p m : ℕ) (hp : p.Prime) (hm : 0 < m) :
      (Nat.log p m : ℝ) * Real.log p ≤ Real.log m := by
    rw [← Real.log_pow]
    refine Real.log_le_log (pow_pos (by exact_mod_cast hp.pos) _) ?_
    exact_mod_cast Nat.pow_log_le_self p hm.ne'
  have hprime (p : ℕ) (hpS : p ∈ S) :
      ((e n).factorization p : ℝ)*Real.log p ≤
        f2 p + fs p + 2*Real.log p + 2*fo p := by
    obtain ⟨hupper,hp⟩ := Nat.mem_primesLE.mp hpS
    have hp0 := hlogp p hp
    have hfs : 0 ≤ fs p := by dsimp [fs]; split <;> first | assumption | exact le_rfl
    have hfo : 0 ≤ fo p := by dsimp [fo]; split <;> first | assumption | exact le_rfl
    have hpval : ∀ b : ℕ, padicValNat p (e n) ≤ b →
        ((e n).factorization p : ℝ)*Real.log p ≤ (b : ℝ)*Real.log p := by
      intro b hb
      rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp] at hb
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hp0
    by_cases h2 : p = 2
    · subst p
      have ht := hpval _ (two_denominator n hn)
      push_cast at ht
      simp only [f2, if_true]
      change _ ≤ b2 at ht
      norm_num only [Nat.cast_ofNat] at hp0 ⊢
      linarith only [ht, hp0, hfs, hfo]
    have hf2 : f2 p = 0 := if_neg h2
    by_cases hsmall : p^2 ≤ 6*n+3
    · have hsqrt : (p : ℝ) ≤ x := by
        dsimp [x]
        apply (Real.le_sqrt (by positivity) (by positivity)).mpr
        exact_mod_cast hsmall
      have hfs' : fs p = D := if_pos hsqrt
      have h := hpval _ (small_odd_denominator n p hn hp h2)
      have h1 := log_log p (2*n) hp (by omega)
      have h2log := log_log p (4*n+1) hp (by omega)
      have hm : Real.log (2*n) ≤ Real.log (4*n+1) :=
        Real.log_le_log (by positivity) (by linarith)
      push_cast at h h1 h2log
      dsimp [D] at hfs'
      rw [hf2, hfs']
      nlinarith
    · have hlarge := hpval _ (large_prime_denominator n p hn hp h2 (by omega) hupper)
      have ho : (((2*n/p)%2 : ℕ) : ℝ)*Real.log p = fo p := by
        by_cases hp' : Odd (2*n/p)
        · have hm : (2*n/p)%2 = 1 := Nat.odd_iff.mp hp'
          simp [fo, hp', hm]
        · have hm : (2*n/p)%2 = 0 := by
            rw [Nat.odd_iff] at hp'
            omega
          simp [fo, hp', hm]
      push_cast at hlarge
      rw [hf2]
      linarith only [hlarge, hfs, ho]
  have htwo : (∑ p ∈ S, f2 p) = b2 := by
    have hmem : 2 ∈ S := Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_two⟩
    simp [f2, hmem]
  have hsmallSum : (∑ p ∈ S, fs p) ≤ x*D := by
    rw [show (∑ p ∈ S, fs p) = ∑ p ∈ S.filter (fun p : ℕ => (p : ℝ) ≤ x), D from
      (Finset.sum_filter _ _).symm]
    simp only [Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ hD
    have hsubset : S.filter (fun p : ℕ => (p : ℝ) ≤ x) ⊆ Finset.Icc 1 ⌊x⌋₊ := by
      intro p hp
      obtain ⟨hpS,hpx⟩ := Finset.mem_filter.mp hp
      have hp' := Nat.prime_of_mem_primesLE hpS
      exact Finset.mem_Icc.mpr ⟨hp'.one_le, (Nat.le_floor_iff' hp'.ne_zero).mpr hpx⟩
    have hc := Finset.card_le_card hsubset
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at hc
    exact (by exact_mod_cast hc : ((S.filter (fun p : ℕ => (p : ℝ) ≤ x)).card : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans
      (Nat.floor_le (Real.sqrt_nonneg _))
  have htheta : (∑ p ∈ S, Real.log p) = Chebyshev.theta (2*n+1) := by
    symm
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      Chebyshev.theta_eq_sum_primesLE_log (2*n+1)
  have hodd : (∑ p ∈ S, fo p) = oddBand n := by
    rw [show (∑ p ∈ S, fo p) = ∑ p ∈ S.filter (fun p : ℕ => Odd (2*n/p)), Real.log p
      from (Finset.sum_filter _ _).symm]
    unfold S oddBand
    rw [Nat.primesLE_eq_filter_range, Finset.filter_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hp, hpr, ho⟩
      have hlt : p < 2*n+1 := by
        by_contra! hl
        have hz := Nat.div_eq_of_lt (show 2*n < p by omega)
        simp [hz] at ho
      exact ⟨hlt,hpr,ho⟩
    · rintro ⟨hp,hpr,ho⟩
      exact ⟨by omega,hpr,ho⟩
  rw [hsum]
  calc
    _ ≤ ∑ p ∈ S, (f2 p + fs p + 2*Real.log p + 2*fo p) :=
      Finset.sum_le_sum (fun p hp => hprime p hp)
    _ = b2 + (∑ p ∈ S, fs p) + 2*Chebyshev.theta (2*n+1) + 2*oddBand n := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, htwo, htheta, hodd]
    _ ≤ _ := by
      dsimp [b2, x, D] at hsmallSum ⊢
      linarith

theorem integral_linear_form (n : ℕ) :
    ∃ u v : ℤ, (e n : ℚ)*U n = u ∧ (e n : ℚ)*Vstar n = v := by
  obtain ⟨u,hu⟩ := integer_multiple_of_den_dvd (U n) (e n) (Nat.dvd_lcm_left _ _)
  obtain ⟨v,hv⟩ := integer_multiple_of_den_dvd (Vstar n) (e n) (Nat.dvd_lcm_right _ _)
  exact ⟨u,v,hu,hv⟩

end CentralBinomial

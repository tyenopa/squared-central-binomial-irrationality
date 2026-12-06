module

public import CentralBinomialLean.Minor
public import CentralBinomialLean.ValuationSums
@[expose] public section

noncomputable section
open scoped BigOperators
open Polynomial Filter MeasureTheory
namespace CentralBinomial

theorem denominator_of_rat_valuation (p : ℕ) (hp : p.Prime) (q : ℚ) (b : ℕ)
    (h : -(b : ℤ) ≤ padicValRat p q) : padicValNat p q.den ≤ b := by
  rcases Rat.num_or_den_zero_padicVal q hp with hnum | hden
  · rw [padicValRat_def, hnum] at h
    rw [Nat.padicValNat_def]
    omega
  · rw [Nat.padicValNat_def]
    simp [hden]

theorem common_denominator_of_rat_valuation (p n : ℕ) (hp : p.Prime) (b : ℕ)
    (hu : -(b : ℤ) ≤ padicValRat p (U n))
    (hv : -(b : ℤ) ≤ padicValRat p (Vstar n)) : padicValNat p (e n) ≤ b := by
  rw [Nat.padicValNat_def, e]
  rw [← Nat.factorization_def _ hp, Nat.factorization_lcm (Rat.den_nz _) (Rat.den_nz _)]
  change max _ _ ≤ _
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
  simpa only [Nat.padicValNat_def] using max_le (denominator_of_rat_valuation p hp _ b hu)
    (denominator_of_rat_valuation p hp _ b hv)

theorem valuation_eval_lower (p N : ℕ) [Fact p.Prime] (q : Polynomial ℚ) (z : ℚ)
    (hd : q.natDegree ≤ N) (b : ℕ)
    (h : ∀ k ≤ N, -(b : ℤ) ≤ padicValRat p (q.coeff k * z^k)) :
    -(b : ℤ) ≤ padicValRat p (q.eval z) := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd) z]
  by_cases hz : ∑ j ∈ Finset.range (N+1), q.coeff j * z^j = 0
  · rw [hz, padicValRat.zero]
    omega
  exact sum_valuation_lower p _ _ _ (fun k hk _ => h k
    (Nat.le_of_lt_succ (Finset.mem_range.mp hk))) hz

theorem W_scaled_valuation_lower (p n k : ℕ) [Fact p.Prime] (hn : 1 ≤ n)
    (hk : k ≤ 2*n) (bM bG : ℕ)
    (hM : ∀ j ≤ 2*n, -(bM : ℤ) ≤ padicValRat p ((M n).coeff j * t^j))
    (hG : ∀ j ≤ 2*n, -(bG : ℤ) ≤ padicValRat p (g j * t^j)) :
    -((bM+bG : ℕ) : ℤ) ≤ padicValRat p ((W n).coeff k * t^k) := by
  rw [W_scaled_coeff n k hn hk, padicValRat.neg]
  by_cases hz : ∑ j ∈ Finset.range (k+1),
      ((M n).coeff j * t^j) * (g (k-j) * t^(k-j)) = 0
  · rw [hz, padicValRat.zero]
    omega
  apply sum_valuation_lower p _ _ _ _ hz
  intro j hj hj0
  rw [padicValRat.mul (left_ne_zero_of_mul hj0) (right_ne_zero_of_mul hj0)]
  have hjk := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have h₁ := hM j (hjk.trans hk)
  have h₂ := hG (k-j) ((Nat.sub_le ..).trans hk)
  omega

theorem common_denominator_of_evaluations (p n : ℕ) (hp : p.Prime) (b : ℕ)
    (hW : -(b : ℤ) ≤ padicValRat p ((W n).eval t))
    (h4 : -(b : ℤ) ≤ padicValRat p (4*(M n).eval t))
    (h15 : -(b : ℤ) ≤ padicValRat p (15/4*(M n).eval t)) :
    padicValNat p (e n) ≤ b := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨hu,hv⟩ := U_Vstar_identity n
  rw [← hv] at h15
  refine common_denominator_of_rat_valuation p n hp b ?_ h15
  rw [hu]
  by_cases hz : (W n).eval t - 4*(M n).eval t = 0
  · rw [hz, padicValRat.zero]
    omega
  rw [sub_eq_add_neg] at hz ⊢
  exact (le_min hW (by simpa only [padicValRat.neg] using h4)).trans
    (padicValRat.min_le_padicValRat_add hz)

end CentralBinomial

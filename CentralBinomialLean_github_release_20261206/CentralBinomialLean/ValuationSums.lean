module

public import CentralBinomialLean.BasicAlgebra

@[expose] public section
noncomputable section
open scoped BigOperators
namespace CentralBinomial

/-- Zero summands and a zero total require separate treatment with padicValRat. -/
theorem sum_valuation_lower {ι : Type*} (p : ℕ) [Fact p.Prime] (s : Finset ι)
    (f : ι → ℚ) (b : ℤ) (h : ∀ i ∈ s, f i ≠ 0 → b ≤ padicValRat p (f i))
    (hs : ∑ i ∈ s, f i ≠ 0) : b ≤ padicValRat p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert i s hi ih =>
    have htail := ih (fun k hk => h k (Finset.mem_insert_of_mem hk))
    rw [Finset.sum_insert hi] at hs ⊢
    by_cases hzero : f i = 0
    · simp only [hzero, zero_add] at hs ⊢
      exact htail hs
    by_cases ht : ∑ k ∈ s, f k = 0
    · simpa only [ht, add_zero] using h i (Finset.mem_insert_self i s) hzero
    exact (le_min (h i (Finset.mem_insert_self i s) hzero) (htail ht)).trans
      (padicValRat.min_le_padicValRat_add hs)

/-- A unique strict minimum forces a nonzero total with exactly that valuation. -/
theorem sum_valuation_unique_min {ι : Type*} (p : ℕ) [Fact p.Prime] (s : Finset ι)
    (f : ι → ℚ) (i : ι) (hi : i ∈ s) (hf : f i ≠ 0)
    (hmin : ∀ j ∈ s, j ≠ i → f j ≠ 0 → padicValRat p (f i) < padicValRat p (f j)) :
    (∑ j ∈ s, f j) ≠ 0 ∧ padicValRat p (∑ j ∈ s, f j) = padicValRat p (f i) := by
  classical
  rw [← Finset.add_sum_erase _ _ hi]
  by_cases ht : (∑ j ∈ s.erase i, f j) = 0
  · simpa only [ht, add_zero] using And.intro hf (rfl : padicValRat p (f i) = _)
  have hlt : padicValRat p (f i) < padicValRat p (∑ j ∈ s.erase i, f j) := by
    apply lt_of_lt_of_le (lt_add_one (padicValRat p (f i)))
    apply sum_valuation_lower p _ f _ _ ht
    intro j hj hj0
    exact Int.add_one_le_iff.mpr (hmin j (Finset.mem_of_mem_erase hj)
      (Finset.ne_of_mem_erase hj) hj0)
  have hne : f i + (∑ j ∈ s.erase i, f j) ≠ 0 := by
    intro hz
    have he := eq_neg_of_add_eq_zero_left hz
    rw [he, padicValRat.neg] at hlt
    exact (lt_irrefl _) hlt
  exact ⟨hne, padicValRat.add_eq_of_lt hne hf ht hlt⟩

end CentralBinomial

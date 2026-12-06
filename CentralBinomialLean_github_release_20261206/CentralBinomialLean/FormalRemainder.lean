module

public import CentralBinomialLean.Construction
public import Mathlib.RingTheory.PowerSeries.Basic

@[expose] public section
noncomputable section
open scoped BigOperators
open Polynomial
namespace CentralBinomial

theorem coeff_finite_powers (d k : ℕ) (f : ℕ → ℚ) :
    (∑ j ∈ Finset.range (d+1), C (f j) * X^j).coeff k =
      if k ≤ d then f k else 0 := by
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k ≤ d
  · rw [if_pos hk, Finset.sum_eq_single k]
    · simp
    · intro j _ h
      simp [Ne.symm h]
    · intro h
      exact (h (Finset.mem_range.mpr (by omega))).elim
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro j hj
    have := Finset.mem_range.mp hj
    simp [show k ≠ j by omega]

/-- The auxiliary series in §2, represented by formal coefficients. -/
def formalR (n : ℕ) (i : Fin 2) : PowerSeries ℚ :=
    (A n i : PowerSeries ℚ) +
    (B n i : PowerSeries ℚ) * PowerSeries.mk a +
    (Cpoly n i : PowerSeries ℚ) * PowerSeries.mk (fun m => (m : ℚ)*a m)

theorem formalR_coeff (n k : ℕ) (i : Fin 2) :
    PowerSeries.coeff k (formalR n i) =
      (A n i).coeff k +
        ∑ j ∈ Finset.range (min k n+1), (b n i j + (k-j : ℕ)*c n i j)*a (k-j) := by
  simp only [formalR, map_add, Polynomial.coeff_coe, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, PowerSeries.coeff_mk,
    B, Cpoly, coeff_finite_powers, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  let f (j : ℕ) : ℚ := (if j ≤ n then b n i j else 0) * a (k-j) +
    (if j ≤ n then c n i j else 0) * ((k-j : ℕ)*a (k-j))
  trans ∑ j ∈ Finset.range (min k n+1), f j
  · symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j hjk hj
    simp only [Finset.mem_range, not_lt] at hj
    have hjn : ¬ j ≤ n := by
      have hk : j < k+1 := Finset.mem_range.mp hjk
      omega
    simp [f,hjn]
  · apply Finset.sum_congr rfl
    intro j hj
    have hjn : j ≤ n := by have := Finset.mem_range.mp hj; omega
    simp only [f, if_pos hjn]
    ring

theorem formalR_coeff_zero (n k : ℕ) (i : Fin 2) (hn : 1 ≤ n) (hk : k ≤ 3*n) :
    PowerSeries.coeff k (formalR n i) = 0 := by
  rw [formalR_coeff]
  simp only [A, coeff_finite_powers]
  by_cases h : k ≤ n
  · rw [if_pos h, min_eq_left h, neg_add_cancel]
  · rw [if_neg h, min_eq_right (by omega), zero_add]
    exact remainder_coeff_gap n k i hn (by omega) hk

/-- Multiplying by any formal series preserves the low-degree vanishing. -/
theorem formalR_mul_coeff_zero (n k : ℕ) (i : Fin 2) (hn : 1 ≤ n) (hk : k ≤ 3*n)
    (p : PowerSeries ℚ) : PowerSeries.coeff k (p * formalR n i) = 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_eq_zero
  intro j hj
  rw [formalR_coeff_zero n (k-j) i hn (by omega), mul_zero]

end CentralBinomial

module

public import CentralBinomialLean.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section

noncomputable section
open scoped BigOperators
open Polynomial
namespace CentralBinomial

/-- The coefficient polynomials are degree at most n, independently of interpolation. -/
theorem B_degree (n : ℕ) (i : Fin 2) : (B n i).natDegree ≤ n := by
  unfold B
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    ((Polynomial.natDegree_X_pow_le _).trans
      (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hj)))

theorem Cpoly_degree (n : ℕ) (i : Fin 2) : (Cpoly n i).natDegree ≤ n := by
  unfold Cpoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    ((Polynomial.natDegree_X_pow_le _).trans
      (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hj)))

theorem A_degree (n : ℕ) (i : Fin 2) : (A n i).natDegree ≤ n := by
  unfold A
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    ((Polynomial.natDegree_X_pow_le _).trans
      (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hj)))

theorem evalReal_rat (p : Polynomial ℚ) (x : ℚ) :
    evalReal p (x : ℝ) = ((p.eval x : ℚ) : ℝ) := by
  exact Polynomial.eval₂_hom (p := p) (f := Rat.castHom ℝ) x

/-- Clear a reduced denominator using an arbitrary multiple, not a specific numerator. -/
theorem integer_multiple_of_den_dvd (q : ℚ) (d : ℕ) (hd : q.den ∣ d) :
    ∃ z : ℤ, (d : ℚ)*q = z := by
  obtain ⟨k,hk⟩ := hd
  refine ⟨(k : ℤ)*q.num, ?_⟩
  have hq : (q.den : ℚ)*q = q.num := by
    have hn : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    have hh := (div_eq_iff hn).mp q.num_div_den
    simpa [mul_comm] using hh.symm
  rw [hk]
  push_cast
  calc
    (q.den : ℚ)*k*q = k*((q.den : ℚ)*q) := by ring
    _ = _ := by rw [hq]


/-- The prescribed numerator polynomials have the interpolation degree bound. -/
theorem P_degree (n : ℕ) : (P n).natDegree ≤ 2*n := by
  simp only [P, Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Nat.card_Icc]
  omega

theorem N_degree (n : ℕ) (i : Fin 2) : (N n i).natDegree ≤ 2*n+1 := by
  unfold N
  split_ifs
  · exact (P_degree n).trans (by omega)
  · apply Polynomial.natDegree_mul_le.trans
    rw [Polynomial.natDegree_X_sub_C]
    have h := P_degree n
    omega

theorem risingQ_pos (q : ℚ) (hq : 0 < q) (k : ℕ) : 0 < risingQ q k := by
  unfold risingQ
  apply Finset.prod_pos
  intro j hj
  exact add_pos_of_pos_of_nonneg hq (Nat.cast_nonneg j)

theorem a_pos (m : ℕ) : 0 < a m := by
  unfold a
  apply sq_pos_of_pos
  exact div_pos (by exact_mod_cast Nat.factorial_pos m)
    (risingQ_pos (3/2) (by norm_num) m)

end CentralBinomial

module

public import CentralBinomialLean.BasicAlgebra
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
noncomputable section
open scoped BigOperators
open Polynomial
namespace CentralBinomial

/-- The diagonal pivot never vanishes. The half-integer roots are separated
from the integer pivot, and the remaining integer roots lie to its right. -/
theorem V_eval_pivot_ne_zero (n j : ℕ) (hj : j ≤ n) :
    (V n j).eval ((j : ℚ)-1) ≠ 0 := by
  simp only [V, Polynomial.eval_mul, Polynomial.eval_prod,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C]
  apply mul_ne_zero
  · apply Finset.prod_ne_zero_iff.mpr
    intro k hk
    apply pow_ne_zero
    intro h
    have hq : 2*(j : ℚ)-1 = 2*(k : ℚ) := by linarith
    have hz : 2*(j : ℤ)-1 = 2*(k : ℤ) := by exact_mod_cast hq
    omega
  · apply Finset.prod_ne_zero_iff.mpr
    intro k hk
    apply pow_ne_zero
    intro h
    have hkj : j ≤ k := (Finset.mem_Ico.mp hk).1
    have hq : (j : ℚ) ≤ k := by exact_mod_cast hkj
    linarith

/-- Earlier columns have a double root at the current pivot. -/
theorem V_pivot_square_dvd (n j k : ℕ) (hkj : k < j) (hjn : j ≤ n) :
    (X - C ((j : ℚ)-1))^2 ∣ V n k := by
  have hmem : j-1 ∈ Finset.Ico k n := by
    rw [Finset.mem_Ico]
    omega
  have hf : (X-C ((j-1 : ℕ) : ℚ))^2 ∣
      ∏ r ∈ Finset.Ico k n, (X-C (r : ℚ))^2 :=
    Finset.dvd_prod_of_mem _ hmem
  have hcast : ((j-1 : ℕ) : ℚ) = (j : ℚ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ j)]
    norm_num
  rw [hcast] at hf
  exact dvd_mul_of_dvd_right hf _

/-- A square linear factor forces both the value and derivative to vanish. -/
theorem eval_derivative_zero_of_square_dvd (p : Polynomial ℚ) (x : ℚ)
    (h : (X-C x)^2 ∣ p) : p.eval x = 0 ∧ p.derivative.eval x = 0 := by
  obtain ⟨q,rfl⟩ := h
  constructor
  · simp
  · simp [Polynomial.derivative_mul, Polynomial.derivative_pow]

theorem V_earlier_pivot_vanish (n j k : ℕ) (hkj : k < j) (hjn : j ≤ n) :
    (V n k).eval ((j : ℚ)-1) = 0 ∧
      (V n k).derivative.eval ((j : ℚ)-1) = 0 :=
  eval_derivative_zero_of_square_dvd _ _ (V_pivot_square_dvd n j k hkj hjn)


/-- Triangular uniqueness: reverse induction on the pivot proves that
no nonzero coefficient pair represents the zero polynomial. -/
theorem repPoly_kernel (n : ℕ) (bc : Coeffs n) (hz : repPoly n bc = 0) : bc = 0 := by
  classical
  let F (k : Fin (n+1)) : Polynomial ℚ :=
    (C (bc.1 k) + (X-C (k.val : ℚ))*C (bc.2 k))*V n k
  have hall : ∀ d : ℕ, ∀ j : Fin (n+1), n-j.val = d → bc.1 j = 0 ∧ bc.2 j = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro j hd
      have hjn : j.val ≤ n := by omega
      have hup (k : Fin (n+1)) (hjk : j.val < k.val) : bc.1 k = 0 ∧ bc.2 k = 0 := by
        exact ih (n-k.val) (by have := k.isLt; omega) k rfl
      have hv (k : Fin (n+1)) (hkj : k ≠ j) :
          (F k).eval ((j.val : ℚ)-1) = 0 ∧
          (F k).derivative.eval ((j.val : ℚ)-1) = 0 := by
        by_cases hk : k.val < j.val
        · obtain ⟨hv,hdv⟩ := V_earlier_pivot_vanish n j.val k.val hk hjn
          constructor <;> simp [F, Polynomial.derivative_mul, hv, hdv]
        · have hne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
          obtain ⟨hb,hc⟩ := hup k (by omega)
          simp [F, hb, hc]
      have hvalue : (F j).eval ((j.val : ℚ)-1) = 0 := by
        calc
          _ = (repPoly n bc).eval ((j.val : ℚ)-1) := by
            simp only [repPoly, Polynomial.eval_finsetSum]
            symm
            apply Finset.sum_eq_single j
            · intro k hk hkj
              exact (hv k hkj).1
            · simp
          _ = 0 := by rw [hz]; simp
      have hderiv : (F j).derivative.eval ((j.val : ℚ)-1) = 0 := by
        calc
          _ = (repPoly n bc).derivative.eval ((j.val : ℚ)-1) := by
            simp only [repPoly, Polynomial.derivative_sum, Polynomial.eval_finsetSum]
            symm
            apply Finset.sum_eq_single j
            · intro k hk hkj
              exact (hv k hkj).2
            · simp
          _ = 0 := by rw [hz]; simp
      have hpivot := V_eval_pivot_ne_zero n j.val hjn
      have hprod : (bc.1 j-bc.2 j)*(V n j.val).eval ((j.val : ℚ)-1) = 0 := by
        convert hvalue using 1 <;>
          simp only [F, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C] <;> ring
      have hbc : bc.1 j = bc.2 j := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hpivot)
      have hcprod : bc.2 j*(V n j.val).eval ((j.val : ℚ)-1) = 0 := by
        calc
          _ = (F j).derivative.eval ((j.val : ℚ)-1) := by
            simp only [F, Polynomial.derivative_mul, Polynomial.derivative_add,
              Polynomial.derivative_sub, Polynomial.derivative_C, Polynomial.derivative_X,
              Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
              Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_zero,
              Polynomial.eval_X]
            rw [hbc]
            ring
          _ = 0 := hderiv
      have hc := (mul_eq_zero.mp hcprod).resolve_right hpivot
      exact ⟨hbc.trans hc,hc⟩
  apply Prod.ext
  · funext j
    exact (hall (n-j.val) j rfl).1
  · funext j
    exact (hall (n-j.val) j rfl).2


/-- Every interpolation column has degree at most 2n. -/
theorem V_degree (n j : ℕ) (hj : j ≤ n) : (V n j).natDegree ≤ 2*n := by
  have hh : (∏ k ∈ Finset.range j,
      (X+C (1/2 : ℚ)-C (k : ℚ))^2).natDegree ≤ 2*j := by
    apply (Polynomial.natDegree_prod_le _ _).trans
    calc
      _ ≤ ∑ k ∈ Finset.range j, 2 := by
        apply Finset.sum_le_sum
        intro k hk
        have heq : (X+C (1/2 : ℚ)-C (k : ℚ) : Polynomial ℚ) = X-C ((k : ℚ)-1/2) := by
          simp only [map_sub]
          ring
        rw [heq, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
      _ = 2*j := by simp [Nat.mul_comm]
  have hi : (∏ k ∈ Finset.Ico j n, (X-C (k : ℚ))^2).natDegree ≤ 2*(n-j) := by
    apply (Polynomial.natDegree_prod_le _ _).trans
    calc
      _ ≤ ∑ k ∈ Finset.Ico j n, 2 := by
        apply Finset.sum_le_sum
        intro k hk
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
      _ = 2*(n-j) := by simp [Nat.mul_comm]
  unfold V
  exact (Polynomial.natDegree_mul_le).trans (by omega)

theorem repPoly_degree (n : ℕ) (bc : Coeffs n) : (repPoly n bc).natDegree ≤ 2*n+1 := by
  unfold repPoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  have hf : (C (bc.1 j)+(X-C (j.val : ℚ))*C (bc.2 j)).natDegree ≤ 1 := by
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · simp
    · apply (Polynomial.natDegree_mul_le).trans
      simp only [Polynomial.natDegree_X_sub_C, Polynomial.natDegree_C]
      omega
  have hv := V_degree n j.val (by have := j.isLt; omega)
  exact (Polynomial.natDegree_mul_le).trans (by omega)

/-- The representation is linear in the two coefficient vectors. -/
def repLinear (n : ℕ) : Coeffs n →ₗ[ℚ] Polynomial ℚ where
  toFun := repPoly n
  map_add' u v := by
    change (∑ j : Fin (n+1), (C (u.1 j+v.1 j)+(X-C (j.val : ℚ))*C (u.2 j+v.2 j))*V n j) = _
    simp only [repPoly]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [map_add]
    ring
  map_smul' a u := by
    change (∑ j : Fin (n+1), (C (a*u.1 j)+(X-C (j.val : ℚ))*C (a*u.2 j))*V n j) = a • _
    simp only [repPoly]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Polynomial.smul_eq_C_mul, map_mul]
    ring

def repBounded (n : ℕ) : Coeffs n →ₗ[ℚ] Polynomial.degreeLT ℚ (2*n+2) :=
  (repLinear n).codRestrict _ (fun bc => by
    apply Polynomial.mem_degreeLT.mpr
    by_cases h0 : repLinear n bc = 0
    · rw [h0, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    · apply (Polynomial.natDegree_lt_iff_degree_lt h0).mp
      change (repPoly n bc).natDegree < 2*n+2
      have := repPoly_degree n bc
      omega)

theorem repBounded_injective (n : ℕ) : Function.Injective (repBounded n) := by
  intro u v h
  have heq : repPoly n u = repPoly n v := congrArg Subtype.val h
  have hz : repPoly n (u-v) = 0 := by
    change repLinear n (u-v) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr heq
  exact sub_eq_zero.mp (repPoly_kernel n (u-v) hz)

/-- Finite-dimensional surjectivity completes existence, without assuming it. -/
theorem interpolation_exists_unique_proved (n : ℕ) (p : Polynomial ℚ)
    (hp : p.natDegree ≤ 2*n+1) : ∃! bc : Coeffs n, repPoly n bc = p := by
  have hdim : Module.finrank ℚ (Coeffs n) =
      Module.finrank ℚ (Polynomial.degreeLT ℚ (2*n+2)) := by
    rw [(Polynomial.degreeLTEquiv ℚ (2*n+2)).finrank_eq]
    simp [Coeffs, Module.finrank_prod, Module.finrank_fintype_fun_eq_card]
    omega
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
    (repBounded_injective n)
  have hmem : p ∈ Polynomial.degreeLT ℚ (2*n+2) := by
    apply Polynomial.mem_degreeLT.mpr
    by_cases h0 : p = 0
    · rw [h0, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mp (by omega)
  obtain ⟨bc,hbc⟩ := hsurj ⟨p,hmem⟩
  refine ⟨bc, congrArg Subtype.val hbc, ?_⟩
  intro bc' hbc'
  apply repBounded_injective n
  apply Subtype.ext
  exact hbc'.trans (congrArg Subtype.val hbc).symm

end CentralBinomial

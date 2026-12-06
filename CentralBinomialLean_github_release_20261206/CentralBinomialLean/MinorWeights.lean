module

public import CentralBinomialLean.MinorNormalization
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Group.ForwardDiff

@[expose] public section
noncomputable section
open scoped BigOperators
open Polynomial
namespace CentralBinomial

/-- Evaluations on 1,…,N are independent on polynomials of degree below N.
The missing weight at 0 supplies the only freedom. -/
theorem weights_eq_of_annihilate (N : ℕ) (u v : ℕ → ℚ)
    (h0 : u 0 = v 0)
    (hu : ∀ p : Polynomial ℚ, p.natDegree < N →
      ∑ k ∈ Finset.range (N+1), u k * p.eval (k : ℚ) = 0)
    (hv : ∀ p : Polynomial ℚ, p.natDegree < N →
      ∑ k ∈ Finset.range (N+1), v k * p.eval (k : ℚ) = 0)
    (j : ℕ) (hj : j ≤ N) : u j = v j := by
  by_cases hj0 : j = 0
  · simpa [hj0] using h0
  let s := (Finset.range (N+1)).erase 0
  let nodes (k : ℕ) : ℚ := k
  let values (k : ℕ) : ℚ := if k = j then 1 else 0
  let p := Lagrange.interpolate s nodes values
  have hnodes : Set.InjOn nodes s := by
    intro a _ b _ hab
    change (a : ℚ) = (b : ℚ) at hab
    exact_mod_cast hab
  have hjmem : j ∈ s := Finset.mem_erase.mpr ⟨hj0, Finset.mem_range.mpr (by omega)⟩
  have hcard : s.card = N := by
    simp [s, Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.zero_lt_succ N))]
  have he (k : ℕ) (hk : k ∈ s) : p.eval (k : ℚ) = values k :=
    Lagrange.eval_interpolate_at_node values hnodes hk
  have hpne : p ≠ 0 := by
    intro h
    simpa [h, values] using he j hjmem
  have hp : p.natDegree < N := by
    apply (Polynomial.natDegree_lt_iff_degree_lt hpne).mpr
    rw [← hcard]
    exact Lagrange.degree_interpolate_lt values hnodes
  have sum_split (w : ℕ → ℚ) :
      (∑ k ∈ Finset.range (N+1), w k * p.eval (k : ℚ)) =
        w 0 * p.eval 0 + w j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.zero_lt_succ N))]
    change w 0 * p.eval (0 : ℚ) + (∑ k ∈ s, w k * p.eval (k : ℚ)) = _
    congr 1
    rw [Finset.sum_eq_single_of_mem j hjmem]
    · simp [he j hjmem, values]
    · intro k hk hkj
      simp [he k hk, values, hkj]
  have hu' := hu p hp
  have hv' := hv p hp
  rw [sum_split u, h0] at hu'
  rw [sum_split v] at hv'
  linarith

end CentralBinomial

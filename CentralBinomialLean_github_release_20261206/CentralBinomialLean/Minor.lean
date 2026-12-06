module

public import CentralBinomialLean.MinorWeights
public import Mathlib.Algebra.Group.ForwardDiff
@[expose] public section

noncomputable section
open scoped BigOperators
open Polynomial Filter MeasureTheory
namespace CentralBinomial

/-- The binomial weights in Proposition 2 annihilate lower-degree polynomials. -/
theorem finite_difference_weights (p : Polynomial ℚ) (N : ℕ) (hp : p.natDegree < N) :
    (∑ k ∈ Finset.range (N+1), ((-1 : ℚ)^(N-k) * (N.choose k : ℚ)) *
      p.eval (k : ℚ)) = 0 := by
  have h := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hp) (0 : ℚ)
  rw [fwdDiff_iter_eq_sum_shift] at h
  simpa [zsmul_eq_mul] using h

/-- The two coefficient orthogonality relations in (6), using m−j as
the weight in the second relation before subtracting m times the first. -/
theorem minor_orthogonality (n m : ℕ) (hn : 1 ≤ n) (hm : 2*n < m) (ht : m ≤ 3*n) :
    (∑ j ∈ Finset.range (m+1), (M n).coeff j * a (m-j)) = 0 ∧
    (∑ j ∈ Finset.range (m+1), (M n).coeff j * ((m-j : ℕ) * a (m-j))) = 0 := by
  have hpoly (p q : Polynomial ℚ) (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) :
      PowerSeries.coeff m ((p : PowerSeries ℚ) * (q : PowerSeries ℚ)) = 0 := by
    rw [← Polynomial.coe_mul, Polynomial.coeff_coe]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (Polynomial.natDegree_mul_le.trans_lt (by omega))
  have hfirst : (M n : PowerSeries ℚ) * PowerSeries.mk a =
      (Cpoly n 0 : PowerSeries ℚ) * formalR n 1 -
        (Cpoly n 1 : PowerSeries ℚ) * formalR n 0 -
        ((Cpoly n 0 : PowerSeries ℚ) * (A n 1 : PowerSeries ℚ) -
          (Cpoly n 1 : PowerSeries ℚ) * (A n 0 : PowerSeries ℚ)) := by
    simp only [M, formalR, Polynomial.coe_sub, Polynomial.coe_mul]
    ring
  have hsecond : (M n : PowerSeries ℚ) * PowerSeries.mk (fun k => (k : ℚ)*a k) =
      (B n 1 : PowerSeries ℚ) * formalR n 0 -
        (B n 0 : PowerSeries ℚ) * formalR n 1 -
        ((B n 1 : PowerSeries ℚ) * (A n 0 : PowerSeries ℚ) -
          (B n 0 : PowerSeries ℚ) * (A n 1 : PowerSeries ℚ)) := by
    simp only [M, formalR, Polynomial.coe_sub, Polynomial.coe_mul]
    ring
  constructor
  · have h := congrArg (PowerSeries.coeff m) hfirst
    rw [map_sub, map_sub, map_sub, formalR_mul_coeff_zero n m 1 hn ht,
      formalR_mul_coeff_zero n m 0 hn ht,
      hpoly _ _ (Cpoly_degree n 0) (A_degree n 1),
      hpoly _ _ (Cpoly_degree n 1) (A_degree n 0), sub_self,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    simpa only [Polynomial.coeff_coe, PowerSeries.coeff_mk] using h
  · have h := congrArg (PowerSeries.coeff m) hsecond
    rw [map_sub, map_sub, map_sub, formalR_mul_coeff_zero n m 0 hn ht,
      formalR_mul_coeff_zero n m 1 hn ht,
      hpoly _ _ (B_degree n 1) (A_degree n 0),
      hpoly _ _ (B_degree n 0) (A_degree n 1), sub_self,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    simpa only [Polynomial.coeff_coe, PowerSeries.coeff_mk] using h

theorem minor_degree (n : ℕ) : (M n).natDegree ≤ 2*n := by
  unfold M
  apply (Polynomial.natDegree_sub_le _ _).trans
  apply max_le
  · exact (Polynomial.natDegree_mul_le).trans (by
      have h := Nat.add_le_add (B_degree n 1) (Cpoly_degree n 0)
      simpa [two_mul] using h)
  · exact (Polynomial.natDegree_mul_le).trans (by
      have h := Nat.add_le_add (B_degree n 0) (Cpoly_degree n 1)
      simpa [two_mul] using h)

/-- Reversing the integer nodes gives the same interpolation basis used in §2. -/
theorem minor_weight_annihilates (n : ℕ) (hn : 1 ≤ n) (p : Polynomial ℚ)
    (hp : p.natDegree < 2*n) :
    ∑ j ∈ Finset.range (2*n+1),
      ((M n).coeff j * a (3*n-j) / (D (n-1)).eval ((3*n-j : ℕ) : ℚ)) *
        p.eval (j : ℚ) = 0 := by
  let reflection : Polynomial ℚ := C (3*(n : ℚ)) - X
  have hdeg : reflection.natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (by
      simp only [Polynomial.natDegree_C, Polynomial.natDegree_X, zero_max]
      rfl)
  have hcomp : (p.comp reflection).natDegree ≤ 2*(n-1)+1 :=
    Polynomial.natDegree_comp_le.trans (by
      have h := Nat.mul_le_mul_left p.natDegree hdeg
      omega)
  obtain ⟨bc,hbc,_⟩ := interpolation_exists_unique (n-1) (p.comp reflection) hcomp
  let term (i : Fin ((n-1)+1)) (j : ℕ) : ℚ :=
    (bc.1 i + (((3*n-j : ℕ) : ℚ)-(i.val : ℚ))*bc.2 i) *
      (V (n-1) i.val).eval ((3*n-j : ℕ) : ℚ)
  let w (j : ℕ) : ℚ := (M n).coeff j * a (3*n-j) / (D (n-1)).eval ((3*n-j : ℕ) : ℚ)
  have he (j : ℕ) (hj : j ≤ 2*n) : p.eval (j : ℚ) = ∑ i, term i j := by
    have h := congrArg (Polynomial.eval ((3*n-j : ℕ) : ℚ)) hbc
    simp only [repPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_comp,
      reflection] at h
    have hx : 3*(n : ℚ) - ((3*n-j : ℕ) : ℚ) = (j : ℚ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [hx] at h
    exact h.symm
  change ∑ j ∈ Finset.range (2*n+1), w j * p.eval (j : ℚ) = 0
  calc
    _ = ∑ j ∈ Finset.range (2*n+1), ∑ i, w j * term i j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [he j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)), Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro i _
      let m : ℕ := 3*n-i.val
      have hi : i.val ≤ n-1 := Nat.le_of_lt_succ i.isLt
      have hm : 2*n < m := by dsimp [m]; omega
      have ht : m ≤ 3*n := Nat.sub_le ..
      obtain ⟨h₀,h₁⟩ := minor_orthogonality n m hn hm ht
      have shorten (f : ℕ → ℚ) :
          (∑ j ∈ Finset.range (2*n+1), (M n).coeff j * f j) =
            ∑ j ∈ Finset.range (m+1), (M n).coeff j * f j := by
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro j _ hj
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := M n) (by
          have hd := minor_degree n
          simp only [Finset.mem_range, not_lt] at hj
          omega), zero_mul]
      rw [← shorten] at h₀ h₁
      have hrow (j : ℕ) (hj : j ≤ 2*n) :
          w j * term i j = bc.1 i * ((M n).coeff j * a (m-j)) +
            bc.2 i * ((M n).coeff j * ((m-j : ℕ) * a (m-j))) := by
        have hsplit : 3*n-j-i.val = m-j := by dsimp [m]; omega
        have hcast : ((3*n-j : ℕ) : ℚ) - (i.val : ℚ) = ((m-j : ℕ) : ℚ) := by
          rw [← Nat.cast_sub (by omega : i.val ≤ 3*n-j), hsplit]
        have hd := D_eval_ne_zero (n-1) (3*n-j) (by omega)
        have ha := a_shift_eval (n-1) (3*n-j) i.val hi (by omega)
        simp only [w, term, hcast]
        calc
          _ = (M n).coeff j * (bc.1 i + (m-j : ℕ)*bc.2 i) *
              (a (3*n-j) * (V (n-1) i.val).eval ((3*n-j : ℕ) : ℚ) /
                (D (n-1)).eval ((3*n-j : ℕ) : ℚ)) := by ring
          _ = _ := by
            rw [← ha, hsplit, mul_div_cancel_right₀ _ hd]
            ring
      simp_rw [Finset.sum_congr rfl (fun j hj => hrow j (Nat.le_of_lt_succ
        (Finset.mem_range.mp hj))), Finset.sum_add_distrib, ← Finset.mul_sum, h₀, h₁,
        mul_zero, add_zero]

/-- Proposition 2 (5). -/
theorem minor_closed (n j : ℕ) (hn : 1 ≤ n) (hj : j ≤ 2*n) :
    (M n).coeff j = dClosed n j := by
  let w (k : ℕ) : ℚ := (M n).coeff k * a (3*n-k) /
    (D (n-1)).eval ((3*n-k : ℕ) : ℚ)
  let v (k : ℕ) : ℚ := -(((2*n).factorial : ℚ) / risingQ (1/2) n ^ 3)^2 *
    (((-1 : ℚ)^(2*n-k) * (Nat.choose (2*n) k : ℚ)))
  have h0 : w 0 = v 0 := by
    unfold w
    rw [minor_closed_zero]
    exact dClosed_weight_formula n 0 hn (Nat.zero_le _)
  have hv (p : Polynomial ℚ) (hp : p.natDegree < 2*n) :
      (∑ k ∈ Finset.range (2*n+1), v k * p.eval (k : ℚ)) = 0 := by
    let c : ℚ := -(((2*n).factorial : ℚ) / risingQ (1/2) n ^ 3)^2
    change (∑ k ∈ Finset.range (2*n+1),
      (c * (((-1 : ℚ)^(2*n-k) * (Nat.choose (2*n) k : ℚ)))) * p.eval (k : ℚ)) = _
    simp_rw [mul_assoc c]
    rw [← Finset.mul_sum, finite_difference_weights p _ hp, mul_zero]
  have he := weights_eq_of_annihilate (2*n) w v h0
    (minor_weight_annihilates n hn) hv j hj
  have hd := D_eval_ne_zero (n-1) (3*n-j) (by omega)
  have he' := he.trans (dClosed_weight_formula n j hn hj).symm
  change (M n).coeff j * a (3*n-j) / (D (n-1)).eval ((3*n-j : ℕ) : ℚ) =
    dClosed n j * a (3*n-j) / (D (n-1)).eval ((3*n-j : ℕ) : ℚ) at he'
  exact mul_right_cancel₀ (a_pos _).ne' ((div_left_inj₀ hd).mp he')

/-- Lemma 3 (7). -/
theorem W_truncation (n k : ℕ) (hn : 1 ≤ n) :
    (W n).coeff k = if k ≤ 2*n then
      - ∑ j ∈ Finset.range (k+1), (M n).coeff j * g (k-j) else 0 := by
  by_cases hk : k ≤ 2*n
  · rw [if_pos hk]
    have hid : (W n : PowerSeries ℚ) + (M n : PowerSeries ℚ) * PowerSeries.mk g =
        (betaPoly n 1 : PowerSeries ℚ) * formalR n 0 -
          (betaPoly n 0 : PowerSeries ℚ) * formalR n 1 := by
      have hg : PowerSeries.mk g = PowerSeries.mk (fun m => (m : ℚ)*a m) +
          PowerSeries.C (3/4) * PowerSeries.mk a := by
        ext m
        simp [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, g]
        ring
      rw [hg]
      simp only [W, M, formalR, betaPoly, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C]
      ring
    have h := congrArg (PowerSeries.coeff k) hid
    rw [map_add, map_sub, Polynomial.coeff_coe, formalR_mul_coeff_zero n k 0 hn (by omega),
      formalR_mul_coeff_zero n k 1 hn (by omega), sub_self, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk] at h
    exact eq_neg_of_add_eq_zero_left h
  · rw [if_neg hk]
    have hb (i : Fin 2) : (betaPoly n i).natDegree ≤ n :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (B_degree n i)
        ((Polynomial.natDegree_C_mul_le _ _).trans (Cpoly_degree n i)))
    have hw : (W n).natDegree ≤ 2*n := by
      unfold W
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact Polynomial.natDegree_mul_le.trans (by have := Nat.add_le_add (hb 1) (A_degree n 0); omega)
      · exact Polynomial.natDegree_mul_le.trans (by have := Nat.add_le_add (hb 0) (A_degree n 1); omega)
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

theorem W_degree (n : ℕ) (hn : 1 ≤ n) : (W n).natDegree ≤ 2*n := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [W_truncation n k hn, if_neg (not_le.mpr hk)]

/-- In the evaluated truncation, powers of t distribute across the convolution. -/
theorem W_scaled_coeff (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ 2*n) :
    (W n).coeff k * t^k = -∑ j ∈ Finset.range (k+1),
      ((M n).coeff j * t^j) * (g (k-j) * t^(k-j)) := by
  rw [W_truncation n k hn, if_pos hk, neg_mul, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hjk := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hpow : t^k = t^j * t^(k-j) := by
    rw [← pow_add, Nat.add_sub_of_le hjk]
  rw [hpow]
  ring

theorem U_Vstar_identity (n : ℕ) :
    U n = (W n).eval t - 4*(M n).eval t ∧ Vstar n = 15/4*(M n).eval t := by
  simp only [U, Vstar, W, M, beta, alpha, gamma, betaPoly,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
  constructor <;> ring

end CentralBinomial

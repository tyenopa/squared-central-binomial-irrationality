module

public import CentralBinomialLean.Interpolation
public import CentralBinomialLean.CoefficientIdentities
public import Mathlib.Analysis.SpecificLimits.Normed
@[expose] public section

noncomputable section
open scoped BigOperators
open Polynomial Filter MeasureTheory
namespace CentralBinomial

/-- §2 interpolation (1): no existence assumption is hidden. -/
theorem interpolation_exists_unique (n : ℕ) (p : Polynomial ℚ)
    (hp : p.natDegree ≤ 2*n+1) : ∃! bc : Coeffs n, repPoly n bc = p := by
  exact interpolation_exists_unique_proved n p hp

theorem interpolation_identity (n : ℕ) (i : Fin 2) : repPoly n (interp n i) = N n i := by
  unfold interp
  exact Classical.epsilon_spec (interpolation_exists_unique n (N n i) (N_degree n i)).exists

/-- The evaluated denominator does not vanish beyond its integer roots. -/
theorem D_eval_ne_zero (n m : ℕ) (hm : n ≤ m) : (D n).eval (m : ℚ) ≠ 0 := by
  simp only [D, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk
  have hkm : k < m := (Finset.mem_range.mp hk).trans_le hm
  have hcast : (k : ℚ) < m := by exact_mod_cast hkm
  exact pow_ne_zero _ (sub_ne_zero.mpr (ne_of_gt hcast))

theorem a_shift_eval (n m j : ℕ) (hj : j ≤ n) (hm : n ≤ m) :
    a (m-j) * (D n).eval (m : ℚ) = a m * (V n j).eval (m : ℚ) := by
  simp only [D, V, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  rw [← Finset.prod_range_mul_prod_Ico (fun k => ((m : ℚ)-k)^2) hj, ← mul_assoc,
    a_shift_mul m j (hj.trans hm), mul_assoc]

theorem interpolation_eval (n m : ℕ) (i : Fin 2) (hm : n ≤ m) :
    (N n i).eval (m : ℚ) =
      ∑ j ∈ Finset.range (n+1), (b n i j + (m-j : ℕ)*c n i j) *
        (V n j).eval (m : ℚ) := by
  rw [← interpolation_identity n i]
  simp only [repPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  have hj : j.val ≤ m := (Nat.le_of_lt_succ j.isLt).trans hm
  rw [Nat.cast_sub hj]
  simp [b, c, j.isLt]

theorem remainder_coeff (n m : ℕ) (i : Fin 2) (hn : 1 ≤ n) (hm : n < m) :
    (∑ j ∈ Finset.range (n+1), (b n i j + (m-j : ℕ)*c n i j) * a (m-j)) =
      a m * (N n i).eval (m : ℚ) / (D n).eval (m : ℚ) := by
  apply (eq_div_iff (D_eval_ne_zero n m hm.le)).mpr
  rw [Finset.sum_mul, interpolation_eval n m i hm.le, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [mul_assoc, a_shift_eval n m j hjn hm.le]
  ring

/-- The prescribed integer roots give the common gap after truncation. -/
theorem N_eval_eq_zero_of_mem (n m : ℕ) (i : Fin 2) (hm : n+1 ≤ m) (ht : m ≤ 3*n) :
    (N n i).eval (m : ℚ) = 0 := by
  have hp : (P n).eval (m : ℚ) = 0 := by
    simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    exact Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hm,ht⟩) (sub_self _)
  unfold N
  split_ifs <;> simp [Polynomial.eval_mul, hp]

theorem remainder_coeff_gap (n m : ℕ) (i : Fin 2) (hn : 1 ≤ n)
    (hm : n < m) (ht : m ≤ 3*n) :
    (∑ j ∈ Finset.range (n+1), (b n i j + (m-j : ℕ)*c n i j) * a (m-j)) = 0 := by
  rw [remainder_coeff n m i hn hm, N_eval_eq_zero_of_mem n m i hm ht, mul_zero, zero_div]

/-- A shared convergence bound for H and its coefficient-weighted variants. -/
theorem summable_a_weighted (k : ℕ) (z : ℝ) (hz : |z| < 1) :
    Summable (fun m : ℕ => ((m : ℝ)^k * (a m : ℝ)) * z^m) := by
  have hgeom := summable_pow_mul_geometric_of_norm_lt_one k
    (r := |z|) (by simpa [Real.norm_eq_abs, abs_abs] using hz)
  apply hgeom.of_norm_bounded
  intro m
  have ha : 0 ≤ (a m : ℝ) := by exact_mod_cast (a_pos m).le
  have hb : (a m : ℝ) ≤ 1 := by exact_mod_cast a_le_one m
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg m), abs_of_nonneg ha]
  calc
    _ ≤ (((m : ℝ)^k)*1)*|z|^m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity)) (by positivity)
    _ = _ := by rw [mul_one]

/-- Shift a summable sequence by j, inserting zeros at the first j indices. -/
theorem hasSum_shift_zero (v : ℕ → ℝ) (vsum : ℝ) (hv : HasSum v vsum) (j : ℕ) :
    HasSum (fun m => if j ≤ m then v (m-j) else 0) vsum := by
  have htail : HasSum (fun m : ℕ => if j ≤ m+j then v (m+j-j) else 0) vsum := by
    simpa using hv
  have h := (hasSum_nat_add_iff (f := fun m => if j ≤ m then v (m-j) else 0) j).mp htail
  have hzero : (∑ m ∈ Finset.range j, if j ≤ m then v (m-j) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    simp [Nat.not_le.mpr (Finset.mem_range.mp hm)]
  simpa only [hzero, add_zero] using h

theorem remainder_series (n : ℕ) (i : Fin 2) (hn : 1 ≤ n)
    (z : ℝ) (hz : |z| < 1) :
    HasSum (fun k : ℕ => let m := n+1+k
      (a m : ℝ) * ((N n i).eval (m : ℚ) / (D n).eval (m : ℚ) : ℚ) * z^m)
      (R n i z) := by
  let v (j m : ℕ) : ℝ :=
    ((b n i j : ℝ) + (m : ℝ)*(c n i j : ℝ)) * (a m : ℝ) * z^m
  let Vsum (j : ℕ) : ℝ := (b n i j : ℝ)*H z + (c n i j : ℝ)*thetaH z
  let F (m : ℕ) : ℝ := ∑ j ∈ Finset.range (n+1), if j ≤ m then z^j * v j (m-j) else 0
  have h₀ : HasSum (fun m : ℕ => (a m : ℝ)*z^m) (H z) := by
    exact (by simpa using summable_a_weighted 0 z hz :
      Summable (fun m : ℕ => (a m : ℝ)*z^m)).hasSum
  have h₁ : HasSum (fun m : ℕ => (m : ℝ)*(a m : ℝ)*z^m) (thetaH z) := by
    exact (by simpa using summable_a_weighted 1 z hz :
      Summable (fun m : ℕ => (m : ℝ)*(a m : ℝ)*z^m)).hasSum
  have hv (j : ℕ) : HasSum (v j) (Vsum j) := by
    refine ((h₀.mul_left (b n i j : ℝ)).add (h₁.mul_left (c n i j : ℝ))).congr_fun ?_
    intro m
    dsimp [v]
    ring
  have hF : HasSum F (∑ j ∈ Finset.range (n+1), z^j * Vsum j) := by
    apply hasSum_sum
    intro j hj
    simpa only [mul_ite, mul_zero] using (hasSum_shift_zero _ _ (hv j) j).mul_left (z^j)
  have hsum : (∑ j ∈ Finset.range (n+1), z^j * Vsum j) =
      evalReal (B n i) z * H z + evalReal (Cpoly n i) z * thetaH z := by
    simp only [B, Cpoly, evalReal, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X_pow, Vsum, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    change _ = (b n i j : ℝ)*z^j*H z + (c n i j : ℝ)*z^j*thetaH z
    ring
  have hterm (m j : ℕ) (hjm : j ≤ m) :
      z^j * v j (m-j) =
        (((b n i j + (m-j : ℕ)*c n i j)*a (m-j) : ℚ) : ℝ)*z^m := by
    have h : j+(m-j) = m := by omega
    unfold v
    push_cast
    conv_rhs => rw [← h, pow_add]
    have he : j+(m-j)-j = m-j := by omega
    simp only [he]
    ring
  have hpref (m : ℕ) (hm : m ≤ n) : F m =
      ((∑ j ∈ Finset.range (m+1), (b n i j + (m-j : ℕ)*c n i j)*a (m-j) : ℚ) : ℝ)*z^m := by
    unfold F
    push_cast
    rw [Finset.sum_mul]
    calc
      _ = ∑ j ∈ Finset.range (m+1), if j ≤ m then z^j * v j (m-j) else 0 := by
        symm
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro j _ hj
        simp only [Finset.mem_range, not_lt] at hj
        simp [show ¬ j ≤ m by omega]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j hj
        have h := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        rw [if_pos h, hterm m j h]
        push_cast
        rfl
  have hA : evalReal (A n i) z = -(∑ m ∈ Finset.range (n+1), F m) := by
    rw [← Finset.sum_neg_distrib]
    simp only [A, evalReal, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    apply Finset.sum_congr rfl
    intro m hm
    rw [hpref m (Nat.le_of_lt_succ (Finset.mem_range.mp hm))]
    rw [map_neg, neg_mul]
    rfl
  rw [hsum] at hF
  have htail := (hasSum_nat_add_iff' (n+1)).mpr hF
  have hR : R n i z = evalReal (B n i) z * H z +
      evalReal (Cpoly n i) z * thetaH z - ∑ m ∈ Finset.range (n+1), F m := by
    unfold R
    rw [hA]
    ring
  rw [hR]
  refine htail.congr_fun ?_
  intro k
  symm
  let m := n+1+k
  have hm : n < m := by dsimp [m]; omega
  rw [Nat.add_comm k (n+1)]
  change F m = (a m : ℝ) *
    (((N n i).eval (m : ℚ) / (D n).eval (m : ℚ) : ℚ) : ℝ) * z^m
  unfold F
  trans ((∑ j ∈ Finset.range (n+1), (b n i j + (m-j : ℕ)*c n i j)*a (m-j) : ℚ) : ℝ)*z^m
  · push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    have h : j ≤ m := (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hm.le
    rw [if_pos h, hterm m j h]
    push_cast
    rfl
  · rw [remainder_coeff n m i hn hm]
    push_cast
    ring

theorem t_abs_lt_one : |(t : ℝ)| < 1 := by norm_num [t]

/-- Convergence of the target via its coefficient identity with H. -/
theorem centralTerm_summable : Summable (fun m : ℕ => ((Nat.centralBinom m : ℝ)^2)⁻¹) := by
  have h₀ : Summable (fun m : ℕ => (a m : ℝ)*(t : ℝ)^m) := by
    simpa using summable_a_weighted 0 (t : ℝ) t_abs_lt_one
  have h₁ : Summable (fun m : ℕ => (m : ℝ)*(a m : ℝ)*(t : ℝ)^m) := by
    simpa using summable_a_weighted 1 (t : ℝ) t_abs_lt_one
  have h₂ := summable_a_weighted 2 (t : ℝ) t_abs_lt_one
  refine (((h₂.mul_left 4).add (h₁.mul_left 4)).add h₀).congr ?_
  intro m
  have h : ((Nat.centralBinom m : ℝ)^2)⁻¹ =
      (2*(m : ℝ)+1)^2*(a m : ℝ)*(t : ℝ)^m := by
    have hr := congrArg (fun q : ℚ => (q : ℝ)) (centralTerm_eq_a m)
    push_cast at hr
    exact hr
  rw [h]
  ring

theorem H_relation_at_t : thetaH (t : ℝ) = -4 - 3*H (t : ℝ)/4 + 15*targetSum/4 := by
  let F (m : ℕ) : ℝ := ((Nat.centralBinom m : ℝ)^2)⁻¹
  have h₀ : HasSum (fun m : ℕ => (a m : ℝ)*(t : ℝ)^m) (H t) := by
    exact (by simpa using summable_a_weighted 0 (t : ℝ) t_abs_lt_one :
      Summable (fun m : ℕ => (a m : ℝ)*(t : ℝ)^m)).hasSum
  have h₁ : HasSum (fun m : ℕ => (m : ℝ)*(a m : ℝ)*(t : ℝ)^m) (thetaH t) := by
    exact (by simpa using summable_a_weighted 1 (t : ℝ) t_abs_lt_one :
      Summable (fun m : ℕ => (m : ℝ)*(a m : ℝ)*(t : ℝ)^m)).hasSum
  have hF : HasSum F targetSum := centralTerm_summable.hasSum
  have htail : HasSum (fun m : ℕ => F (m+1))
      ((t : ℝ)*(targetSum + (4*thetaH t + 3*H t))) := by
    refine (HasSum.mul_left (t : ℝ) (hF.add ((h₁.mul_left 4).add (h₀.mul_left 3)))).congr_fun ?_
    intro m
    rw [show F (m+1) = _ from centralTerm_succ m]
    ring
  have h := htail.zero_add.unique hF
  norm_num [F, t] at h ⊢
  linarith

theorem elimination (n : ℕ) (hn : 1 ≤ n) :
    L n = (beta n 1 : ℝ)*R n 0 t - (beta n 0 : ℝ)*R n 1 t := by
  simp only [L, R, evalReal_rat, U, Vstar, alpha, beta, gamma,
    betaPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
  push_cast
  rw [H_relation_at_t]
  ring

end CentralBinomial

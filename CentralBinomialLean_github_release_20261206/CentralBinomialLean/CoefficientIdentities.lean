module

public import CentralBinomialLean.BasicAlgebra

@[expose] public section
noncomputable section
open scoped BigOperators
namespace CentralBinomial

theorem risingQ_succ (q : ℚ) (m : ℕ) :
    risingQ q (m+1) = risingQ q m * (q+m) := by
  simp only [risingQ, Finset.prod_range_succ]

theorem a_zero : a 0 = 1 := by
  norm_num [a, risingQ]

/-- Cross-multiplied coefficient recurrence, avoiding any division by zero. -/
theorem a_succ_mul (m : ℕ) :
    a (m+1) * ((m : ℚ)+3/2)^2 = ((m : ℚ)+1)^2 * a m := by
  have hr : risingQ (3/2) m ≠ 0 := ne_of_gt (risingQ_pos _ (by norm_num) m)
  have hl : (3/2 : ℚ)+m ≠ 0 := by positivity
  simp only [a, risingQ_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp
  <;> ring

/-- Uniform coefficient bound used to justify the convergent remainder series. -/
theorem a_le_one (m : ℕ) : a m ≤ 1 := by
  induction m with
  | zero => rw [a_zero]
  | succ m ih =>
    have hl : 0 < ((m : ℚ)+3/2)^2 := sq_pos_of_pos (by positivity)
    apply (mul_le_mul_iff_left₀ hl).mp
    rw [one_mul, a_succ_mul]
    have hm := mul_le_mul_of_nonneg_left ih (sq_nonneg ((m : ℚ)+1))
    have hn : (0 : ℚ) ≤ m := Nat.cast_nonneg m
    nlinarith

/-- Iterating the coefficient recurrence over the first j factors. -/
theorem a_shift_mul (m j : ℕ) (hj : j ≤ m) :
    a (m-j) * (∏ k ∈ Finset.range j, ((m : ℚ)-k)^2) =
      a m * (∏ k ∈ Finset.range j, ((m : ℚ)+1/2-k)^2) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hjm : j ≤ m := by omega
    have hsucc : m - (j+1) + 1 = m-j := by omega
    have hcast' : ((m-(j+1) : ℕ) : ℚ) = (m : ℚ) - (j+1 : ℕ) :=
      Nat.cast_sub hj
    have h := a_succ_mul (m-(j+1))
    rw [hsucc, hcast', Nat.cast_add, Nat.cast_one] at h
    have hstep : a (m-(j+1)) * ((m : ℚ)-j)^2 =
        a (m-j) * ((m : ℚ)+1/2-j)^2 := by
      calc
        _ = (((m : ℚ) - (j+1) + 1)^2) * a (m-(j+1)) := by ring
        _ = _ := h.symm.trans (by ring)
    simp only [Finset.prod_range_succ]
    calc
      _ = (a (m-(j+1)) * ((m : ℚ)-j)^2) *
          (∏ k ∈ Finset.range j, ((m : ℚ)-k)^2) := by ring
      _ = (a (m-j) * (∏ k ∈ Finset.range j, ((m : ℚ)-k)^2)) *
          ((m : ℚ)+1/2-j)^2 := by rw [hstep]; ring
      _ = _ := by rw [ih hjm]; ring

/-- The F coefficient at the evaluation point, expressed using H's coefficients. -/
theorem centralTerm_eq_a (m : ℕ) :
    ((Nat.centralBinom m : ℚ)^2)⁻¹ = (2*(m : ℚ)+1)^2 * a m * t^m := by
  let F (j : ℕ) : ℚ := (2*(j : ℚ)+1)^2 * a j * t^j
  have hF (j : ℕ) : F (j+1) = ((j : ℚ)+1)^2 * a j * t^j / 4 := by
    have h := congrArg (fun x : ℚ => x * t^j / 4) (a_succ_mul j)
    simpa only using (show F (j+1) = _ from by
      unfold F
      rw [Nat.cast_add, Nat.cast_one, pow_succ]
      unfold t at *
      convert h using 1 <;> ring)
  have hprod (j : ℕ) : F j * (Nat.centralBinom j : ℚ)^2 = 1 := by
    induction j with
    | zero => norm_num [F, a_zero]
    | succ j ih =>
      have hc : ((j : ℚ)+1)*(Nat.centralBinom (j+1) : ℚ) =
          2*(2*(j : ℚ)+1)*(Nat.centralBinom j : ℚ) := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ j
      calc
        _ = a j * t^j / 4 *
            (((j : ℚ)+1)*(Nat.centralBinom (j+1) : ℚ))^2 := by rw [hF]; ring
        _ = F j * (Nat.centralBinom j : ℚ)^2 := by rw [hc]; unfold F; ring
        _ = 1 := ih
  have hne : (Nat.centralBinom m : ℚ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero m
  have h := (eq_div_iff (pow_ne_zero 2 hne)).mpr (hprod m)
  simpa [F, one_div] using h.symm

theorem centralTerm_succ (m : ℕ) :
    ((Nat.centralBinom (m+1) : ℝ)^2)⁻¹ =
      (t : ℝ) * (((Nat.centralBinom m : ℝ)^2)⁻¹ +
        (4*(m : ℝ)+3)*(a m : ℝ)*(t : ℝ)^m) := by
  have h := congrArg (fun x : ℚ => x*t^m * (4*t)) (a_succ_mul m)
  have hq : ((Nat.centralBinom (m+1) : ℚ)^2)⁻¹ =
      t * (((Nat.centralBinom m : ℚ)^2)⁻¹ + (4*(m : ℚ)+3)*a m*t^m) := by
    rw [centralTerm_eq_a (m+1), centralTerm_eq_a m, pow_succ, Nat.cast_add, Nat.cast_one]
    convert h using 1 <;> ring
  have hr := congrArg (fun q : ℚ => (q : ℝ)) hq
  push_cast at hr
  exact hr

end CentralBinomial

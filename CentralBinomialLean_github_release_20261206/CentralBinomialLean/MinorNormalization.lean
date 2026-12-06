module

public import CentralBinomialLean.FormalRemainder
public import Mathlib.Data.Nat.Factorial.BigOperators

@[expose] public section
noncomputable section
open scoped BigOperators
open Polynomial
namespace CentralBinomial

theorem V_half_pivot_vanish (n j : ℕ) (hj : 0 < j) :
    (V n j).eval (-1/2) = 0 ∧ (V n j).derivative.eval (-1/2) = 0 := by
  apply eval_derivative_zero_of_square_dvd
  unfold V
  have h := Finset.dvd_prod_of_mem
    (fun k : ℕ => (X + C (1/2 : ℚ) - C (k : ℚ))^2)
    (Finset.mem_range.mpr hj : 0 ∈ Finset.range j)
  apply dvd_mul_of_dvd_left _ _
  convert h using 2
  simp only [Nat.cast_zero, map_zero, sub_zero]
  rw [show (-1/2 : ℚ) = -(1/2) by ring, map_neg, sub_neg_eq_add]

theorem D_half_eval (n : ℕ) : (D n).eval (-1/2) = risingQ (1/2) n ^ 2 := by
  simp only [D, risingQ, Polynomial.eval_prod, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro j hj
  ring

theorem N_half_jets (n : ℕ) (i : Fin 2) :
    (N n i).eval (-1/2) = (b n i 0 - c n i 0/2)*(D n).eval (-1/2) ∧
    (N n i).derivative.eval (-1/2) =
      c n i 0*(D n).eval (-1/2) + (b n i 0-c n i 0/2)*(D n).derivative.eval (-1/2) := by
  rw [← interpolation_identity n i]
  let zeroIndex : Fin (n+1) := ⟨0, by omega⟩
  let term (j : Fin (n+1)) : Polynomial ℚ :=
    (C ((interp n i).1 j)+(X-C (j.val : ℚ))*C ((interp n i).2 j))*V n j
  have hz (j : Fin (n+1)) (hj : j ≠ zeroIndex) :
      (term j).eval (-1/2) = 0 ∧ (term j).derivative.eval (-1/2) = 0 := by
    have hpos : 0 < j.val := by
      by_contra! h
      exact hj (Fin.ext (by dsimp [zeroIndex]; omega))
    obtain ⟨hv,hd⟩ := V_half_pivot_vanish n j.val hpos
    constructor <;> simp [term, Polynomial.derivative_mul, hv, hd]
  have hV : V n 0 = D n := by simp [V,D,Nat.Ico_zero_eq_range]
  have hterm : term zeroIndex = (C (b n i 0)+X*C (c n i 0))*D n := by
    simp [term, zeroIndex, hV, b, c]
  constructor
  · change (∑ j, term j).eval (-1/2) = _
    rw [Polynomial.eval_finsetSum, Finset.sum_eq_single zeroIndex]
    · rw [hterm]
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      ring
    · exact fun j _ hj => (hz j hj).1
    · simp
  · change (∑ j, term j).derivative.eval (-1/2) = _
    rw [Polynomial.derivative_sum, Polynomial.eval_finsetSum, Finset.sum_eq_single zeroIndex]
    · rw [hterm]
      simp [Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.eval_mul,
        Polynomial.eval_add]
      ring_nf
      simp
    · exact fun j _ hj => (hz j hj).2
    · simp

/-- Value and derivative at the half-integer pivot fix the determinant at zero. -/
theorem minor_normalized_at_zero (n : ℕ) :
    (M n).coeff 0 = -((P n).eval (-1/2) / (D n).eval (-1/2))^2 := by
  have hd : (D n).eval (-1/2) ≠ 0 := by
    rw [D_half_eval]
    exact pow_ne_zero _ (risingQ_pos _ (by norm_num) _).ne'
  obtain ⟨h0,h0'⟩ := N_half_jets n 0
  obtain ⟨h1,h1'⟩ := N_half_jets n 1
  have hzero : N n 0 = P n := by simp [N]
  rw [hzero] at h0 h0'
  simp only [N, show (1 : Fin 2) ≠ 0 by decide, ite_false, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Polynomial.derivative_mul,
    Polynomial.derivative_X_sub_C, one_mul] at h1 h1'
  have he (i : Fin 2) : (B n i).coeff 0 = b n i 0 ∧ (Cpoly n i).coeff 0 = c n i 0 := by
    simp [B, Cpoly]
  simp only [M, Polynomial.coeff_sub, Polynomial.mul_coeff_zero, (he 0).1,
    (he 1).1, (he 0).2, (he 1).2]
  let l : ℚ := -1/2 - (3*n+1 : ℚ)
  have hb : b n 1 0 - c n 1 0/2 = l*(b n 0 0-c n 0 0/2) := by
    apply mul_right_cancel₀ hd
    rw [← h1, mul_assoc, ← h0]
  have hc : c n 1 0 = b n 0 0-c n 0 0/2+l*c n 0 0 := by
    apply mul_right_cancel₀ hd
    rw [hb] at h1'
    change (P n).eval (-1/2) + l*(P n).derivative.eval (-1/2) = _ at h1'
    rw [h0, h0'] at h1'
    linear_combination -h1'
  have hp : (P n).eval (-1/2) / (D n).eval (-1/2) = b n 0 0-c n 0 0/2 :=
    (div_eq_iff hd).mpr h0
  rw [hp]
  linear_combination c n 0 0 * hb - (b n 0 0-c n 0 0/2) * hc

theorem risingQ_three_half (n : ℕ) :
    risingQ (3/2) n = (2*(n : ℚ)+1)*risingQ (1/2) n := by
  induction n with
  | zero => norm_num [risingQ]
  | succ n ih =>
    rw [risingQ_succ, risingQ_succ, ih, Nat.cast_succ]
    ring

theorem P_half_eval_mul (n : ℕ) :
    (P n).eval (-1/2)*risingQ (3/2) n = risingQ (3/2) (3*n) := by
  simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range]
  rw [show 3*n+1-(n+1)=2*n by omega]
  have h :
      (∏ j ∈ Finset.range (2*n), (-1/2 - ((n+1+j : ℕ) : ℚ))) =
      ∏ j ∈ Finset.range (2*n), (3/2+(n+j : ℕ) : ℚ) := by
    calc
      _ = ∏ j ∈ Finset.range (2*n), (-1 : ℚ)*(3/2+(n+j : ℕ)) := by
        apply Finset.prod_congr rfl
        intro j hj
        push_cast
        ring
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, pow_mul]; norm_num
  rw [h, mul_comm, show 3*n = n+2*n by omega]
  simp only [risingQ]
  rw [Finset.prod_range_add]

theorem minor_closed_zero (n : ℕ) : (M n).coeff 0 = dClosed n 0 := by
  have hr := P_half_eval_mul n
  have hpos : risingQ (1/2) n ≠ 0 := (risingQ_pos _ (by norm_num) _).ne'
  rw [risingQ_three_half n] at hr
  have hden : (2*(n : ℚ)+1)*risingQ (1/2) n ≠ 0 := mul_ne_zero (by positivity) hpos
  have hp := (eq_div_iff hden).mpr hr
  rw [minor_normalized_at_zero, D_half_eval, hp]
  simp only [dClosed, pow_zero, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, neg_mul,
    one_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  have hf : ((2*n).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2*n)
  field_simp

theorem D_eval_factorials (d m : ℕ) (hm : d ≤ m) :
    (D d).eval (m : ℚ) = (((m.factorial : ℚ) / ((m-d).factorial : ℚ)))^2 := by
  simp only [D, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Finset.prod_pow]
  congr 1
  have hf : ((m-d).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  apply (eq_div_iff hf).mpr
  have hprod : (∏ k ∈ Finset.range d, ((m : ℚ)-k)) = (m.descFactorial d : ℚ) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro k hk
    exact (Nat.cast_sub ((Finset.mem_range.mp hk).le.trans hm)).symm
  rw [hprod, mul_comm, ← Nat.cast_mul, Nat.factorial_mul_descFactorial hm]

theorem dClosed_weight_formula (n j : ℕ) (hn : 1 ≤ n) (hj : j ≤ 2*n) :
    dClosed n j * a (3*n-j) / (D (n-1)).eval ((3*n-j : ℕ) : ℚ) =
      -(((2*n).factorial : ℚ) / risingQ (1/2) n ^ 3)^2 *
        (((-1 : ℚ)^(2*n-j) * (Nat.choose (2*n) j : ℚ))) := by
  rw [D_eval_factorials _ _ (by omega)]
  have hsub : 3*n-j-(n-1) = 2*n+1-j := by omega
  rw [hsub]
  have hgn : risingQ (1/2) n ≠ 0 := (risingQ_pos _ (by norm_num) _).ne'
  have hga : risingQ (3/2) (3*n-j) ≠ 0 := (risingQ_pos _ (by norm_num) _).ne'
  have hf (k : ℕ) : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hsign : (-1 : ℚ)^j = (-1 : ℚ)^(2*n-j) := by
    have he (k : ℕ) : ((-1 : ℚ)^k)^2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    calc
      _ = (-1 : ℚ)^(2*n) * (-1 : ℚ)^j := by rw [pow_mul]; norm_num
      _ = (-1 : ℚ)^(2*n-j) * ((-1 : ℚ)^j)^2 := by
        rw [show 2*n = (2*n-j)+j by omega, pow_add]
        simp only [show (2*n-j)+j-j = 2*n-j by omega]
        ring
      _ = _ := by rw [he, mul_one]
  unfold dClosed a
  rw [hsign]
  field_simp [hf]

end CentralBinomial

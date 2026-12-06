module

public import CentralBinomialLean.Minor
public import CentralBinomialLean.ValuationSums
public import Mathlib.Data.Nat.Choose.Lucas
@[expose] public section

noncomputable section
open scoped BigOperators
open Polynomial Filter MeasureTheory
namespace CentralBinomial

theorem val_two_of_odd_nat (k : ℕ) (hk : ¬ 2 ∣ k) :
    padicValRat 2 (k : ℚ) = 0 := by
  rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hk]
  rfl

theorem val_two_four : padicValRat 2 (4 : ℚ) = 2 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [show (4 : ℚ) = (2 : ℚ)^2 by norm_num, padicValRat.pow]
  have h : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by decide : 1 < 2)
  rw [h]
  norm_num

/-- Both half-integer rising factorials contribute one factor of 2 in the
denominator at every step. -/
theorem val_two_risingQ (d : ℕ) (hd : ¬ 2 ∣ d) (m : ℕ) :
    padicValRat 2 (risingQ ((d : ℚ)/2) m) = -(m : ℤ) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdpos : (0 : ℚ) < (d : ℚ)/2 := by
    have : 0 < d := by omega
    positivity
  induction m with
  | zero => simp [risingQ]
  | succ m ih =>
    have hfactor : (d : ℚ)/2 + m = ((d + 2*m : ℕ) : ℚ)/2 := by push_cast; ring
    have hne : (d : ℚ)/2 + m ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg hdpos (Nat.cast_nonneg m))
    have hn : ((d + 2*m : ℕ) : ℚ) ≠ 0 := by
      have hp : 0 < d + 2*m := by omega
      positivity
    have hv : padicValRat 2 ((d : ℚ)/2 + m) = -1 := by
      rw [hfactor, padicValRat.div hn (by norm_num),
        val_two_of_odd_nat _ (by omega)]
      have h : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by decide : 1 < 2)
      rw [h]
      rfl
    rw [risingQ_succ, padicValRat.mul (ne_of_gt (risingQ_pos _ hdpos _)) hne, ih, hv]
    push_cast
    ring

theorem val_two_factorial (m : ℕ) :
    padicValRat 2 (m.factorial : ℚ) = (m : ℤ) - digitSum m := by
  have h : multiplicity 2 m.factorial = m - digitSum m := by
    simpa [digitSum] using Nat.prime_two.sub_one_mul_multiplicity_factorial (n := m)
  rw [padicValRat.of_nat, h]
  exact Nat.cast_sub (show digitSum m ≤ m from Nat.digit_sum_le 2 m)

theorem val_two_a (m : ℕ) : padicValRat 2 (a m) = 4*(m : ℤ)-2*(digitSum m : ℤ) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hf : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hd : risingQ (3/2) m ≠ 0 := ne_of_gt (risingQ_pos _ (by norm_num) m)
  unfold a
  rw [padicValRat.pow, padicValRat.div hf hd, val_two_factorial,
    show (3/2 : ℚ) = ((3 : ℕ) : ℚ)/2 by norm_num,
    val_two_risingQ 3 (by decide)]
  push_cast
  ring

theorem val_two_t : padicValRat 2 t = -4 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [show t = ((4 : ℚ)^2)⁻¹ by norm_num [t], padicValRat.inv,
    padicValRat.pow, val_two_four]
  norm_num

theorem val_two_g (m : ℕ) :
    padicValRat 2 (g m * t^m) = -2 - 2*(digitSum m : ℤ) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hm : (m+3/4 : ℚ) ≠ 0 := by positivity
  have ht : t ≠ 0 := by norm_num [t]
  have hv : padicValRat 2 (m+3/4 : ℚ) = -2 := by
    rw [show (m+3/4 : ℚ) = ((4*m+3 : ℕ) : ℚ)/4 by push_cast; ring,
      padicValRat.div (by positivity) (by norm_num),
      val_two_of_odd_nat _ (by omega), val_two_four]
    rfl
  unfold g
  rw [padicValRat.mul (mul_ne_zero hm (ne_of_gt (a_pos m))) (pow_ne_zero _ ht),
    padicValRat.mul hm (ne_of_gt (a_pos m)), padicValRat.pow, hv, val_two_a, val_two_t]
  ring

/-- Formula (20) for the closed coefficient after evaluation at t.
Proposition 2 transfers this formula to the minor coefficients. -/
theorem val_two_dClosed_scaled (n j : ℕ) (hj : j ≤ 2*n) :
    dClosed n j * t^j ≠ 0 ∧
    padicValRat 2 (dClosed n j * t^j) =
      padicValRat 2 ((Nat.choose (2*n) j : ℕ) : ℚ) - 2 +
      2*(digitSum (2*n+1-j) : ℤ) - 2*(digitSum (2*n) : ℤ) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hf (k : ℕ) : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hhalf (k : ℕ) : risingQ (1/2) k ≠ 0 := ne_of_gt (risingQ_pos _ (by norm_num) _)
  have hthree (k : ℕ) : risingQ (3/2) k ≠ 0 := ne_of_gt (risingQ_pos _ (by norm_num) _)
  have hc : (Nat.choose (2*n) j : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  have ht : t ≠ 0 := by norm_num [t]
  have hsign : -(-1 : ℚ)^j ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ (by norm_num))
  have hratio : ((2*n).factorial : ℚ) / ((2*n+1-j).factorial : ℚ) ≠ 0 :=
    div_ne_zero (hf _) (hf _)
  have hquot : ((2*n).factorial : ℚ) / ((2*n+1-j).factorial : ℚ) *
      risingQ (3/2) (3*n-j) / risingQ (1/2) n ^ 3 ≠ 0 :=
    div_ne_zero (mul_ne_zero hratio (hthree _)) (pow_ne_zero _ (hhalf _))
  have hd : dClosed n j ≠ 0 :=
    mul_ne_zero (mul_ne_zero hsign hc) (pow_ne_zero _ hquot)
  refine ⟨mul_ne_zero hd (pow_ne_zero _ ht), ?_⟩
  rw [padicValRat.mul hd (pow_ne_zero _ ht), padicValRat.pow, val_two_t]
  unfold dClosed
  rw [padicValRat.mul (mul_ne_zero hsign hc) (pow_ne_zero _ hquot),
    padicValRat.mul hsign hc, padicValRat.neg, padicValRat.pow, padicValRat.neg,
    padicValRat.one, padicValRat.pow,
    padicValRat.div (mul_ne_zero hratio (hthree _)) (pow_ne_zero _ (hhalf _)),
    padicValRat.mul hratio (hthree _), padicValRat.div (hf _) (hf _),
    val_two_factorial, val_two_factorial, padicValRat.pow,
    show (3/2 : ℚ) = ((3 : ℕ) : ℚ)/2 by norm_num,
    show (1/2 : ℚ) = ((1 : ℕ) : ℚ)/2 by norm_num,
    val_two_risingQ 3 (by decide), val_two_risingQ 1 (by decide)]
  push_cast [Nat.cast_sub (show j ≤ 2*n+1 by omega), Nat.cast_sub (show j ≤ 3*n by omega)]
  ring

theorem digitSum_pos (m : ℕ) (hm : 0 < m) : 0 < digitSum m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [digitSum, Nat.digits_eq_cons_digits_div (by decide : 1 < 2) hm.ne', List.sum_cons]
    by_cases h : m/2 = 0
    · have hm1 : m % 2 = 1 := by omega
      rw [hm1]
      omega
    · have hp := ih (m/2) (by omega) (by omega)
      change 0 < (Nat.digits 2 (m/2)).sum at hp
      omega

/-- Below 2^r, equality in the digit-sum bound singles out the all-ones word. -/
theorem digitSum_le_bound (r m : ℕ) (hm : m < 2^r) :
    digitSum m ≤ r ∧ (digitSum m = r ↔ m = 2^r-1) := by
  induction r generalizing m with
  | zero =>
    have h : m = 0 := by simp at hm; omega
    subst m
    simp [digitSum]
  | succ r ih =>
    rw [pow_succ'] at hm ⊢
    by_cases h0 : m = 0
    · subst m
      have hp : 0 < 2^r := by positivity
      simp only [digitSum, Nat.digits_zero, List.sum_nil]
      omega
    · have hdiv : m/2 < 2^r := by omega
      obtain ⟨hle,heq⟩ := ih (m/2) hdiv
      have h : digitSum m = m%2 + digitSum (m/2) := by
        unfold digitSum
        rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 2) h0, List.sum_cons]
      rw [h]
      constructor
      · omega
      · constructor
        · intro he
          have hmax := heq.mp (by omega : digitSum (m/2) = r)
          have hp : 0 < 2^r := by positivity
          omega
        · intro he
          have hp : 0 < 2^r := by positivity
          have he' := heq.mpr (by omega : m/2 = 2^r-1)
          omega

theorem digitSum_two_pow (r : ℕ) : digitSum (2^r) = 1 := by
  have h := Nat.digits_base_pow_mul (b := 2) (k := r) (m := 1) (by decide) (by decide)
  rw [mul_one] at h
  unfold digitSum
  rw [h, Nat.digits_of_lt 2 1 (by decide) (by decide)]
  simp

theorem digitSum_two_pow_add_one (r : ℕ) (hr : 0 < r) : digitSum (2^r+1) = 2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [pow_succ']
  have hd : (2 * 2^k + 1) / 2 = 2^k := by omega
  have hm : (2 * 2^k + 1) % 2 = 1 := by omega
  rw [digitSum, Nat.digits_eq_cons_digits_div (by decide : 1 < 2) (by omega),
    List.sum_cons, hd, hm]
  change 1 + digitSum (2^k) = 2
  rw [digitSum_two_pow]

/-- Proposition 7's valuation of M, using the closed coefficients from Proposition 2. -/
theorem dyadic_M_valuation (r : ℕ) (hr : 3 ≤ r) :
    let n := 2^(r-1)
    (M n).eval t ≠ 0 ∧ padicValRat 2 ((M n).eval t) = -2 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  dsimp only
  let n : ℕ := 2^(r-1)
  change (M n).eval t ≠ 0 ∧ padicValRat 2 ((M n).eval t) = -2
  have hn : 1 ≤ n := Nat.succ_le_of_lt (by dsimp [n]; positivity)
  have hp : 2*n = 2^r := by
    dsimp [n]
    conv_rhs => rw [show r = (r-1)+1 by omega, pow_succ']
  have heval : (M n).eval t = ∑ j ∈ Finset.range (2*n+1), dClosed n j * t^j := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (minor_degree n)) t]
    apply Finset.sum_congr rfl
    intro j hj
    rw [minor_closed n j hn (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  have hlast := val_two_dClosed_scaled n (2*n) le_rfl
  have hlastVal : padicValRat 2 (dClosed n (2*n) * t^(2*n)) = -2 := by
    rw [hlast.2, Nat.choose_self, Nat.add_sub_cancel_left, hp, digitSum_two_pow]
    have h : digitSum 1 = 1 := by decide
    rw [h]
    norm_num
  rw [heval]
  have hsum := sum_valuation_unique_min 2 (Finset.range (2*n+1))
    (fun j => dClosed n j * t^j) (2*n) (Finset.mem_range.mpr (by omega)) hlast.1
  rw [hlastVal] at hsum
  apply hsum
  intro j hj hne _
  have hjn : j < 2*n := by have := Finset.mem_range.mp hj; omega
  rw [(val_two_dClosed_scaled n j hjn.le).2, hp, digitSum_two_pow]
  by_cases hj0 : j = 0
  · subst j
    rw [Nat.sub_zero, Nat.choose_zero_right, digitSum_two_pow_add_one r (by omega)]
    norm_num
  · have hc : 2 ∣ (2^r).choose j := Nat.prime_two.dvd_choose_pow (by omega) (by simpa [hp] using hjn.ne)
    have hc0 : (2^r).choose j ≠ 0 := (Nat.choose_pos (by simpa [hp] using hjn.le)).ne'
    have hv : 1 ≤ padicValRat 2 (((2^r).choose j : ℕ) : ℚ) := by
      rw [padicValRat.of_nat]
      exact_mod_cast one_le_multiplicity_of_dvd hc0 hc
    have hd := digitSum_pos (2^r+1-j) (by rw [← hp]; omega)
    omega

/-- The four cases of the minimum-valuation argument for the evaluated W. -/
theorem dyadic_W_valuation (r : ℕ) (hr : 3 ≤ r) :
    let n := 2^(r-1)
    (W n).eval t ≠ 0 ∧ padicValRat 2 ((W n).eval t) = -2*(r : ℤ)-2 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  dsimp only
  let n : ℕ := 2^(r-1)
  let N : ℕ := 2^r
  change (W n).eval t ≠ 0 ∧ padicValRat 2 ((W n).eval t) = _
  have hn : 1 ≤ n := Nat.succ_le_of_lt (by dsimp [n]; positivity)
  have hN : 2*n = N := by
    dsimp [n,N]
    conv_rhs => rw [show r = (r-1)+1 by omega, pow_succ']
  have hNp : 0 < N := by dsimp [N]; positivity
  let indices := (Finset.range (N+1)).sigma (fun k => Finset.range (k+1))
  let term (u : Σ _ : ℕ, ℕ) : ℚ :=
    (dClosed n u.2 * t^u.2) * (g (u.1-u.2) * t^(u.1-u.2))
  let winner : Σ _ : ℕ, ℕ := ⟨N-1,0⟩
  have hwmem : winner ∈ indices := by
    simp only [indices, winner, Finset.mem_sigma, Finset.mem_range]
    omega
  have hD (j : ℕ) (hj : j ≤ N) := val_two_dClosed_scaled n j (by omega)
  have hD0 : padicValRat 2 (dClosed n 0 * t^0) = 0 := by
    rw [(hD 0 (Nat.zero_le _)).2, hN, Nat.choose_zero_right, Nat.sub_zero]
    unfold N
    rw [digitSum_two_pow_add_one r (by omega), digitSum_two_pow]
    norm_num
  have hD1 : padicValRat 2 (dClosed n 1 * t^1) = (r : ℤ)-2 := by
    rw [(hD 1 hNp).2, hN, Nat.choose_one_right, Nat.add_sub_cancel, show digitSum N = 1 from digitSum_two_pow r]
    have hpow : padicValRat 2 (N : ℚ) = r := by
      dsimp only [N]
      rw [Nat.cast_pow, Nat.cast_ofNat, padicValRat.pow,
        show padicValRat 2 (2 : ℚ) = 1 from padicValRat.self (by decide : 1 < 2), mul_one]
    rw [hpow]
    norm_num
    <;> ring
  have hDN : padicValRat 2 (dClosed n N * t^N) = -2 := by
    rw [(hD N le_rfl).2, hN, Nat.choose_self, Nat.add_sub_cancel_left,
      show digitSum N = 1 from digitSum_two_pow r, show digitSum 1 = 1 by decide]
    norm_num
  have hDlower (j : ℕ) (hj : 0 < j) (hjN : j < N) :
      -1 ≤ padicValRat 2 (dClosed n j * t^j) := by
    rw [(hD j hjN.le).2, hN, show digitSum N = 1 from digitSum_two_pow r]
    have hprime : 2 ∣ N.choose j := Nat.prime_two.dvd_choose_pow (by omega) hjN.ne
    have hc0 : N.choose j ≠ 0 := (Nat.choose_pos hjN.le).ne'
    have hv : 1 ≤ padicValRat 2 ((N.choose j : ℕ) : ℚ) := by
      rw [padicValRat.of_nat]
      exact_mod_cast one_le_multiplicity_of_dvd hc0 hprime
    have hd := digitSum_pos (N+1-j) (by omega)
    omega
  have hterm (k j : ℕ) (hk : k ≤ N) (hj : j ≤ k) :
      term ⟨k,j⟩ ≠ 0 ∧ padicValRat 2 (term ⟨k,j⟩) =
        padicValRat 2 (dClosed n j * t^j) - 2 - 2*(digitSum (k-j) : ℤ) := by
    have hg : g (k-j) * t^(k-j) ≠ 0 := by
      unfold g
      exact mul_ne_zero (mul_ne_zero (by positivity) (a_pos _).ne')
        (pow_ne_zero _ (by norm_num [t]))
    refine ⟨mul_ne_zero (hD j (hj.trans hk)).1 hg, ?_⟩
    change padicValRat 2 ((dClosed n j * t^j)*(g (k-j)*t^(k-j))) = _
    rw [padicValRat.mul (hD j (hj.trans hk)).1 hg, val_two_g]
    ring
  have hw := hterm (N-1) 0 (by omega) (by omega)
  have hmax : digitSum (N-1) = r := (digitSum_le_bound r (N-1) (by omega)).2.mpr rfl
  have hwval : padicValRat 2 (term winner) = -2*(r : ℤ)-2 := by
    change padicValRat 2 (term ⟨N-1,0⟩) = _
    rw [hw.2, hD0, Nat.sub_zero, hmax]
    ring
  have hsum := sum_valuation_unique_min 2 indices term winner hwmem hw.1
  rw [hwval] at hsum
  have hnon : (∑ u ∈ indices, term u) ≠ 0 ∧
      padicValRat 2 (∑ u ∈ indices, term u) = -2*(r : ℤ)-2 := by
    apply hsum
    rintro ⟨k,j⟩ hmem hne _
    simp only [indices, Finset.mem_sigma, Finset.mem_range] at hmem
    have hk : k ≤ N := by omega
    have hj : j ≤ k := by omega
    rw [(hterm k j hk hj).2]
    have hds (m : ℕ) (hm : m ≤ N) : digitSum m ≤ r := by
      by_cases he : m = N
      · rw [he, show digitSum N = 1 from digitSum_two_pow r]
        omega
      · exact (digitSum_le_bound r m (by omega)).1
    by_cases hj0 : j = 0
    · subst j
      have hk' : k ≠ N-1 := by intro he; subst k; exact hne rfl
      have hds' : digitSum k < r := by
        by_cases he : k = N
        · rw [he, show digitSum N = 1 from digitSum_two_pow r]
          omega
        · obtain ⟨hl,heq⟩ := digitSum_le_bound r k (by omega)
          have hs : digitSum k ≠ r := fun h => hk' (heq.mp h)
          omega
      rw [hD0, Nat.sub_zero]
      omega
    by_cases hj1 : j = 1
    · subst j
      rw [hD1]
      have := hds (k-1) (by omega)
      omega
    by_cases hjN : j = N
    · subst j
      have he : k = N := by omega
      subst k
      rw [hDN, Nat.sub_self, show digitSum 0 = 0 by decide]
      omega
    · have hb := hDlower j (by omega) (by omega)
      obtain ⟨hl,heq⟩ := digitSum_le_bound r (k-j) (by omega)
      have hlt : digitSum (k-j) < r := by
        have hs : digitSum (k-j) ≠ r := fun h => by have := heq.mp h; omega
        omega
      omega
  have hdeg : (W n).natDegree ≤ N := by simpa only [hN] using W_degree n hn
  have heval : (W n).eval t = -(∑ u ∈ indices, term u) := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) t]
    simp only [indices, Finset.sum_sigma]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [W_scaled_coeff n k hn (by omega)]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [minor_closed n j hn (by omega)]
  rw [heval, padicValRat.neg]
  exact ⟨neg_ne_zero.mpr hnon.1, hnon.2⟩

/-- The final valuation calculation in Proposition 7, given the valuations
of the two evaluated polynomials. -/
theorem Xapprox_valuation_of_M_W (n : ℕ) (r : ℕ) (hr : 3 ≤ r)
    (hM : (M n).eval t ≠ 0) (hW : (W n).eval t ≠ 0)
    (vm : padicValRat 2 ((M n).eval t) = -2)
    (vw : padicValRat 2 ((W n).eval t) = -2*(r : ℤ)-2) :
    Vstar n ≠ 0 ∧ padicValRat 2 (Xapprox n) = 2-2*(r : ℤ) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hu,hv⟩ := U_Vstar_identity n
  have hv0 : Vstar n ≠ 0 := by
    rw [hv]
    exact mul_ne_zero (by norm_num) hM
  refine ⟨hv0, ?_⟩
  let q : ℚ := (W n).eval t / (M n).eval t
  have hq : q ≠ 0 := div_ne_zero hW hM
  have hqval : padicValRat 2 q = -2*(r : ℤ) := by
    dsimp only [q]
    rw [padicValRat.div hW hM, vw, vm]
    ring
  have h4 := val_two_four
  have h15 : padicValRat 2 (15 : ℚ) = 0 := by
    change padicValRat 2 ((15 : ℕ) : ℚ) = 0
    rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ (15 : ℕ))]
    rfl
  have hdiff : 4-q ≠ 0 := by
    intro hz
    have hz' : (4 : ℚ) = q := sub_eq_zero.mp hz
    rw [← hz', h4] at hqval
    omega
  have hval : padicValRat 2 (4-q) = -2*(r : ℤ) := by
    rw [sub_eq_add_neg, add_comm]
    rw [padicValRat.add_eq_of_lt (by simpa [sub_eq_add_neg, add_comm] using hdiff)
      (neg_ne_zero.mpr hq) (by norm_num) (by rw [padicValRat.neg, hqval, h4]; omega),
      padicValRat.neg, hqval]
  have hx : Xapprox n = (4/15)*(4-q) := by
    rw [Xapprox, hu, hv]
    dsimp only [q]
    field_simp
    <;> ring
  rw [hx, padicValRat.mul (by norm_num) hdiff,
    padicValRat.div (by norm_num) (by norm_num), h4, h15, hval]
  ring

/-- Proposition 7: zero cases must be explicitly excluded for Mathlib's valuation. -/
theorem dyadic_valuations (r : ℕ) (hr : 3 ≤ r) :
    let n := 2^(r-1)
    (M n).eval t ≠ 0 ∧ (W n).eval t ≠ 0 ∧ Vstar n ≠ 0 ∧
    padicValRat 2 ((M n).eval t) = -2 ∧
    padicValRat 2 ((W n).eval t) = -2*(r : ℤ)-2 ∧
    padicValRat 2 (Xapprox n) = 2-2*(r : ℤ) := by
  let n : ℕ := 2^(r-1)
  obtain ⟨hm,vm⟩ := dyadic_M_valuation r hr
  obtain ⟨hw,vw⟩ := dyadic_W_valuation r hr
  obtain ⟨hv,vx⟩ := Xapprox_valuation_of_M_W n r hr hm hw vm vw
  exact ⟨hm,hw,hv,vm,vw,vx⟩

theorem dyadic_distinct (r s : ℕ) (hr : 3 ≤ r) (hs : 3 ≤ s) (hrs : r ≠ s) :
    Xapprox (2^(r-1)) ≠ Xapprox (2^(s-1)) := by
  intro h
  have hv := congrArg (padicValRat 2) h
  have hvr := (dyadic_valuations r hr).2.2.2.2.2
  have hvs := (dyadic_valuations s hs).2.2.2.2.2
  rw [hvr,hvs] at hv
  exact hrs (by omega)

theorem dyadic_zero_unique (r s : ℕ) (hr : 3 ≤ r) (hs : 3 ≤ s)
    (hr0 : L (2^(r-1)) = 0) (hs0 : L (2^(s-1)) = 0) : r = s := by
  by_contra hrs
  apply dyadic_distinct r s hr hs hrs
  have h (n : ℕ) (hv : Vstar n ≠ 0) (hz : L n = 0) :
      (Xapprox n : ℝ) = targetSum := by
    have hv' : (Vstar n : ℝ) ≠ 0 := by exact_mod_cast hv
    simp only [Xapprox, Rat.cast_div, Rat.cast_neg]
    apply (div_eq_iff hv').2
    dsimp only [L] at hz
    linarith
  have hvr := (dyadic_valuations r hr).2.2.1
  have hvs := (dyadic_valuations s hs).2.2.1
  exact_mod_cast (h _ hvr hr0).trans (h _ hvs hs0).symm

end CentralBinomial

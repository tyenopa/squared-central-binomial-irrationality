module

public import CentralBinomialLean.ArithValuation
@[expose] public section

noncomputable section
open scoped BigOperators
open Polynomial Filter MeasureTheory
namespace CentralBinomial

/-- The parity term in the odd-prime layer, evaluated without subtraction
in the natural numbers. -/
theorem odd_layer_floor_parity (n d : ℕ) (hd : d % 2 = 1) :
    ((2*n/d : ℕ) : ℤ) - 2*((((n+(d-1)/2)/d : ℕ)) : ℤ) =
      -((((2*n/d)%2 : ℕ)) : ℤ) := by
  have hdpos : 0 < d := by omega
  let r := n % d
  let q := n / d
  have hr : r < d := Nat.mod_lt _ hdpos
  have hn : n = r+d*q := (Nat.mod_add_div n d).symm
  have h₀ : 2*n/d = (2*r)/d + 2*q := by
    rw [show 2*n = 2*r+d*(2*q) by rw [hn]; ring,
      Nat.add_mul_div_left _ _ hdpos]
  have h₁ : (n+(d-1)/2)/d = (r+(d-1)/2)/d+q := by
    rw [show n+(d-1)/2 = r+(d-1)/2+d*q by rw [hn]; ac_rfl,
      Nat.add_mul_div_left _ _ hdpos]
  rw [h₀, h₁]
  by_cases hh : 2*r < d
  · rw [Nat.div_eq_of_lt hh, Nat.div_eq_of_lt (show r+(d-1)/2 < d by omega)]
    omega
  · have h₂ : (2*r)/d = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have h₃ : (r+(d-1)/2)/d = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [h₂,h₃]
    omega

theorem val_factorial_layers (p m B : ℕ) (hp : p.Prime) (hB : Nat.log p m ≤ B) :
    padicValRat p (m.factorial : ℚ) =
      ∑ k ∈ Finset.range B, ((m / p^(k+1) : ℕ) : ℤ) := by
  rw [padicValRat.of_nat,
    multiplicity_eq_of_emultiplicity_eq_some (hp.emultiplicity_factorial
      (show Nat.log p m < B+1 by omega))]
  simp only [Nat.cast_sum, ← Finset.sum_Ico_add' _ 0 _ 1, Nat.Ico_zero_eq_range]

theorem risingQ_half_factorials (m : ℕ) :
    risingQ (1/2) m * (4 : ℚ)^m * m.factorial = ((2*m).factorial : ℚ) := by
  induction m with
  | zero => norm_num [risingQ]
  | succ m ih =>
    rw [show 2*(m+1) = (2*m+1)+1 by omega, Nat.factorial_succ (2*m+1),
      Nat.factorial_succ (2*m), Nat.cast_mul, Nat.cast_mul,
      risingQ_succ, pow_succ, Nat.factorial_succ m, Nat.cast_mul]
    push_cast
    linear_combination (4*(1/2+(m : ℚ))*((m : ℚ)+1))*ih

theorem risingQ_three_half_factorials (m : ℕ) :
    risingQ (3/2) m * (4 : ℚ)^m * m.factorial = ((2*m+1).factorial : ℚ) := by
  calc
    _ = (2*(m : ℚ)+1)*(risingQ (1/2) m * (4 : ℚ)^m * m.factorial) := by
      rw [risingQ_three_half]
      ring
    _ = _ := by
      rw [risingQ_half_factorials, Nat.factorial_succ, Nat.cast_mul]
      push_cast
      rfl

theorem odd_layer_double (m d : ℕ) (hd : d % 2 = 1) (s : ℕ) (hs : s ≤ 1) :
    (((2*m+s)/d : ℕ) : ℤ) = 2*(m/d : ℕ) + (if 2*(m%d)+s < d then 0 else 1) := by
  have hdpos : 0 < d := by omega
  let r := m % d
  let q := m / d
  have hr : r < d := Nat.mod_lt _ hdpos
  have hm : m = r+d*q := (Nat.mod_add_div m d).symm
  have h : (2*m+s)/d = (2*r+s)/d+2*q := by
    rw [show 2*m+s = 2*r+s+d*(2*q) by rw [hm]; ring,
      Nat.add_mul_div_left _ _ hdpos]
  change (((2*m+s)/d : ℕ) : ℤ) = 2*(q : ℤ)+(if 2*r+s < d then 0 else 1)
  rw [h]
  split
  · rw [Nat.div_eq_of_lt (by assumption : 2*r+s < d)]
    omega
  · rw [Nat.div_eq_of_lt_le (by omega : 1*d ≤ 2*r+s) (by omega : 2*r+s < (1+1)*d)]
    omega

theorem odd_val_two (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) :
    padicValRat p (2 : ℚ) = 0 := by
  have hnd : ¬p ∣ 2 := fun h => ((Nat.dvd_prime Nat.prime_two).mp h).elim hp.ne_one hodd
  change padicValRat p ((2 : ℕ) : ℚ) = 0
  rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hnd]
  rfl

theorem odd_val_four (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) :
    padicValRat p (4 : ℚ) = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [show (4 : ℚ) = (2 : ℚ)^2 by norm_num, padicValRat.pow, odd_val_two p hp hodd]
  simp

theorem odd_val_risingQ (p m : ℕ) (hp : p.Prime) (hodd : p ≠ 2) :
    (padicValRat p (risingQ (1/2) m) =
      padicValRat p ((2*m).factorial : ℚ) - padicValRat p (m.factorial : ℚ)) ∧
    (padicValRat p (risingQ (3/2) m) =
      padicValRat p ((2*m+1).factorial : ℚ) - padicValRat p (m.factorial : ℚ)) := by
  let : Fact p.Prime := ⟨hp⟩
  have hf : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hpow : (4 : ℚ)^m ≠ 0 := by positivity
  have eval (q : ℚ) (hq : 0 < q) (k : ℕ)
      (h : risingQ q m * (4 : ℚ)^m * m.factorial = (k.factorial : ℚ)) :
      padicValRat p (risingQ q m) =
        padicValRat p (k.factorial : ℚ) - padicValRat p (m.factorial : ℚ) := by
    have hr := (risingQ_pos _ hq m).ne'
    have he := congrArg (padicValRat p) h
    rw [padicValRat.mul (mul_ne_zero hr hpow) hf, padicValRat.mul hr hpow,
      padicValRat.pow, odd_val_four p hp hodd, mul_zero, add_zero] at he
    omega
  exact ⟨eval _ (by norm_num) _ (risingQ_half_factorials m),
    eval _ (by norm_num) _ (risingQ_three_half_factorials m)⟩

theorem odd_layer_rising (m d : ℕ) (hd : d % 2 = 1) :
    (((2*m)/d : ℕ) : ℤ) - (m/d : ℕ) = ((m+(d-1)/2)/d : ℕ) ∧
    (((2*m+1)/d : ℕ) : ℤ) - (m/d : ℕ) = ((m+(d+1)/2)/d : ℕ) := by
  have hdpos : 0 < d := by omega
  let r := m % d
  let q := m / d
  have hr : r < d := Nat.mod_lt _ hdpos
  have hm : m = r+d*q := (Nat.mod_add_div m d).symm
  have hshift (c : ℕ) : (m+c)/d = (r+c)/d+q := by
    rw [show m+c = r+c+d*q by rw [hm]; ring, Nat.add_mul_div_left _ _ hdpos]
  have h (s c : ℕ) (hs : s ≤ 1) (hc : 2*c+1 = d+2*s) :
      (((2*m+s)/d : ℕ) : ℤ) - (m/d : ℕ) = ((m+c)/d : ℕ) := by
    rw [odd_layer_double m d hd s hs, hshift]
    change 2*(q : ℤ) + (if 2*r+s < d then 0 else 1) - (q : ℤ) = _
    split
    · rw [Nat.div_eq_of_lt (by omega : r+c < d)]
      omega
    · rw [Nat.div_eq_of_lt_le (by omega : 1*d ≤ r+c) (by omega : r+c < (1+1)*d)]
      omega
  constructor
  · simpa only [Nat.add_zero] using h 0 ((d-1)/2) (by omega) (by omega)
  · exact h 1 ((d+1)/2) (by omega) (by omega)

theorem val_dClosed (n j p : ℕ) (hp : p.Prime) (hj : j ≤ 2*n) :
    padicValRat p (dClosed n j) =
      (multiplicity p ((2*n).choose j) : ℤ) +
        2*(padicValRat p ((2*n).factorial : ℚ) -
          padicValRat p ((2*n+1-j).factorial : ℚ) +
          padicValRat p (risingQ (3/2) (3*n-j)) -
          3*padicValRat p (risingQ (1/2) n)) := by
  let : Fact p.Prime := ⟨hp⟩
  have hfact (m : ℕ) : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hhalf : risingQ (1/2) n ≠ 0 := (risingQ_pos _ (by norm_num) _).ne'
  have hthree : risingQ (3/2) (3*n-j) ≠ 0 := (risingQ_pos _ (by norm_num) _).ne'
  have hchoose : ((2*n).choose j : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  have hsign : -(-1 : ℚ)^j ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ (by norm_num))
  have hdiv : ((2*n).factorial : ℚ) / ((2*n+1-j).factorial : ℚ) ≠ 0 :=
    div_ne_zero (hfact _) (hfact _)
  have hG : ((2*n).factorial : ℚ) / ((2*n+1-j).factorial : ℚ) *
      risingQ (3/2) (3*n-j) / risingQ (1/2) n ^ 3 ≠ 0 :=
    div_ne_zero (mul_ne_zero hdiv hthree) (pow_ne_zero _ hhalf)
  unfold dClosed
  rw [padicValRat.mul (mul_ne_zero hsign hchoose) (pow_ne_zero _ hG),
    padicValRat.mul hsign hchoose, padicValRat.neg, padicValRat.pow, padicValRat.neg,
    padicValRat.one, padicValRat.pow, padicValRat.of_nat,
    padicValRat.div (mul_ne_zero hdiv hthree) (pow_ne_zero _ hhalf),
    padicValRat.mul hdiv hthree, padicValRat.div (hfact _) (hfact _),
    padicValRat.pow]
  ring

/-- Equation (10), zero treated separately. -/
theorem odd_coeff_valuation (n j p : ℕ) (hn : 1 ≤ n) (hj : j ≤ 2*n)
    (hp : p.Prime) (hodd : p ≠ 2) :
    (M n).coeff j = 0 ∨
    -2*(∑ k ∈ Finset.range (Nat.log p (2*n)+1),
      (((2*n / p^(k+1)) % 2 : ℕ) : ℤ)) ≤ padicValRat p ((M n).coeff j) := by
  right
  let : Fact p.Prime := ⟨hp⟩
  rw [minor_closed n j hn hj]
  let B := Nat.log p (6*n+3)+1
  let F (m : ℕ) := ∑ k ∈ Finset.range B, ((m / p^(k+1) : ℕ) : ℤ)
  have hf (m : ℕ) (hm : m ≤ 6*n+3) : padicValRat p (m.factorial : ℚ) = F m :=
    val_factorial_layers p m B hp ((Nat.log_mono_right hm).trans (Nat.le_succ _))
  have g₁ := (odd_val_risingQ p n hp hodd).1
  have g₂ := (odd_val_risingQ p (3*n-j) hp hodd).2
  rw [hf _ (by omega), hf _ (by omega)] at g₁ g₂
  have hval : padicValRat p (dClosed n j) =
      (multiplicity p ((2*n).choose j) : ℤ) + 2*(F (2*n)-F (2*n+1-j) +
       (F (2*(3*n-j)+1)-F (3*n-j))-3*(F (2*n)-F n)) := by
    rw [val_dClosed n j p hp hj, g₁, g₂, hf _ (by omega), hf _ (by omega)]
  let eps (k : ℕ) : ℤ := (((2*n / p^(k+1)) % 2 : ℕ) : ℤ)
  have hlayer (k : ℕ) :
      -eps k ≤
        ((2*n / p^(k+1) : ℕ) : ℤ) - ((2*n+1-j)/p^(k+1) : ℕ) +
        ((((2*(3*n-j)+1)/p^(k+1) : ℕ) : ℤ) - ((3*n-j)/p^(k+1) : ℕ)) -
        3*(((2*n/p^(k+1) : ℕ) : ℤ) - (n/p^(k+1) : ℕ)) := by
    let d := p^(k+1)
    have hpodd : p % 2 = 1 := by
      obtain ⟨u,hu⟩ := hp.odd_of_ne_two hodd
      omega
    have hd : d % 2 = 1 := by simp [d, Nat.pow_mod, hpodd]
    change -eps k ≤ ((2*n/d : ℕ) : ℤ) - ((2*n+1-j)/d : ℕ) +
        ((((2*(3*n-j)+1)/d : ℕ) : ℤ) - ((3*n-j)/d : ℕ)) -
        3*(((2*n/d : ℕ) : ℤ) - (n/d : ℕ))
    rw [(odd_layer_rising n d hd).1, (odd_layer_rising (3*n-j) d hd).2]
    have hfloor : (2*n+1-j)/d + (n+(d-1)/2)/d ≤
        ((2*n+1-j)+(n+(d-1)/2))/d := Nat.div_add_div_le_add_div
    have hs : (2*n+1-j)+(n+(d-1)/2) = (3*n-j)+(d+1)/2 := by omega
    rw [hs] at hfloor
    have hh := odd_layer_floor_parity n d hd
    change ((2*n/d : ℕ) : ℤ) - 2*((n+(d-1)/2)/d : ℕ) = -eps k at hh
    omega
  have hsum := Finset.sum_le_sum (fun k (_ : k ∈ Finset.range B) => hlayer k)
  simp only [Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum] at hsum
  change -(∑ k ∈ Finset.range B, eps k) ≤ F (2*n)-F (2*n+1-j) +
    (F (2*(3*n-j)+1)-F (3*n-j))-3*(F (2*n)-F n) at hsum
  have heps : (∑ k ∈ Finset.range (Nat.log p (2*n)+1), eps k) =
      ∑ k ∈ Finset.range B, eps k := by
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ
      (Nat.log_mono_right (by omega))))
    intro k _ hk
    have he : Nat.log p (2*n)+1 ≤ k := Nat.le_of_not_gt fun h => hk (Finset.mem_range.mpr h)
    have hlt := (Nat.lt_pow_succ_log_self hp.one_lt (2*n)).trans_le
      (Nat.pow_le_pow_right hp.pos (show (Nat.log p (2*n)).succ ≤ k+1 by omega))
    simp only [eps, Nat.div_eq_of_lt hlt, Nat.zero_mod, Nat.cast_zero]
  change -2*(∑ k ∈ Finset.range (Nat.log p (2*n)+1), eps k) ≤ _
  rw [heps, hval]
  omega

theorem odd_val_t (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) :
    padicValRat p t = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [show t = ((4 : ℚ)^2)⁻¹ by norm_num [t], padicValRat.inv,
    padicValRat.pow, odd_val_four p hp hodd]
  simp

theorem odd_val_a_lower (p m B : ℕ) (hp : p.Prime) (hodd : p ≠ 2)
    (hB : Nat.log p (2*m+1) ≤ B) :
    -2*(B : ℤ) ≤ padicValRat p (a m) := by
  let : Fact p.Prime := ⟨hp⟩
  have hf : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hr : risingQ (3/2) m ≠ 0 := (risingQ_pos _ (by norm_num) _).ne'
  have hs : ∀ k ∈ Finset.range B,
      (((2*m+1)/p^(k+1) : ℕ) : ℤ) ≤ 2*((m/p^(k+1) : ℕ) : ℤ)+1 := by
    intro k _
    have hpodd : p % 2 = 1 := by
      obtain ⟨u,hu⟩ := hp.odd_of_ne_two hodd
      omega
    have hd : p^(k+1) % 2 = 1 := by simp [Nat.pow_mod, hpodd]
    rw [odd_layer_double m _ hd 1 (by omega)]
    split <;> omega
  have hsum := Finset.sum_le_sum hs
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one] at hsum
  unfold a
  rw [padicValRat.pow, padicValRat.div hf hr, (odd_val_risingQ p m hp hodd).2,
    val_factorial_layers p (2*m+1) B hp hB,
    val_factorial_layers p m B hp ((Nat.log_mono_right (by omega)).trans hB)]
  omega

theorem odd_common_denominator_bound (n p bM bA : ℕ) (hn : 1 ≤ n) (hp : p.Prime)
    (hodd : p ≠ 2)
    (hM : ∀ j ≤ 2*n, -(bM : ℤ) ≤ padicValRat p ((M n).coeff j))
    (hA : ∀ m ≤ 2*n, -(bA : ℤ) ≤ padicValRat p (a m)) :
    padicValNat p (e n) ≤ bM+bA := by
  let : Fact p.Prime := ⟨hp⟩
  have ht : t ≠ 0 := by norm_num [t]
  have hv (q : ℚ) (j : ℕ) :
      padicValRat p (q*t^j) = padicValRat p q := by
    by_cases hq : q = 0
    · rw [hq, zero_mul]
    rw [padicValRat.mul hq (pow_ne_zero _ ht), padicValRat.pow, odd_val_t p hp hodd,
      mul_zero, add_zero]
  have hM' (j : ℕ) (hj : j ≤ 2*n) :
      -(bM : ℤ) ≤ padicValRat p ((M n).coeff j * t^j) := by
    rw [hv]
    exact hM j hj
  have hG (m : ℕ) (hm : m ≤ 2*n) : -(bA : ℤ) ≤ padicValRat p (g m * t^m) := by
    rw [hv, g, padicValRat.mul (by positivity) (a_pos m).ne',
      show (m+3/4 : ℚ) = ((4*m+3 : ℕ) : ℚ)/4 by push_cast; ring,
      padicValRat.div (by positivity) (by norm_num), odd_val_four p hp hodd, sub_zero,
      padicValRat.of_nat]
    have := hA m hm
    omega
  have hme := valuation_eval_lower p (2*n) (M n) t (minor_degree n) bM hM'
  have hwe := valuation_eval_lower p (2*n) (W n) t (W_degree n hn) (bM+bA)
    (fun j hj => W_scaled_valuation_lower p n j hn hj bM bA hM' hG)
  have hmul (q : ℚ) (hq : 0 ≤ padicValRat p q) :
      -((bM+bA : ℕ) : ℤ) ≤ padicValRat p (q*(M n).eval t) := by
    by_cases hq0 : q = 0
    · rw [hq0, zero_mul, padicValRat.zero]
      omega
    by_cases hm0 : (M n).eval t = 0
    · rw [hm0, mul_zero, padicValRat.zero]
      omega
    rw [padicValRat.mul hq0 hm0]
    omega
  apply common_denominator_of_evaluations p n hp (bM+bA) hwe
  · exact hmul 4 (by rw [odd_val_four p hp hodd])
  · apply hmul
    rw [show (15/4 : ℚ) = ((15 : ℕ) : ℚ)/4 by norm_num,
      padicValRat.div (by norm_num) (by norm_num), odd_val_four p hp hodd, sub_zero,
      padicValRat.of_nat]
    positivity

theorem small_odd_denominator (n p : ℕ) (hn : 1 ≤ n) (hp : p.Prime) (hodd : p ≠ 2) :
    padicValNat p (e n) ≤ 2*Nat.log p (2*n) + 2*Nat.log p (4*n+1) := by
  apply odd_common_denominator_bound n p _ _ hn hp hodd
  · intro j hj
    rcases odd_coeff_valuation n j p hn hj hp hodd with he | he
    · rw [he, padicValRat.zero]
      omega
    have hsum : (∑ k ∈ Finset.range (Nat.log p (2*n)+1), (((2*n/p^(k+1))%2 : ℕ) : ℤ)) ≤
        (Nat.log p (2*n) : ℤ) := by
      rw [Finset.sum_range_succ]
      have hlt := Nat.lt_pow_succ_log_self hp.one_lt (2*n)
      rw [Nat.div_eq_of_lt hlt]
      simp only [Nat.zero_mod, Nat.cast_zero, add_zero]
      calc
        _ ≤ ∑ k ∈ Finset.range (Nat.log p (2*n)), (1 : ℤ) :=
          Finset.sum_le_sum (fun k _ => by omega)
        _ = _ := by simp
    omega
  · intro m hm
    push_cast
    exact odd_val_a_lower p m _ hp hodd (Nat.log_mono_right (by omega))

theorem large_prime_denominator (n p : ℕ) (hn : 1 ≤ n) (hp : p.Prime)
    (hodd : p ≠ 2) (hlarge : 6*n+3 < p^2) (hupper : p ≤ 2*n+1) :
    padicValNat p (e n) ≤ 2 + 2*((2*n/p)%2) := by
  rw [add_comm]
  apply odd_common_denominator_bound n p _ _ hn hp hodd
  · intro j hj
    rcases odd_coeff_valuation n j p hn hj hp hodd with he | he
    · rw [he, padicValRat.zero]
      omega
    have hlog : Nat.log p (2*n) ≤ 1 :=
      Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow' (by decide : (2 : ℕ) ≠ 0) (show 2*n < p^2 by omega))
    have hsum : (∑ k ∈ Finset.range (Nat.log p (2*n)+1), (((2*n/p^(k+1))%2 : ℕ) : ℤ)) =
        (((2*n/p)%2 : ℕ) : ℤ) := by
      rcases (show Nat.log p (2*n) = 0 ∨ Nat.log p (2*n) = 1 by omega) with h0 | h1
      · simp only [h0, zero_add, Finset.sum_range_one, pow_one]
      · rw [h1, Finset.sum_range_succ, Finset.sum_range_one, pow_one]
        norm_num [Nat.div_eq_of_lt (show 2*n < p^2 by omega)]
    rw [hsum] at he
    omega
  · intro m hm
    exact odd_val_a_lower p m 1 hp hodd
      (Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow' (by decide : (2 : ℕ) ≠ 0) (show 2*m+1 < p^2 by omega)))

/-- If p exceeds all the factors of m!, the factorial is a p-adic unit. -/
theorem val_factorial_of_lt_prime (p m : ℕ) (hp : p.Prime) (hm : m < p) :
    padicValRat p (m.factorial : ℚ) = 0 := by
  have hlog : Nat.log p m ≤ 0 := Nat.le_of_lt_succ
    (Nat.log_lt_of_lt_pow' (by decide : (1 : ℕ) ≠ 0) (by simpa only [pow_one] using hm))
  simp [val_factorial_layers p m 0 hp hlog]

theorem odd_val_risingQ_mono (p d : ℕ) (hp : p.Prime) (hodd : p ≠ 2)
    (hd : 0 < d) : Monotone (fun m => padicValRat p (risingQ ((d : ℚ)/2) m)) := by
  let : Fact p.Prime := ⟨hp⟩
  apply monotone_nat_of_le_succ
  intro m
  have hpos : (0 : ℚ) < (d : ℚ)/2 := by positivity
  have he : (d : ℚ)/2 + m = ((d+2*m : ℕ) : ℚ)/2 := by push_cast; ring
  rw [risingQ_succ, padicValRat.mul (risingQ_pos _ hpos _).ne' (by positivity),
    he, padicValRat.div (by positivity) (by norm_num), odd_val_two p hp hodd, sub_zero,
    padicValRat.of_nat]
  omega

/-- At primes above the support cutoff, the half-integer prefix in each
convolution term is covered by the longer rising factorial in the minor. -/
theorem denominator_prime_support (n p : ℕ) (hn : 1 ≤ n)
    (hp : p.Prime) (hlarge : 2*n+1 < p) : padicValNat p (e n) = 0 := by
  have hodd : p ≠ 2 := by omega
  let : Fact p.Prime := ⟨hp⟩
  have ht : t ≠ 0 := by norm_num [t]
  have hshift (q : ℚ) (j : ℕ) :
      padicValRat p (q*t^j) = padicValRat p q := by
    by_cases hq : q = 0
    · rw [hq, zero_mul]
    rw [padicValRat.mul hq (pow_ne_zero _ ht), padicValRat.pow, odd_val_t p hp hodd,
      mul_zero, add_zero]
  have hhalf : padicValRat p (risingQ (1/2) n) = 0 := by
    rw [(odd_val_risingQ p n hp hodd).1, val_factorial_of_lt_prime p _ hp (by omega),
      val_factorial_of_lt_prime p _ hp (by omega), sub_self]
  have hcoeff (j : ℕ) (hj : j ≤ 2*n) :
      padicValRat p ((M n).coeff j * t^j) =
        (multiplicity p ((2*n).choose j) : ℤ) + 2*padicValRat p (risingQ (3/2) (3*n-j)) := by
    rw [hshift, minor_closed n j hn hj, val_dClosed n j p hp hj, hhalf,
      val_factorial_of_lt_prime p _ hp (by omega),
      val_factorial_of_lt_prime p _ hp (by omega)]
    ring
  have hmono : Monotone (fun m => padicValRat p (risingQ (3/2) m)) :=
    odd_val_risingQ_mono p 3 hp hodd (by omega)
  have hM (j : ℕ) (hj : j ≤ 2*n) : (0 : ℤ) ≤ padicValRat p ((M n).coeff j * t^j) := by
    rw [hcoeff j hj]
    have h := hmono (Nat.zero_le (3*n-j))
    change padicValRat p (risingQ (3/2) 0) ≤ _ at h
    rw [show risingQ (3/2) 0 = 1 by simp [risingQ], padicValRat.one] at h
    change (0 : ℤ) ≤ padicValRat p (risingQ (3/2) (3*n-j)) at h
    omega
  have hG (m : ℕ) (hm : m ≤ 2*n) :
      -2*padicValRat p (risingQ (3/2) m) ≤ padicValRat p (g m * t^m) := by
    rw [hshift, g, padicValRat.mul (by positivity) (a_pos m).ne',
      show (m+3/4 : ℚ) = ((4*m+3 : ℕ) : ℚ)/4 by push_cast; ring,
      padicValRat.div (by positivity) (by norm_num), odd_val_four p hp hodd, sub_zero,
      padicValRat.of_nat, a, padicValRat.pow,
      padicValRat.div (by exact_mod_cast Nat.factorial_ne_zero m)
        (risingQ_pos _ (by norm_num) _).ne',
      val_factorial_of_lt_prime p _ hp (by omega)]
    omega
  have hW (k : ℕ) (hk : k ≤ 2*n) : (0 : ℤ) ≤ padicValRat p ((W n).coeff k * t^k) := by
    rw [W_scaled_coeff n k hn hk, padicValRat.neg]
    by_cases hz : ∑ j ∈ Finset.range (k+1),
        ((M n).coeff j * t^j) * (g (k-j) * t^(k-j)) = 0
    · rw [hz, padicValRat.zero]
    apply sum_valuation_lower p _ _ _ _ hz
    intro j hj hj0
    have hjk := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [padicValRat.mul (left_ne_zero_of_mul hj0) (right_ne_zero_of_mul hj0),
      hcoeff j (hjk.trans hk)]
    have h := hmono (show k-j ≤ 3*n-j by omega)
    change padicValRat p (risingQ (3/2) (k-j)) ≤
      padicValRat p (risingQ (3/2) (3*n-j)) at h
    have ha := hG (k-j) (by omega)
    omega
  have hme := valuation_eval_lower p (2*n) (M n) t (minor_degree n) 0 (by simpa using hM)
  have hwe := valuation_eval_lower p (2*n) (W n) t (W_degree n hn) 0 (by simpa using hW)
  have mul_bound (q : ℚ) (hq : 0 ≤ padicValRat p q) :
      -(0 : ℤ) ≤ padicValRat p (q*(M n).eval t) := by
    by_cases hq0 : q = 0
    · simp [hq0]
    by_cases hm0 : (M n).eval t = 0
    · simp [hm0]
    rw [padicValRat.mul hq0 hm0]
    omega
  apply Nat.eq_zero_of_le_zero
  apply common_denominator_of_evaluations p n hp 0 hwe
  · exact mul_bound 4 (by rw [odd_val_four p hp hodd])
  · apply mul_bound
    rw [show (15/4 : ℚ) = ((15 : ℕ) : ℚ)/4 by norm_num,
      padicValRat.div (by norm_num) (by norm_num), odd_val_four p hp hodd, sub_zero,
      padicValRat.of_nat]
    positivity

end CentralBinomial

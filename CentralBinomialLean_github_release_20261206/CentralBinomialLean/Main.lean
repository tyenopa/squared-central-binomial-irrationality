import CentralBinomialLean.Remainder

/-! M0 statement lock. Only Mathlib standard definitions in the theorem type.
No custom definition or additional hypothesis in the statement. -/
theorem irrational_sum_inv_centralBinom_sq :
    Irrational (∑' m : ℕ, ((Nat.centralBinom m : ℝ) ^ 2)⁻¹) := by
  change Irrational CentralBinomial.targetSum
  rintro ⟨q, hq⟩
  have hD_pos : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
  have hq_mul : (q.den : ℝ) * CentralBinomial.targetSum = (q.num : ℝ) := by
    rw [← hq, Rat.cast_def]
    field_simp [hD_pos.ne']
  have hdec := Metric.tendsto_atTop.mp CentralBinomial.integer_forms_decay (1 / (q.den : ℝ)) (by positivity)
  obtain ⟨N, hN⟩ := hdec
  have hzero : ∀ r : ℕ, max 3 (N + 1) ≤ r → CentralBinomial.L (2 ^ (r - 1)) = 0 := by
    intro r hr
    set n : ℕ := 2 ^ (r - 1)
    have hn_ge : N ≤ n := by
      have h1 : r - 1 < 2 ^ (r - 1) := Nat.lt_two_pow_self
      omega
    have hlt : |(CentralBinomial.e n : ℝ) * CentralBinomial.L n| < 1 / (q.den : ℝ) := by
      simpa [Real.dist_eq, abs_abs] using hN n hn_ge
    obtain ⟨u, v, hu, hv⟩ := CentralBinomial.integral_linear_form n
    have huR : (CentralBinomial.e n : ℝ) * (CentralBinomial.U n : ℝ) = (u : ℝ) := by
      exact_mod_cast hu
    have hvR : (CentralBinomial.e n : ℝ) * (CentralBinomial.Vstar n : ℝ) = (v : ℝ) := by
      exact_mod_cast hv
    have hint_eq : (q.den : ℝ) * ((CentralBinomial.e n : ℝ) * CentralBinomial.L n) =
        (((q.den : ℤ) * u + v * q.num : ℤ) : ℝ) := by
      unfold CentralBinomial.L
      push_cast
      calc (q.den : ℝ) * ((CentralBinomial.e n : ℝ) * ((CentralBinomial.U n : ℝ) +
              (CentralBinomial.Vstar n : ℝ) * CentralBinomial.targetSum))
          = (q.den : ℝ) * ((CentralBinomial.e n : ℝ) * (CentralBinomial.U n : ℝ)) +
              ((CentralBinomial.e n : ℝ) * (CentralBinomial.Vstar n : ℝ)) *
                ((q.den : ℝ) * CentralBinomial.targetSum) := by ring
        _ = (q.den : ℝ) * (u : ℝ) + (v : ℝ) * (q.num : ℝ) := by rw [huR, hvR, hq_mul]
    have habs_lt1 : |(((q.den : ℤ) * u + v * q.num : ℤ) : ℝ)| < 1 := by
      rw [← hint_eq, abs_mul, abs_of_pos hD_pos]
      have := mul_lt_mul_of_pos_left hlt hD_pos
      rwa [mul_one_div_cancel hD_pos.ne'] at this
    have hz_int : ((q.den : ℤ) * u + v * q.num : ℤ) = 0 := by
      have h1 : (|((q.den : ℤ) * u + v * q.num : ℤ)| : ℝ) < (1 : ℤ) := by
        simpa [Int.cast_abs] using habs_lt1
      have h2 : |((q.den : ℤ) * u + v * q.num : ℤ)| < 1 := by exact_mod_cast h1
      exact Int.abs_lt_one_iff.mp h2
    have hprod0 : (q.den : ℝ) * ((CentralBinomial.e n : ℝ) * CentralBinomial.L n) = 0 := by
      rw [hint_eq, hz_int, Int.cast_zero]
    have he_pos : (0 : ℝ) < (CentralBinomial.e n : ℝ) := by
      unfold CentralBinomial.e
      exact Nat.cast_pos.mpr (Nat.lcm_pos (CentralBinomial.U n).pos (CentralBinomial.Vstar n).pos)
    rcases mul_eq_zero.mp hprod0 with hD0 | heL0
    · linarith
    · rcases mul_eq_zero.mp heL0 with he0 | hL0
      · linarith
      · exact hL0
  set r1 : ℕ := max 3 (N + 1)
  set r2 : ℕ := r1 + 1
  have h1 : CentralBinomial.L (2 ^ (r1 - 1)) = 0 := hzero r1 le_rfl
  have h2 : CentralBinomial.L (2 ^ (r2 - 1)) = 0 := hzero r2 (by omega)
  have heq : r1 = r2 :=
    CentralBinomial.dyadic_zero_unique r1 r2 (by omega) (by omega) h1 h2
  omega

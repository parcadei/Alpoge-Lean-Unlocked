module
public import P.RationalFiberCardBound_M40494

public section

namespace Corollaries_1.PrimeWeights_3

open AbcStatement_1 Finset

private theorem pair_indices_coprime {A B : ℤ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hD : weierstrass_invariant A B ≠ 0) :
    0 < (integer_pair_indices A B).1 ∧ 0 < (integer_pair_indices A B).2 ∧
      (integer_pair_indices A B).1.Coprime (integer_pair_indices A B).2 := by
  have h_lt_593 : 0 < integer_pair_bound_2 A B :=
    Nat.gcd_pos_of_pos_left _ (by have := Int.natAbs_pos.mpr hA; positivity)
  have hu : ((integer_pair_bound_2 A B : ℕ) : ℤ) ∣ 4 * A ^ 3 := Int.ofNat_dvd_left.mpr (by
    simpa [integer_pair_bound_2, Int.natAbs_mul, Int.natAbs_pow] using Nat.gcd_dvd_left _ _)
  have wed_100 : ((integer_pair_bound_2 A B : ℕ) : ℤ) ∣ 27 * B ^ 2 := Int.ofNat_dvd_left.mpr (by
    simpa [integer_pair_bound_2, Int.natAbs_mul, Int.natAbs_pow] using Nat.gcd_dvd_right _ _)
  have hu' : left_integer_parameter A B * integer_pair_bound_2 A B = 4 * A ^ 3 := Int.ediv_mul_cancel hu
  have hv' : right_integer_parameter A B * integer_pair_bound_2 A B = 27 * B ^ 2 := Int.ediv_mul_cancel wed_100
  have hw' : integer_pair_weight_1 A B * integer_pair_bound_2 A B = weierstrass_invariant A B := by
    rw [integer_pair_weight_1, add_mul, hu', hv', weierstrass_invariant]
  have hu0 : left_integer_parameter A B ≠ 0 := fun h ↦ hA (by simpa [h] using hu'.symm)
  have height_cons_one_le_sum : right_integer_parameter A B ≠ 0 := fun h ↦ hB (by simpa [h] using hv'.symm)
  have hw0 : integer_pair_weight_1 A B ≠ 0 := fun h ↦ hD (by simpa [h] using hw'.symm)
  have hua : (left_integer_parameter A B).natAbs = 4 * A.natAbs ^ 3 / integer_pair_bound_2 A B := by
    refine (Nat.div_eq_of_eq_mul_left h_lt_593 ?_).symm
    simpa [Int.natAbs_mul, Int.natAbs_pow] using (congrArg Int.natAbs hu').symm
  have hva : (right_integer_parameter A B).natAbs = 27 * B.natAbs ^ 2 / integer_pair_bound_2 A B := by
    refine (Nat.div_eq_of_eq_mul_left h_lt_593 ?_).symm
    simpa [Int.natAbs_mul, Int.natAbs_pow] using (congrArg Int.natAbs hv').symm
  have huv : IsCoprime (left_integer_parameter A B) (right_integer_parameter A B) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd, hua, hva]
    exact Nat.coprime_div_gcd_div_gcd h_lt_593
  obtain ⟨x, y, hxy⟩ := huv
  have hwu : IsCoprime (integer_pair_weight_1 A B) (left_integer_parameter A B) :=
    ⟨y, x - y, by rw [integer_pair_weight_1]; linear_combination hxy⟩
  have hvw : IsCoprime (right_integer_parameter A B) (integer_pair_weight_1 A B) :=
    ⟨y - x, x, by rw [integer_pair_weight_1]; linear_combination hxy⟩
  have hcop : ∀ {m k : ℤ}, IsCoprime m k → m.natAbs.Coprime k.natAbs :=
    fun h ↦ Int.isCoprime_iff_gcd_eq_one.mp h
  unfold integer_pair_indices
  split_ifs
  · exact ⟨Int.natAbs_pos.mpr hu0, Int.natAbs_pos.mpr height_cons_one_le_sum, hcop ⟨x, y, hxy⟩⟩
  · exact ⟨Int.natAbs_pos.mpr hw0, Int.natAbs_pos.mpr hu0, hcop hwu⟩
  · exact ⟨Int.natAbs_pos.mpr height_cons_one_le_sum, Int.natAbs_pos.mpr hw0, hcop hvw⟩

private theorem one_le_natural_radical (m : ℕ) : 1 ≤ naturalRadical_1 m :=
  Finset.prod_pos fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).pos

private theorem one_le_pair_height (A B : ℤ) : 1 ≤ integral_height A B :=
  Finset.prod_pos fun _ hp ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

private theorem mul_inverse_sixth_le_scaled_power {c H : ℝ} (hc : 0 < c) (hH : 1 ≤ H) (h_mem_1800 : c ≤ 31 * H) :
    c * H ^ (-(1 : ℝ) / 6) ≤ 31 * c ^ ((5 : ℝ) / 6) := by
  have h_ne_zero_173 : 0 < H := one_pos.trans_le hH
  have hsplit : c = c ^ ((5 : ℝ) / 6) * c ^ ((1 : ℝ) / 6) := by
    rw [← Real.rpow_add hc]; norm_num
  have h31 : (31 : ℝ) ^ ((1 : ℝ) / 6) ≤ 31 :=
    Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
  have h_loc_21023 : c ^ ((1 : ℝ) / 6) ≤ 31 * H ^ ((1 : ℝ) / 6) :=
    calc c ^ ((1 : ℝ) / 6) ≤ (31 * H) ^ ((1 : ℝ) / 6) := by gcongr
      _ = 31 ^ ((1 : ℝ) / 6) * H ^ ((1 : ℝ) / 6) := Real.mul_rpow (by norm_num) h_ne_zero_173.le
      _ ≤ 31 * H ^ ((1 : ℝ) / 6) := by gcongr
  have h_mem_1847 : H ^ ((1 : ℝ) / 6) * H ^ (-(1 : ℝ) / 6) = 1 := by
    rw [← Real.rpow_add h_ne_zero_173]; norm_num
  calc c * H ^ (-(1 : ℝ) / 6)
      = c ^ ((5 : ℝ) / 6) * (c ^ ((1 : ℝ) / 6) * H ^ (-(1 : ℝ) / 6)) := by
        rw [← mul_assoc, ← hsplit]
    _ ≤ c ^ ((5 : ℝ) / 6) * (31 * H ^ ((1 : ℝ) / 6) * H ^ (-(1 : ℝ) / 6)) := by gcongr
    _ = 31 * c ^ ((5 : ℝ) / 6) := by rw [mul_assoc, h_mem_1847]; ring

private theorem arithmetic_factor_le_ninth_power_bound (hPR : computable_finset_estimate) {K : ℕ → ℕ} (hK : effective_finset_bound K)
    {X Z : ℝ} (hX : 1 ≤ X) (int_109 : 1 ≤ Z) {A B : ℤ} (h : model_range_condition X Z A B) :
    (integral_height A B : ℝ) ≤ combined_arithmetic_bound * prime_threshold_2 K * X ^ 9 := by
  obtain ⟨h_loc_10644, hA, hB, hD, hN, hH⟩ := h
  obtain ⟨ha, hb, hab⟩ := pair_indices_coprime hA hB hD
  obtain ⟨h1, h2⟩ := hPR A B h_loc_10644 hA hB hD
  set a := (integer_pair_indices A B).1
  set b := (integer_pair_indices A B).2
  set c : ℝ := ((a + b : ℕ) : ℝ) with h_arg_3144
  set R : ℝ := (combined_arithmetic_bound : ℝ)
  have hR : 1 ≤ R := by simp [R, combined_arithmetic_bound]
  have hle_101 : 1 ≤ (integer_pair_scale A B : ℝ) := int_109.trans hH
  have hr : 1 ≤ (naturalRadical_1 (a * b * (a + b)) : ℝ) := by exact_mod_cast one_le_natural_radical _
  have hs : 1 ≤ (integral_height A B : ℝ) := by exact_mod_cast one_le_pair_height A B
  have hc : 0 < c := by rw [h_arg_3144]; exact_mod_cast Nat.add_pos_left ha b
  have h_mem_1800 : c ≤ 31 * integer_pair_scale A B := by rw [h_arg_3144]; exact_mod_cast h2
  have ten_101 : 0 ≤ (integer_pair_scale A B : ℝ) ^ (-(1 : ℝ) / 6) := by positivity
  have hrs : (naturalRadical_1 (a * b * (a + b)) : ℝ) * integral_height A B ≤
      R * X * (c * (integer_pair_scale A B : ℝ) ^ (-(1 : ℝ) / 6)) :=
    h1.trans (by rw [← mul_assoc]; gcongr)
  have h_loc_1568 : (naturalRadical_1 (a * b * (a + b)) : ℝ) ≤ 31 * R * X * c ^ ((5 : ℝ) / 6) :=
    calc (naturalRadical_1 (a * b * (a + b)) : ℝ) ≤ (naturalRadical_1 (a * b * (a + b)) : ℝ) * integral_height A B :=
          le_mul_of_one_le_right (by positivity) hs
      _ ≤ R * X * (c * (integer_pair_scale A B : ℝ) ^ (-(1 : ℝ) / 6)) := hrs
      _ ≤ R * X * (31 * c ^ ((5 : ℝ) / 6)) := by
        exact mul_le_mul_of_nonneg_left (mul_inverse_sixth_le_scaled_power hc hle_101 h_mem_1800) (by positivity)
      _ = 31 * R * X * c ^ ((5 : ℝ) / 6) := by ring
  have hL : 1 ≤ 31 * R * X := by nlinarith
  have h_subset_83 : c ≤ prime_threshold_2 K * X ^ 8 :=
    calc c ≤ (K 34 : ℝ) ^ 7 * (31 * R * X) ^ 8 := hK _ hL a b ha hb hab h_loc_1568
      _ = ((K 34 ^ 7 * (31 * combined_arithmetic_bound) ^ 8 : ℕ) : ℝ) * X ^ 8 := by push_cast [R]; ring
      _ ≤ prime_threshold_2 K * X ^ 8 := by
        gcongr; exact_mod_cast le_max_right _ _
  calc (integral_height A B : ℝ) ≤ (naturalRadical_1 (a * b * (a + b)) : ℝ) * integral_height A B :=
        le_mul_of_one_le_left (by positivity) hr
    _ ≤ R * X * (c * (integer_pair_scale A B : ℝ) ^ (-(1 : ℝ) / 6)) := hrs
    _ ≤ R * X * (prime_threshold_2 K * X ^ 8 * 1) := by
        gcongr
        exact Real.rpow_le_one_of_one_le_of_nonpos hle_101 (by norm_num)
    _ = R * prime_threshold_2 K * X ^ 9 := by ring

private theorem log_floor_mul_pow_le_power_bound {P X : ℝ} (hP : 1 ≤ P) (hX : 1 ≤ X) (n : ℕ) :
    1 + Real.log ⌊P * X ^ 9⌋₊ ≤
      (1 + P + 36 * ((n : ℝ) + 1)) * X ^ (1 / (2 * ((n : ℝ) + 1))) := by
  set ε : ℝ := 1 / (2 * ((n : ℝ) + 1)) with h_arg_9815
  have hε : 0 < ε := by positivity
  have h_loc_24386 : 0 < X := one_pos.trans_le hX
  have h_le_8734 : 1 ≤ X ^ ε := Real.one_le_rpow hX hε.le
  have h_loc_19477 : 1 ≤ P * X ^ 9 := one_le_mul_of_one_le_of_one_le hP (one_le_pow₀ hX)
  have h_loc_441 : Real.log ⌊P * X ^ 9⌋₊ ≤ Real.log (P * X ^ 9) := by
    rcases Nat.eq_zero_or_pos ⌊P * X ^ 9⌋₊ with h | h
    · rw [h, Nat.cast_zero, Real.log_zero]; exact Real.log_nonneg h_loc_19477
    · exact Real.log_le_log (by exact_mod_cast h) (Nat.floor_le (by linarith))
  have exh_100 : Real.log (P * X ^ 9) = Real.log P + 9 * Real.log X := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num
  have h_le_3053 : Real.log X ≤ 2 * ((n : ℝ) + 1) * X ^ ε := by
    have h := Real.log_le_rpow_div h_loc_24386.le hε
    rwa [h_arg_9815, div_div_eq_mul_div, div_one, mul_comm, ← h_arg_9815] at h
  have h_le_110 : Real.log P ≤ P := Real.log_le_self (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h_le_8734 (by linarith : (0 : ℝ) ≤ 1 + P),
    mul_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) (by positivity : (0 : ℝ) ≤ X ^ ε)]

theorem finite_log_bound_computability : effective_finset_bound_1 := by
  intro hPR K C hK hT n X Z hX int_109 S hS
  set ε : ℝ := 1 / (2 * ((n : ℝ) + 1)) with h_arg_9815
  set P : ℝ := (combined_arithmetic_bound : ℝ) * prime_threshold_2 K with h_arg_7160
  set N := ⌊P * X ^ 9⌋₊
  set T : ℝ := (affine_index_majorant_product K C n : ℝ) * X ^ (1 + ε) * Z ^ (-(1 : ℝ) / 6) with h_arg_13751
  have hP : 1 ≤ P := by
    refine one_le_mul_of_one_le_of_one_le (by simp [combined_arithmetic_bound]) ?_
    exact_mod_cast one_le_two.trans (le_max_left 2 _)
  have h_loc_24386 : 0 < X := one_pos.trans_le hX
  have hmaps : (S : Set (ℤ × ℤ)).MapsTo (fun q ↦ integral_height q.1 q.2) (Icc 1 N) := fun q hq ↦
    Finset.mem_Icc.mpr ⟨one_le_pair_height _ _, Nat.le_floor (arithmetic_factor_le_ninth_power_bound hPR hK hX int_109 (hS q hq))⟩
  have hlo_133 (s : ℕ) (hs : s ∈ Icc 1 N) :
      ((S.filter (fun q ↦ integral_height q.1 q.2 = s)).card : ℝ) ≤ T / s :=
    hT n X Z hX int_109 s (Finset.mem_Icc.mp hs).1 _ fun q hq ↦
      ⟨hS q (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩
  have adj_101 : 0 ≤ T := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg h_loc_24386.le _))
    (Real.rpow_nonneg (zero_le_one.trans int_109) _)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : X ^ (1 + 1 / ((n : ℝ) + 1)) = X ^ (1 + ε) * X ^ ε := by
    rw [← Real.rpow_add h_loc_24386, h_arg_9815]; congr 1; field_simp; ring
  calc (S.card : ℝ)
      = ∑ s ∈ Icc 1 N, ((S.filter (fun q ↦ integral_height q.1 q.2 = s)).card : ℝ) := by
        rw [card_eq_sum_card_fiberwise hmaps]; push_cast; rfl
    _ ≤ ∑ s ∈ Icc 1 N, T / s := Finset.sum_le_sum hlo_133
    _ = T * harmonic N := by
        rw [harmonic_eq_sum_Icc]; push_cast; simp only [div_eq_mul_inv, Finset.mul_sum]
    _ ≤ T * (1 + Real.log N) := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) adj_101
    _ ≤ T * ((1 + P + 36 * ((n : ℝ) + 1)) * X ^ ε) :=
        mul_le_mul_of_nonneg_left (log_floor_mul_pow_le_power_bound hP hX n) adj_101
    _ = combined_measure_bound K C n * X ^ (1 + 1 / ((n : ℝ) + 1)) * Z ^ (-(1 : ℝ) / 6) := by
        rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, combined_measure_bound, h_arg_13751, h_arg_7160]; push_cast; ring

end Corollaries_1.PrimeWeights_3

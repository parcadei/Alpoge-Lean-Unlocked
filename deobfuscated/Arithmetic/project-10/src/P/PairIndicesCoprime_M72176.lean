module
public import P.RationalFiberCardBound_M40494

public section

namespace Corollaries_1.PrimeWeights_3

open AbcStatement_1

private lemma pair_indices_coprime {A B : ℤ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hD : weierstrass_invariant A B ≠ 0) :
    0 < (integer_pair_indices A B).1 ∧ 0 < (integer_pair_indices A B).2 ∧
      (integer_pair_indices A B).1.Coprime (integer_pair_indices A B).2 := by
  have hg0 : 0 < integer_pair_bound_2 A B := Nat.gcd_pos_of_pos_right _ (by positivity)
  have h_loc_14487 : (4 * A ^ 3).natAbs = 4 * A.natAbs ^ 3 := by simp [Int.natAbs_mul, Int.natAbs_pow]
  have hsq : (27 * B ^ 2).natAbs = 27 * B.natAbs ^ 2 := by simp [Int.natAbs_mul, Int.natAbs_pow]
  have hu : left_integer_parameter A B * integer_pair_bound_2 A B = 4 * A ^ 3 :=
    Int.ediv_mul_cancel (Int.natCast_dvd.mpr (h_loc_14487 ▸ Nat.gcd_dvd_left _ _))
  have wed_100 : right_integer_parameter A B * integer_pair_bound_2 A B = 27 * B ^ 2 :=
    Int.ediv_mul_cancel (Int.natCast_dvd.mpr (hsq ▸ Nat.gcd_dvd_right _ _))
  have hw : integer_pair_weight_1 A B * integer_pair_bound_2 A B = weierstrass_invariant A B := by
    rw [integer_pair_weight_1, add_mul, hu, wed_100, weierstrass_invariant]
  have hu0 : left_integer_parameter A B ≠ 0 := left_ne_zero_of_mul (by rw [hu]; positivity)
  have height_cons_one_le_sum : right_integer_parameter A B ≠ 0 := left_ne_zero_of_mul (by rw [wed_100]; positivity)
  have hw0 : integer_pair_weight_1 A B ≠ 0 := left_ne_zero_of_mul (by rw [hw]; exact hD)
  have hcop : IsCoprime (left_integer_parameter A B) (right_integer_parameter A B) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have h := Int.gcd_mul_right (left_integer_parameter A B) (integer_pair_bound_2 A B) (right_integer_parameter A B)
    rw [hu, wed_100, Int.natAbs_natCast, Int.gcd_eq_natAbs, h_loc_14487, hsq] at h
    exact (Nat.mul_eq_right hg0.ne').mp h.symm
  obtain ⟨x, y, hxy⟩ := hcop
  have hwu : IsCoprime (integer_pair_weight_1 A B) (left_integer_parameter A B) :=
    ⟨y, x - y, by rw [integer_pair_weight_1]; linear_combination hxy⟩
  have hvw : IsCoprime (right_integer_parameter A B) (integer_pair_weight_1 A B) :=
    ⟨y - x, x, by rw [integer_pair_weight_1]; linear_combination hxy⟩
  unfold integer_pair_indices
  split_ifs
  · exact ⟨Int.natAbs_pos.mpr hu0, Int.natAbs_pos.mpr height_cons_one_le_sum,
      Int.isCoprime_iff_nat_coprime.mp ⟨x, y, hxy⟩⟩
  · exact ⟨Int.natAbs_pos.mpr hw0, Int.natAbs_pos.mpr hu0, Int.isCoprime_iff_nat_coprime.mp hwu⟩
  · exact ⟨Int.natAbs_pos.mpr height_cons_one_le_sum, Int.natAbs_pos.mpr hw0, Int.isCoprime_iff_nat_coprime.mp hvw⟩

private lemma integer_pair_indices_pos (hPR : computable_finset_estimate) {K : ℕ → ℕ}
    (hH : effective_finset_bound K) {X Z : ℝ} (hX : 1 ≤ X) (int_109 : 1 ≤ Z) {s : ℕ} (hs : 1 ≤ s)
    {A B : ℤ} (hAB : model_range_condition X Z A B) (hst : integral_height A B = s) :
    0 < (integer_pair_indices A B).1 ∧ 0 < (integer_pair_indices A B).2 ∧
      (integer_pair_indices A B).1.Coprime (integer_pair_indices A B).2 ∧
      (((integer_pair_indices A B).1 + (integer_pair_indices A B).2 : ℕ) : ℝ) ≤ prime_threshold_2 K * X ^ 8 ∧
      (naturalRadical_1 ((integer_pair_indices A B).1 * (integer_pair_indices A B).2 * ((integer_pair_indices A B).1 + (integer_pair_indices A B).2)) :
          ℝ) ≤
        (((integer_pair_indices A B).1 + (integer_pair_indices A B).2 : ℕ) : ℝ) *
          (combined_arithmetic_bound * X * Z ^ (-(1 : ℝ) / 6) / s) := by
  obtain ⟨h_loc_10644, hA, hB, hD, hN, h_mem_1333⟩ := hAB
  obtain ⟨ha, hb, hab⟩ := pair_indices_coprime hA hB hD
  obtain ⟨h1, h2⟩ := hPR A B h_loc_10644 hA hB hD
  rw [hst] at h1
  set a := (integer_pair_indices A B).1
  set b := (integer_pair_indices A B).2
  have h_mem_1800 : ((a + b : ℕ) : ℝ) ≤ 31 * (integer_pair_scale A B : ℝ) := by exact_mod_cast h2
  set r : ℝ := (naturalRadical_1 (a * b * (a + b)) : ℝ)
  set c : ℝ := ((a + b : ℕ) : ℝ) with h_arg_3144
  set H : ℝ := (integer_pair_scale A B : ℝ)
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hc : 0 < c := by rw [h_arg_3144]; exact_mod_cast Nat.add_pos_left ha b
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hR : (1 : ℝ) ≤ combined_arithmetic_bound := by unfold combined_arithmetic_bound; norm_num
  have key : r * s ≤ combined_arithmetic_bound * X * c * H ^ (-(1 : ℝ) / 6) := by
    calc r * s ≤ combined_arithmetic_bound * integer_pair_modulus A B * c * H ^ (-(1 : ℝ) / 6) := h1
      _ ≤ combined_arithmetic_bound * X * c * H ^ (-(1 : ℝ) / 6) := by gcongr
  have h_lt_1242 : 0 < c / 31 := by positivity
  have h_loc_23328 : H ^ (-(1 : ℝ) / 6) ≤ (c / 31) ^ (-(1 : ℝ) / 6) :=
    Real.rpow_le_rpow_of_nonpos h_lt_1242 (by linarith) (by norm_num)
  have h_le_210 : c * (c / 31) ^ (-(1 : ℝ) / 6) ≤ 31 * c ^ ((5 : ℝ) / 6) := by
    calc c * (c / 31) ^ (-(1 : ℝ) / 6)
        = 31 * ((c / 31) ^ (1 : ℝ) * (c / 31) ^ (-(1 : ℝ) / 6)) := by rw [Real.rpow_one]; ring
      _ = 31 * (c / 31) ^ ((5 : ℝ) / 6) := by rw [← Real.rpow_add h_lt_1242]; norm_num
      _ ≤ 31 * c ^ ((5 : ℝ) / 6) := by gcongr; linarith
  have hL : r ≤ 31 * combined_arithmetic_bound * X * c ^ ((5 : ℝ) / 6) := by
    calc r ≤ r * s := le_mul_of_one_le_right hr hs'
      _ ≤ combined_arithmetic_bound * X * c * H ^ (-(1 : ℝ) / 6) := key
      _ ≤ combined_arithmetic_bound * X * (c * (c / 31) ^ (-(1 : ℝ) / 6)) := by
          rw [mul_assoc _ c]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_loc_23328 hc.le) (by positivity)
      _ ≤ combined_arithmetic_bound * X * (31 * c ^ ((5 : ℝ) / 6)) := by gcongr
      _ = 31 * combined_arithmetic_bound * X * c ^ ((5 : ℝ) / 6) := by ring
  have coefficient_norm_4 : (1 : ℝ) ≤ 31 * combined_arithmetic_bound * X := by nlinarith
  refine ⟨ha, hb, hab, ?_, ?_⟩
  · calc c ≤ (K 34 : ℝ) ^ 7 * (31 * combined_arithmetic_bound * X) ^ 8 := hH _ coefficient_norm_4 a b ha hb hab hL
      _ = ((K 34 ^ 7 * (31 * combined_arithmetic_bound) ^ 8 : ℕ) : ℝ) * X ^ 8 := by push_cast; ring
      _ ≤ prime_threshold_2 K * X ^ 8 := by
          gcongr
          unfold prime_threshold_2
          exact_mod_cast le_max_right _ _
  · rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    calc r * s ≤ combined_arithmetic_bound * X * c * H ^ (-(1 : ℝ) / 6) := key
      _ ≤ combined_arithmetic_bound * X * c * Z ^ (-(1 : ℝ) / 6) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) h_mem_1333 (by norm_num))
            (by positivity)
      _ = c * (combined_arithmetic_bound * X * Z ^ (-(1 : ℝ) / 6)) := by ring

private lemma radical_bound_of_number_field_estimate {K : ℕ → ℕ} (hK : number_field_estimate K) (m : ℕ) {X₁ Y : ℝ}
    (hX₁ : 1 ≤ X₁) (hY : 0 < Y) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hc : ((a + b : ℕ) : ℝ) ≤ X₁) (hr : (naturalRadical_1 (a * b * (a + b)) : ℝ) ≤ ((a + b : ℕ) : ℝ) * Y) :
    max 1 Y ≤ max 1 (K m : ℝ) * X₁ ^ (1 / ((m : ℝ) + 1)) * Y := by
  set d : ℝ := 1 / ((m : ℝ) + 1)
  have hd : 0 ≤ d := by positivity
  have h_mem_1673 : 1 ≤ X₁ ^ d := Real.one_le_rpow hX₁ hd
  have hM : 1 ≤ max 1 (K m : ℝ) := le_max_left _ _
  rcases le_total 1 Y with h | h
  · rw [max_eq_right h]
    calc Y = 1 * 1 * Y := by ring
      _ ≤ max 1 (K m : ℝ) * X₁ ^ d * Y := by gcongr
  rw [max_eq_left h]
  set c : ℝ := ((a + b : ℕ) : ℝ) with h_arg_3144
  have hc0 : 0 < c := by rw [h_arg_3144]; exact_mod_cast Nat.add_pos_left ha b
  have habc : c ≤ K m * (naturalRadical_1 (a * b * (a + b)) : ℝ) ^ (1 + d) := hK m a b (a + b) ha hb hab rfl
  have h1 : (naturalRadical_1 (a * b * (a + b)) : ℝ) ^ (1 + d) ≤ (c * Y) ^ (1 + d) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hr (by positivity)
  have h2 : (c * Y) ^ (1 + d) = c * c ^ d * Y ^ (1 + d) := by
    rw [Real.mul_rpow hc0.le hY.le, Real.rpow_add hc0, Real.rpow_one]
  have h3 : Y ^ (1 + d) ≤ Y := by
    calc Y ^ (1 + d) ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hY h (by linarith)
      _ = Y := Real.rpow_one Y
  have h4 : c ^ d ≤ X₁ ^ d := Real.rpow_le_rpow hc0.le hc hd
  have h_le_6180 : (K m : ℝ) ≤ max 1 (K m : ℝ) := le_max_right _ _
  refine le_of_mul_le_mul_left ?_ hc0
  calc c * 1 = c := mul_one c
    _ ≤ K m * (naturalRadical_1 (a * b * (a + b)) : ℝ) ^ (1 + d) := habc
    _ ≤ max 1 (K m : ℝ) * (c * c ^ d * Y ^ (1 + d)) := by rw [← h2]; gcongr
    _ ≤ max 1 (K m : ℝ) * (c * X₁ ^ d * Y) := by gcongr
    _ = c * (max 1 (K m : ℝ) * X₁ ^ d * Y) := by ring

private lemma card_le_polynomial_degree_mul_rpow (hO : finite_computability_condition_2) (m : ℕ) {X₁ : ℝ} (hX₁ : 1 ≤ X₁)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : ((a + b : ℕ) : ℝ) ≤ X₁) :
    6 * (2 : ℝ) ^ (6 * a * b * (a + b)).primeFactors.card ≤
      36 * two_parameter_polynomial_degree_bound m * X₁ ^ (3 * (1 / ((m : ℝ) + 1))) := by
  set d : ℝ := 1 / ((m : ℝ) + 1)
  have has_matrix_derivative_at_ratio : 0 ≤ d := by positivity
  have exists_normalized_moment_derivative : d ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hN : 1 ≤ 6 * a * b * (a + b) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h_le_2560 : ((6 * a * b * (a + b) : ℕ) : ℝ) ≤ 6 * ((a + b : ℕ) : ℝ) ^ 3 := by
    have hab : a * b ≤ (a + b) ^ 2 := by nlinarith
    have : 6 * a * b * (a + b) ≤ 6 * (a + b) ^ 3 := by
      calc 6 * a * b * (a + b) = 6 * (a * b) * (a + b) := by ring
        _ ≤ 6 * (a + b) ^ 2 * (a + b) := by gcongr
        _ = 6 * (a + b) ^ 3 := by ring
    exact_mod_cast this
  have hc0 : (0 : ℝ) ≤ ((a + b : ℕ) : ℝ) := Nat.cast_nonneg _
  have abv_100 : (6 : ℝ) ^ d ≤ 6 := by
    calc (6 : ℝ) ^ d ≤ 6 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) exists_normalized_moment_derivative
      _ = 6 := Real.rpow_one 6
  have ten_101 : (((a + b : ℕ) : ℝ) ^ 3) ^ d ≤ (X₁ ^ 3) ^ d :=
    Real.rpow_le_rpow (by positivity) (pow_le_pow_left₀ hc0 hc 3) has_matrix_derivative_at_ratio
  have h_le_4943 : X₁ ^ (3 * d) = (X₁ ^ 3) ^ d := by
    rw [Real.rpow_mul (by linarith), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc 6 * (2 : ℝ) ^ (6 * a * b * (a + b)).primeFactors.card
      ≤ 6 * (two_parameter_polynomial_degree_bound m * ((6 * a * b * (a + b) : ℕ) : ℝ) ^ d) := by gcongr; exact hO m _ hN
    _ ≤ 6 * (two_parameter_polynomial_degree_bound m * (6 * ((a + b : ℕ) : ℝ) ^ 3) ^ d) := by gcongr
    _ = 6 * two_parameter_polynomial_degree_bound m * (6 ^ d * (((a + b : ℕ) : ℝ) ^ 3) ^ d) := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
    _ ≤ 6 * two_parameter_polynomial_degree_bound m * (6 * (X₁ ^ 3) ^ d) := by gcongr
    _ = 36 * two_parameter_polynomial_degree_bound m * X₁ ^ (3 * d) := by rw [h_le_4943]; ring

theorem finite_bound_computation : effective_cardinality_condition := by
  intro hPR hF hO K C hK hH hC n X Z hX int_109 s hs S hS
  set d : ℝ := 1 / (((80 * n + 79 : ℕ) : ℝ) + 1) with hd
  set X₁ : ℝ := prime_threshold_2 K * X ^ 8 with hX₁
  set Y : ℝ := combined_arithmetic_bound * X * Z ^ (-(1 : ℝ) / 6) / s with hY
  have hA1 : (2 : ℝ) ≤ prime_threshold_2 K := by
    unfold prime_threshold_2; exact_mod_cast le_max_left _ _
  have h_le_678 : 2 ≤ X₁ := by
    calc (2 : ℝ) = 2 * 1 := by ring
      _ ≤ prime_threshold_2 K * X ^       8 := mul_le_mul hA1 (one_le_pow₀ hX) zero_le_one (by positivity)
  have h_mem_1528 : 0 < Y := by
    have : (0 : ℝ) < combined_arithmetic_bound := by unfold combined_arithmetic_bound; positivity
    have : (0 : ℝ) < s := by exact_mod_cast hs
    have : (0 : ℝ) < Z := by linarith
    have : (0 : ℝ) < X := by linarith
    positivity
  set T := S.image fun q : ℤ × ℤ ↦ integer_pair_indices q.1 q.2 with h_arg_13751
  have hT : ∀ t ∈ T, 0 < t.1 ∧ 0 < t.2 ∧ t.1.Coprime t.2 ∧ ((t.1 + t.2 : ℕ) : ℝ) ≤ X₁ ∧
      (naturalRadical_1 (t.1 * t.2 * (t.1 + t.2)) : ℝ) ≤ ((t.1 + t.2 : ℕ) : ℝ) * Y := by
    intro t ht
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
    exact integer_pair_indices_pos hPR hH hX int_109 hs (hS q hq).1 (hS q hq).2
  rcases S.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg (by linarith) _)) (Nat.cast_nonneg _)
  have h_le_375 : max 1 Y ≤ max 1 (K (80 * n + 79) : ℝ) * X₁ ^ d * Y := by
    obtain ⟨ha, hb, hab, hc, hr⟩ := hT _ (Finset.mem_image_of_mem _ hq₀)
    exact radical_bound_of_number_field_estimate hK _ (by linarith) h_mem_1528 ha hb hab hc hr
  have hcell : (T.card : ℝ) ≤ C (80 * n + 79) * max 1 Y * X₁ ^ d := by
    refine hC _ X₁ (max 1 Y) h_le_678 (le_max_left _ _) T fun t ht ↦ ?_
    obtain ⟨ha, hb, hab, hc, hr⟩ := hT t ht
    exact ⟨ha, hb, hab, hc, hr.trans (by gcongr; exact le_max_right _ _)⟩
  have hlo_133 : ∀ t ∈ T, ((S.filter fun q ↦ integer_pair_indices q.1 q.2 = t).card : ℝ) ≤
      36 * two_parameter_polynomial_degree_bound (80 * n + 79) * X₁ ^ (3 * d) := by
    intro t ht
    obtain ⟨ha, hb, -, hc, -⟩ := hT t ht
    have h := hF t.1 t.2 s (S.filter fun q ↦ integer_pair_indices q.1 q.2 = t) fun q hq ↦ by
      rw [Finset.mem_filter] at hq
      obtain ⟨⟨h_loc_10644, hA, hB, hD, -, -⟩, polynomial_criterion_of_level_bounds⟩ := hS q hq.1
      exact ⟨h_loc_10644, hA, hB, hD, hq.2, polynomial_criterion_of_level_bounds⟩
    calc ((S.filter fun q ↦ integer_pair_indices q.1 q.2 = t).card : ℝ)
        ≤ 6 * (2 : ℝ) ^ (6 * t.1 * t.2 * (t.1 + t.2)).primeFactors.card := by exact_mod_cast h
      _ ≤ _ := card_le_polynomial_degree_mul_rpow hO _ (by linarith) ha hb hc
  have hcard : (S.card : ℝ) ≤ T.card * (36 * two_parameter_polynomial_degree_bound (80 * n + 79) * X₁ ^ (3 * d)) := by
    calc (S.card : ℝ) = ∑ t ∈ T, ((S.filter fun q ↦ integer_pair_indices q.1 q.2 = t).card : ℝ) := by
          exact_mod_cast Finset.card_eq_sum_card_image (fun q : ℤ × ℤ ↦ integer_pair_indices q.1 q.2) S
      _ ≤ ∑ _t ∈ T, (36 * two_parameter_polynomial_degree_bound (80 * n + 79) * X₁ ^ (3 * d)) := Finset.sum_le_sum hlo_133
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have h_le_6983 : 0 < X₁ := by linarith
  have hm : ((80 * n + 79 : ℕ) : ℝ) + 1 = 80 * ((n : ℝ) + 1) := by push_cast; ring
  have h_loc_9639 : X₁ ^ (5 * d) ≤ prime_threshold_2 K * X ^ (1 / (2 * ((n : ℝ) + 1))) := by
    have h_le_5719 : 5 * d ≤ 1 := by
      rw [hd, hm, mul_one_div, div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rw [hX₁, Real.mul_rpow (by linarith) (by positivity)]
    refine mul_le_mul ?_ (le_of_eq ?_) (by positivity) (by linarith)
    · calc (prime_threshold_2 K : ℝ) ^ (5 * d) ≤ (prime_threshold_2 K : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) h_le_5719
        _ = prime_threshold_2 K := Real.rpow_one _
    · rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), hd, hm]
      congr 1
      field_simp
      norm_num
  have hF0 : 0 ≤ 36 * (two_parameter_polynomial_degree_bound (80 * n + 79) : ℝ) * X₁ ^ (3 * d) :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Real.rpow_nonneg h_le_6983.le _)
  have h_loc_9045 : (T.card : ℝ) ≤ C (80 * n + 79) * (max 1 (K (80 * n + 79) : ℝ) * X₁ ^ d * Y) *
      X₁ ^ d :=
    hcell.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_le_375 (Nat.cast_nonneg _))
      (Real.rpow_nonneg h_le_6983.le _))
  calc (S.card : ℝ) ≤ T.card * (36 * two_parameter_polynomial_degree_bound (80 * n + 79) * X₁ ^ (3 * d)) := hcard
    _ ≤ C (80 * n + 79) * (max 1 (K (80 * n + 79) : ℝ) * X₁ ^ d * Y) * X₁ ^ d *
          (36 * two_parameter_polynomial_degree_bound (80 * n + 79) * X₁ ^ (3 * d)) := mul_le_mul_of_nonneg_right h_loc_9045 hF0
    _ = 36 * two_parameter_polynomial_degree_bound (80 * n + 79) * C (80 * n + 79) * max 1 (K (80 * n + 79) : ℝ) * Y *
          X₁ ^ (5 * d) := by
        rw [show 5 * d = d + d + 3 * d by ring, Real.rpow_add h_le_6983, Real.rpow_add h_le_6983]
        ring
    _ ≤ 36 * two_parameter_polynomial_degree_bound (80 * n + 79) * C (80 * n + 79) * max 1 (K (80 * n + 79) : ℝ) * Y *
          (prime_threshold_2 K * X ^ (1 / (2 * ((n : ℝ) + 1)))) :=
        mul_le_mul_of_nonneg_left h_loc_9639 <| mul_nonneg (mul_nonneg (mul_nonneg
          (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
          (zero_le_one.trans (le_max_left _ _))) h_mem_1528.le
    _ = affine_index_majorant_product K C n * X ^ (1 + 1 / (2 * ((n : ℝ) + 1))) * Z ^ (-(1 : ℝ) / 6) / s := by
        rw [Real.rpow_add (by linarith), Real.rpow_one, hY]
        unfold affine_index_majorant_product
        push_cast
        ring

end Corollaries_1.PrimeWeights_3

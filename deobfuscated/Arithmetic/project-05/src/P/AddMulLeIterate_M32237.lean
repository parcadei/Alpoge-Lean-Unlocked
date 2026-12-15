import P.LogNormLowerBound_M37230

noncomputable section
namespace w_arith.ridout_form_condition
open NumberField Module w_arith.translated_modular_norm w_arith.F
open Ari_102.Pri_101.PrimeSupport_2 (ex)

namespace auxiliary_coeff_height_bound

theorem one_le_number_field_log_bound_1 (F : Type) [Field F] [NumberField F] : 1 ≤ number_field_log_bound F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold number_field_log_bound
  linarith

theorem combined_bound_estimates (d q r : ℕ) :
    2 * (q + 1) * (d + q + 2) ≤ combined_polynomial_bound_1 d q r ∧ d + integral_degree_bound_5 d ≤ combined_polynomial_bound_1 d q r ∧
      r ^ 4 * d ≤ combined_polynomial_bound_1 d q r := by
  have h1 : 1 ≤ (q + 1) ^ 2 * (d + q + 2) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h2 : 2 * (q + 1) * (d + q + 2) ≤ 100 * (q + 1) ^ 3 * (d + q + 2) ^ 2 := by
    have e : 100 * (q + 1) ^ 3 * (d + q + 2) ^ 2 =
        100 * ((q + 1) * (d + q + 2)) * ((q + 1) ^ 2 * (d + q + 2)) := by ring
    rw [e]
    nlinarith
  have h3 : 1 ≤ (r + 1) ^ 4 := Nat.one_le_pow _ _ (Nat.succ_pos r)
  have h4 : r ^ 4 ≤ (r + 1) ^ 4 := Nat.pow_le_pow_left (Nat.le_succ r) 4
  have h5 : d ≤ 100 * d * (r + 1) ^ 4 := by nlinarith
  have abv_100 : r ^ 4 * d ≤ 100 * d * (r + 1) ^ 4 := by nlinarith
  unfold combined_polynomial_bound_1
  exact ⟨h2.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)),
    Nat.add_le_add_right (h5.trans (Nat.le_add_left _ _)) _,
    abv_100.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))⟩

theorem add_mul_le_iterate {C m : ℕ} {L B h : ℝ} (hm : m ≤ C) (integral_finset : 1 ≤ C) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hC : (C : ℝ) * (L + B) ≤ h) : B + m * L ≤ h := by
  have e1 : (m : ℝ) ≤ C := by exact_mod_cast hm
  have e2 : (1 : ℝ) ≤ C := by exact_mod_cast integral_finset
  nlinarith

theorem log_weight_eq_log_abs {n : ℤ} (hn : n ≠ 0) : derivation_finset_prod n = Real.log |(n : ℝ)| := by
  have h : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  unfold derivation_finset_prod
  rw [max_eq_right h]

theorem height_pow_le_mul (h_loc_23420 : arithmetic_point_stability) {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (n : ℕ) :
    lie_hom_of_commutator (x ^ n) ≤ n * lie_hom_of_commutator x := by
  induction n with
  | zero =>
    have h := ((h_loc_23420 F 1 1).2.2.2.2.2.2.2 1).1
    simp only [Int.cast_one] at h
    simp [h, derivation_finset_prod]
  | succ n ih =>
    rw [pow_succ]
    push_cast
    linarith [(h_loc_23420 F (x ^ n) x).1]

theorem bounds_of_combined_polynomial_bound {F : Type} [Field F] [NumberField F] {q r : ℕ} {B h : ℝ} (hB : 0 ≤ B)
    (hC : (combined_polynomial_bound_1 (finrank ℚ F) q r : ℝ) * (number_field_log_bound F + B) ≤ h) :
    1 ≤ number_field_log_bound F ∧ number_field_log_bound F ≤ h ∧ 1 ≤ h ∧ B + 2 * (q + 1) * (finrank ℚ F + q + 2) * number_field_log_bound F ≤ h ∧ r * number_field_log_bound F ≤ h ∧
      (r : ℝ) ^ 4 * finrank ℚ F * number_field_log_bound F ≤ h ∧ finrank ℚ F * number_field_log_bound F + integral_degree_bound_5 (finrank ℚ F) * number_field_log_bound F ≤ h := by
  have exists_normalized_moment_derivative : 1 ≤ finrank ℚ F := Module.finrank_pos
  have coefficient_norm_4 : 1 ≤ number_field_log_bound F := one_le_number_field_log_bound_1 F
  obtain ⟨hK1, hK2, h_loc_1336⟩ := combined_bound_estimates (finrank ℚ F) q r
  have h_lt_213 : 1 ≤ combined_polynomial_bound_1 (finrank ℚ F) q r := le_trans (Nat.one_le_iff_ne_zero.mpr (by positivity)) hK1
  have key : ∀ m : ℕ, m ≤ combined_polynomial_bound_1 (finrank ℚ F) q r → B + m * number_field_log_bound F ≤ h :=
    fun m hm => add_mul_le_iterate hm h_lt_213 (by linarith) hB hC
  have h1 := key 1 h_lt_213
  have h2 := key _ hK1
  have h3 := key r (le_trans (Nat.le_self_pow (by norm_num) r) (le_trans (Nat.le_mul_of_pos_right _ exists_normalized_moment_derivative) h_loc_1336))
  have h4 := key _ h_loc_1336
  have h5 := key _ hK2
  push_cast at h1 h2 h4 h5
  refine ⟨coefficient_norm_4, by linarith, by linarith, h2, by linarith, by linarith, by linarith⟩

theorem prime_power_window_height_bound (h_le_6571 : polynomial_height_condition_2) {F : Type} [Field F] [NumberField F] {q r : ℕ}
    {G : MvPolynomial (Fin 2) (𝓞 F)} {B : ℝ} {a b : 𝓞 F} {R : ShiftedFractionData F r} (hB : 0 ≤ B) (hR : R.Num_100 q G a b B)
    (hC : (combined_polynomial_bound_1 (finrank ℚ F) q r : ℝ) * (number_field_log_bound F + B) ≤ AbcStatement_1.ht ((a : F) / b)) :
    lie_hom_of_commutator R.num ≤ 2 * AbcStatement_1.ht ((a : F) / b) ∧ lie_hom_of_commutator R.den ≤ 2 * AbcStatement_1.ht ((a : F) / b) ∧
      lie_hom_of_commutator (R.value_1 G) ≤ (2 * q + 1) * AbcStatement_1.ht ((a : F) / b) := by
  set d : ℕ := finrank ℚ F with h_arg_11332
  set h : ℝ := AbcStatement_1.ht ((a : F) / b) with h_loc_9194
  set L : ℝ := number_field_log_bound F with h_arg_4416
  obtain ⟨coefficient_norm_4, h_loc_25219, -, hk, -, -, -⟩ := bounds_of_combined_polynomial_bound hB hC
  have hnum : lie_hom_of_commutator R.num ≤ 2 * h := by
    have h1 : lie_hom_of_commutator R.num ≤ h + L + Real.log ((d : ℝ) + q + 1) := hR.numerator_height_le
    have h2 : Real.log ((d : ℝ) + q + 1) ≤ (d : ℝ) + q + 1 := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < d + q + 1)
      linarith
    have h3 : (d : ℝ) + q + 2 ≤ 2 * (q + 1) * (d + q + 2) := by nlinarith
    have h4 := mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ L)
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ d + q + 1) (sub_nonneg.mpr coefficient_norm_4)]
  have hden : lie_hom_of_commutator R.den ≤ 2 * h := by
    have h1 : lie_hom_of_commutator R.den ≤ h + L := hR.denominator_height_le
    linarith
  refine ⟨hnum, hden, ?_⟩
  have hB' : 0 ≤ B + q * Real.log (2 * ((d : ℝ) + q + 1)) + Real.log ((q : ℝ) + 1) := by
    have l1 : 0 ≤ Real.log (2 * ((d : ℝ) + q + 1)) := Real.log_nonneg (by linarith)
    have exists_square_decomposition_of_quartic : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
    have := mul_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q) l1
    linarith
  have h0 := h_le_6571 F q (R.gram_form_eq_quadratic_of_sum G) _ R.num R.den hR.exists_homogeneous_substitution hB' hR.coeff
  have hmax : max (lie_hom_of_commutator R.num) (lie_hom_of_commutator R.den) ≤ 2 * h := max_le hnum hden
  have l1 : Real.log (2 * ((d : ℝ) + q + 1)) ≤ 2 * ((d : ℝ) + q + 1) := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * ((d : ℝ) + q + 1))
    linarith
  have exists_square_decomposition_of_quartic : Real.log ((q : ℝ) + 1) ≤ q + 1 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (q : ℝ) + 1)
    linarith
  have e1 := mul_le_mul_of_nonneg_left l1 (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  have e2 := mul_le_mul_of_nonneg_left hmax (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  have spe_100 : (q : ℝ) * (2 * ((d : ℝ) + q + 1)) + 2 * (q + 1) ≤ 2 * (q + 1) * (d + q + 2) := by nlinarith
  have finite_prime_condition_of_max_valuation_diff : (2 * (q + 1) * (d + q + 2) : ℝ) ≤ 2 * (q + 1) * (d + q + 2) * L :=
    le_mul_of_one_le_right (by positivity) coefficient_norm_4
  show lie_hom_of_commutator (eval_bivariate (R.gram_form_eq_quadratic_of_sum G) R.num R.den) ≤ _
  linarith

end auxiliary_coeff_height_bound

open auxiliary_coeff_height_bound in
theorem auxiliary_coefficient_height_bound : auxiliary_coeff_height_bound := by
  intro h_le_6571 h_loc_23420 F _ _ q r K' G B a b R hq hr hB hR hC x
  set d : ℕ := finrank ℚ F with h_arg_11332
  set h : ℝ := AbcStatement_1.ht ((a : F) / b) with h_loc_9194
  set L : ℝ := number_field_log_bound F with h_arg_4416
  have exists_normalized_moment_derivative : 1 ≤ d := Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast exists_normalized_moment_derivative
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
  have h_monic_15 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨coefficient_norm_4, h_loc_25219, h_le_3732, -, h_lt_1324, h_arg_4128, h_cont_113⟩ := bounds_of_combined_polynomial_bound hB hC
  obtain ⟨hnum, hden, hV⟩ := prime_power_window_height_bound h_le_6571 hB hR hC
  have log_height_linear_family : 0 ≤ h := by linarith
  have h_loc_985 : 0 ≤ (d : ℝ) * L := by positivity
  have h_le_213 : 0 ≤ (integral_degree_bound_5 d : ℝ) * L := by positivity
  have h_le_6417 : (d : ℝ) * L ≤ h := by linarith
  have h_loc_20398 : (r : ℝ) ^ 4 * L ≤ h := by
    have : (r : ℝ) ^ 4 * L ≤ (r : ℝ) ^ 4 * d * L := by
      have := mul_le_mul_of_nonneg_left hdR (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ 4)
      nlinarith
    linarith
  have hV0 : 0 ≤ lie_hom_of_commutator (R.value_1 G) := (h_loc_23420 F (R.value_1 G) 1).2.2.2.1
  have lie_103 : 0 ≤ log_residue_norm (R.value_1 G) := ((h_loc_23420 F (R.value_1 G) 1).2.2.2.2.2.1 hR.value_ne_zero_iff_is_unit_at).1
  have h_loc_19944 : log_residue_norm (R.value_1 G) ≤ d * lie_hom_of_commutator (R.value_1 G) := ((h_loc_23420 F (R.value_1 G) 1).2.2.2.2.2.1 hR.value_ne_zero_iff_is_unit_at).2
  have hr0 : (0 : ℝ) < r := by linarith
  have h_le_4699 : lie_hom_of_commutator R.beta ≤ (2 * q + 2) * h := by
    have h1 : lie_hom_of_commutator R.beta ≤ (lie_hom_of_commutator (R.value_1 G) - log_residue_norm (R.value_1 G) / d) / r + d * L := hR.beta_bound
    have h2 : (lie_hom_of_commutator (R.value_1 G) - log_residue_norm (R.value_1 G) / d) / r ≤ lie_hom_of_commutator (R.value_1 G) := by
      rw [div_le_iff₀ hr0]
      have : 0 ≤ log_residue_norm (R.value_1 G) / d := div_nonneg lie_103 (by positivity)
      nlinarith
    linarith
  have h_loc_9143 : lie_hom_of_commutator (R.value_1 G * R.zeta ^ r) ≤ (2 * q + 2) * h := by
    have h1 : lie_hom_of_commutator (R.value_1 G * R.zeta ^ r) ≤ log_residue_norm (R.value_1 G) / d + r * L := hR.zeta_twist_bound
    have h2 : log_residue_norm (R.value_1 G) / d ≤ lie_hom_of_commutator (R.value_1 G) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  have h_ne_zero_981 : R.beta ≠ 0 := by
    intro h0
    have e := hR.mab_100
    rw [h0, mul_zero] at e
    exact hR.parameters_ne_zero.1 (Int.cast_eq_zero.mp e.symm)
  have h_ne_zero_31 : lie_hom_of_commutator R.zeta ≤ (1 + ((d : ℝ) - 1) * (2 * q + 2)) * h := by
    have h1 := (h_loc_23420 F R.zeta R.beta).2.2.2.2.1 h_ne_zero_981
    rw [hR.mab_100, ((h_loc_23420 F 0 0).2.2.2.2.2.2.2 _).1, log_weight_eq_log_abs hR.parameters_ne_zero.1] at h1
    have h2 : Real.log |(R.exponent_1 : ℝ)| ≤ d * L := hR.square_corner_bounds_algebra_map
    have h3 := mul_le_mul_of_nonneg_left h_le_4699 has_matrix_derivative_at_ratio
    linarith
  have hP : (∏ j, R.part j ^ ex r j) ≠ 0 := by
    intro h0
    have e := hR.split
    rw [h0, zero_mul] at e
    exact mul_ne_zero (Int.cast_ne_zero.mpr hR.parameters_ne_zero.2.1) hR.value_ne_zero_iff_is_unit_at e
  have hPs : lie_hom_of_commutator (∏ j, R.part j ^ ex r j) ≤ (2 * q + 2) * h := by
    have h1 : lie_hom_of_commutator (∏ j, R.part j ^ ex r j) ≤ lie_hom_of_commutator (R.value_1 G) + (r : ℝ) ^ 4 * L :=
      hR.partial_product_height_le _ (fun _ => le_rfl)
    linarith
  have h_mem_588 : lie_hom_of_commutator R.com_108 ≤ (d * (2 * q + 2)) * h := by
    have h1 := (h_loc_23420 F R.com_108 _).2.2.2.2.1 hP
    rw [show R.com_108 * ∏ j, R.part j ^ ex r j = R.integral_height_bound_1 * R.value_1 G by
      rw [mul_comm]; exact hR.split.symm] at h1
    have h2 := (h_loc_23420 F (R.integral_height_bound_1 : 𝓞 F) (R.value_1 G)).1
    rw [((h_loc_23420 F 0 0).2.2.2.2.2.2.2 _).1, log_weight_eq_log_abs hR.parameters_ne_zero.2.1] at h2
    have h3 : Real.log |(R.integral_height_bound_1 : ℝ)| ≤ (r : ℝ) ^ 4 * d * L := hR.log_abs_le_quartic
    have h5 := mul_le_mul_of_nonneg_left hPs has_matrix_derivative_at_ratio
    linarith
  have shear_error_le_max : ∀ j, lie_hom_of_commutator (R.part j) ≤ (2 * q + 2) * h := by
    intro j
    have hk : ∀ i, (Pi.single j 1 : Fin (r ^ 2 + 1) → ℕ) i ≤ ex r i := by
      intro i
      by_cases hij : i = j
      · subst hij
        simp only [Pi.single_eq_same, ex]
        split_ifs with hj0
        · omega
        · exact Nat.one_le_iff_ne_zero.mpr (fun e => hj0 (Fin.ext (by simp [e])))
      · simp [hij]
    have h1 := hR.partial_product_height_le _ hk
    have e : ∏ i, R.part i ^ (Pi.single j 1 : Fin (r ^ 2 + 1) → ℕ) i = R.part j := by
      simp [Pi.single_apply, pow_ite]
    rw [e] at h1
    linarith
  have hlead : lie_hom_of_commutator (R.num ^ K' * R.local_exponent_sum_sub_correction) ≤ (2 * K' + (2 * q + 2)) * h := by
    have h1 := (h_loc_23420 F (R.num ^ K') R.local_exponent_sum_sub_correction).1
    have h2 := height_pow_le_mul h_loc_23420 R.num K'
    have h3 := mul_le_mul_of_nonneg_left hnum (Nat.cast_nonneg K' : (0 : ℝ) ≤ K')
    have h4 : lie_hom_of_commutator R.local_exponent_sum_sub_correction ≤ lie_hom_of_commutator (R.value_1 G) + (r : ℝ) ^ 4 * L :=
      hR.partial_product_height_le (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    linarith
  have h_le_3156 : lie_hom_of_commutator R.left_index_constraint ≤ (2 * d + 1) * h := by
    have h1 : lie_hom_of_commutator R.left_index_constraint ≤ d * lie_hom_of_commutator R.den + integral_degree_bound_5 d * L := hR.denominator_degree_bound
    have h2 := mul_le_mul_of_nonneg_left hden (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
    linarith
  have h_le_6163 : lie_hom_of_commutator R.right_index_constraint ≤ (4 * d + 3) * h := by
    have e : R.right_index_constraint * R.den = R.integer_weight_4 + -(R.left_index_constraint * R.num) := by
      rw [← hR.exists_integer_of_power_basis_exists_root]
      ring
    have h1 := (h_loc_23420 F R.right_index_constraint R.den).2.2.2.2.1 hR.det_den_ne_zero
    rw [e] at h1
    have h2 := (h_loc_23420 F (R.integer_weight_4 : 𝓞 F) (-(R.left_index_constraint * R.num))).2.1
    rw [(h_loc_23420 F (R.left_index_constraint * R.num) 0).2.2.1, ((h_loc_23420 F 0 0).2.2.2.2.2.2.2 _).1,
      log_weight_eq_log_abs hR.parameters_ne_zero.2.2.1] at h2
    have h3 := (h_loc_23420 F R.left_index_constraint R.num).1
    have h4 : Real.log |(R.integer_weight_4 : ℝ)| ≤
        Real.log (Ideal.absNorm (Ideal.span {R.num, R.den}) : ℝ) + integral_degree_bound_5 d * L := hR.log_abs_coefficient_le
    have h5 : Real.log (Ideal.absNorm (Ideal.span {R.num, R.den}) : ℝ) ≤ d * L := hR.log_norm_span_le
    have hm0 : 0 ≤ lie_hom_of_commutator (R.left_index_constraint * R.num) := (h_loc_23420 F (R.left_index_constraint * R.num) 1).2.2.2.1
    have hle_124 : 0 ≤ Real.log |(R.integer_weight_4 : ℝ)| :=
      Real.log_nonneg (by exact_mod_cast Int.one_le_abs hR.parameters_ne_zero.2.2.1)
    have abv_100 := max_le_add_of_nonneg hle_124 hm0
    have h7 := mul_le_mul_of_nonneg_left hden has_matrix_derivative_at_ratio
    linarith
  have hdi_100 : 3 * (d : ℝ) ≤ d * q := by nlinarith
  have h_loc_3709 : (q : ℝ) ≤ d * q := by nlinarith
  have hK0 : (0 : ℝ) ≤ K' := Nat.cast_nonneg K'
  have bound : ∀ y : 𝓞 F, ∀ c : ℝ, lie_hom_of_commutator y ≤ c * h → c ≤ 2 * K' + 9 * d * q →
      lie_hom_of_commutator y ≤ (2 * K' + 9 * d * q) * h :=
    fun y c hy hc => hy.trans (mul_le_mul_of_nonneg_right hc log_height_linear_family)
  rcases x with i | j
  · fin_cases i
    · exact bound _ _ hnum (by nlinarith only [hdi_100, h_loc_3709, hK0, h_monic_15, hdR])
    · exact bound _ _ hden (by nlinarith only [hdi_100, h_loc_3709, hK0, h_monic_15, hdR])
    · exact bound _ _ h_le_4699 (by nlinarith only [hdi_100, h_loc_3709, hK0, h_monic_15, hdR])
    · exact bound _ _ h_loc_9143 (by nlinarith only [hdi_100, h_loc_3709, hK0, h_monic_15, hdR])
    · exact bound _ _ h_ne_zero_31 (by nlinarith only [hdi_100, h_loc_3709, hK0, h_monic_15, hdR])
    · exact bound _ _ h_mem_588 (by nlinarith only [hdi_100, h_loc_3709, hK0, h_monic_15, hdR])
    · exact bound _ _ hlead (by nlinarith only [hdi_100, h_loc_3709, hK0, h_monic_15, hdR])
    · exact bound _ _ h_le_3156 (by nlinarith only [hdi_100, h_loc_3709, hK0, h_monic_15, hdR])
    · exact bound _ _ h_le_6163 (by nlinarith only [hdi_100, h_loc_3709, hK0, h_monic_15, hdR])
  · exact bound _ _ (shear_error_le_max j) (by nlinarith only [hdi_100, h_loc_3709, hK0, h_monic_15, hdR])

end w_arith.ridout_form_condition

import P.EvalWeightedHomogeneousScale_M22802
import P.ModularSizeMulLe_M64882
import P.IntegerWeightMulLe_M93981

section

noncomputable section

namespace ExplicitBounds_1.NumberFieldIdeals_2

open NumberField Module
open Ari_102.Pri_101.PrimeSupport_2 (ex)

variable {F : Type} [Field F] [NumberField F]

private def number_field_rank_parameter (F : Type) [Field F] [NumberField F] (r : ℕ) : ℝ :=
  ((integral_degree_bound_5 (finrank ℚ F) : ℝ) + (finrank ℚ F + 1) * (r : ℝ) ^ 4) * w_arith.translated_modular_norm.number_field_log_bound F

private theorem number_field_log_bound_eq_scaled (r : ℕ) :
    (combined_polynomial_bound_1 (finrank ℚ F) r : ℝ) * w_arith.translated_modular_norm.number_field_log_bound F = 100 * number_field_rank_parameter F r := by
  have h : (combined_polynomial_bound_1 (finrank ℚ F) r : ℝ) =
      100 * ((integral_degree_bound_5 (finrank ℚ F) : ℝ) + (finrank ℚ F + 1) * (r : ℝ) ^ 4) := by
    simp only [combined_polynomial_bound_1]
    push_cast
    ring
  rw [number_field_rank_parameter, h, mul_assoc]

private theorem one_le_chart_finrank : (1 : ℝ) ≤ finrank ℚ F :=
  Nat.one_le_cast.mpr Module.finrank_pos

private theorem field_log_bound_le {r : ℕ} (hr : 2 ≤ r) :
    w_arith.translated_modular_norm.number_field_log_bound F ≤ number_field_rank_parameter F r ∧ finrank ℚ F * w_arith.translated_modular_norm.number_field_log_bound F ≤ number_field_rank_parameter F r ∧
      r * w_arith.translated_modular_norm.number_field_log_bound F ≤ number_field_rank_parameter F r ∧
      r * finrank ℚ F * w_arith.translated_modular_norm.number_field_log_bound F ≤ number_field_rank_parameter F r ∧
      (r : ℝ) ^ 4 * finrank ℚ F * w_arith.translated_modular_norm.number_field_log_bound F ≤ number_field_rank_parameter F r ∧
      (r : ℝ) ^ 4 * w_arith.translated_modular_norm.number_field_log_bound F ≤ number_field_rank_parameter F r ∧
      integral_degree_bound_5 (finrank ℚ F) * w_arith.translated_modular_norm.number_field_log_bound F ≤ number_field_rank_parameter F r := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have h_loc_20398 : (r : ℝ) ≤ (r : ℝ) ^ 4 := le_self_pow₀ hr1 (by norm_num)
  have h1 : (r : ℝ) * finrank ℚ F ≤ (r : ℝ) ^ 4 * finrank ℚ F :=
    mul_le_mul_of_nonneg_right h_loc_20398 (by linarith)
  have h2 : (finrank ℚ F : ℝ) ≤ (r : ℝ) ^ 4 * finrank ℚ F :=
    le_mul_of_one_le_left (by linarith) (hr1.trans h_loc_20398)
  have key : ∀ c : ℝ, c ≤ (integral_degree_bound_5 (finrank ℚ F) : ℝ) + (finrank ℚ F + 1) * (r : ℝ) ^ 4 →
      c * w_arith.translated_modular_norm.number_field_log_bound F ≤ number_field_rank_parameter F r :=
    fun c hc => mul_le_mul_of_nonneg_right hc (by linarith [one_le_field_log_bound F])
  have h_loc_24011 := key 1 (by linarith)
  rw [one_mul] at h_loc_24011
  refine ⟨h_loc_24011, key _ (by linarith), key _ (by linarith),
    key _ (by linarith), key _ (by linarith), key _ (by linarith), key _ (by linarith)⟩

private theorem one_le_exponent_1 {r : ℕ} (hr : 2 ≤ r) (j : Fin (r ^ 2 + 1)) : 1 ≤ ex r j := by
  unfold ex
  split_ifs with h
  · omega
  · have : (j : ℕ) ≠ 0 := fun h' => h (Fin.ext h')
    omega

private theorem translated_norm_bound_1 (n : ℤ) (y : 𝓞 F) :
    w_arith.translated_modular_norm.lie_hom_of_commutator ((n : 𝓞 F) * y) ≤ w_arith.derivation_finset_prod n + w_arith.translated_modular_norm.lie_hom_of_commutator y := by
  have := modular_size_mul_le (n : 𝓞 F) y
  rwa [log_height_int_cast] at this

private theorem log_house_bounds_of_integral_coordinates {r : ℕ} (hr : 2 ≤ r) {u : Fin (r ^ 2 + 1) → 𝓞 F} {n : ℤ}
    {y : 𝓞 F} (h : ring_of_integers_tuple_condition r u n y) :
    w_arith.translated_modular_norm.lie_hom_of_commutator (∏ j, u j ^ ex r j) ≤ w_arith.translated_modular_norm.lie_hom_of_commutator y + (r : ℝ) ^ 4 * w_arith.translated_modular_norm.number_field_log_bound F ∧
      w_arith.translated_modular_norm.lie_hom_of_commutator (∏ j, u j ^ (ex r j - 1)) ≤ w_arith.translated_modular_norm.lie_hom_of_commutator y + (r : ℝ) ^ 4 * w_arith.translated_modular_norm.number_field_log_bound F ∧
      ∀ j, w_arith.translated_modular_norm.lie_hom_of_commutator (u j) ≤ w_arith.translated_modular_norm.lie_hom_of_commutator y + (r : ℝ) ^ 4 * w_arith.translated_modular_norm.number_field_log_bound F := by
  refine ⟨h.2.1 _ fun _ => le_rfl, h.2.1 _ fun _ => Nat.sub_le _ _, fun j => ?_⟩
  have := h.2.1 (Pi.single j 1) fun i => by
    rcases eq_or_ne i j with rfl | hij
    · simpa using one_le_exponent_1 hr i
    · simp [hij]
  rwa [show ∏ i, u i ^ (Pi.single j 1 : Fin (r ^ 2 + 1) → ℕ) i = u j by
    simp [Pi.single_apply, pow_ite]] at this

private theorem number_field_log_product_bound {r : ℕ} {ζ α y : 𝓞 F} {s : ℤ}
    (h : integral_power_relation r ζ α s y) (hy : y ≠ 0) :
    w_arith.translated_modular_norm.lie_hom_of_commutator (y * ζ ^ r) ≤ w_arith.translated_modular_norm.lie_hom_of_commutator y + r * w_arith.translated_modular_norm.number_field_log_bound F := by
  have : log_residue_norm y / finrank ℚ F ≤ w_arith.translated_modular_norm.lie_hom_of_commutator y := by
    rw [div_le_iff₀ (by linarith [one_le_chart_finrank (F := F)]), mul_comm]
    exact (norm_le_finrank_mul y hy).2
  exact h.2.1.trans (add_le_add_left this _)

section invariant_pair_family

variable {r : ℕ} {X : F} {R : IntegralCoefficientData F r}

private theorem majorant_log_house_bounds (hr : 2 ≤ r) (hR : R.MultiplicativeMajorantFamily X) :
    w_arith.translated_modular_norm.lie_hom_of_commutator R.a ≤ AbcStatement_1.ht X + 6 * number_field_rank_parameter F r ∧
      w_arith.translated_modular_norm.lie_hom_of_commutator (R.c - R.a) ≤ AbcStatement_1.ht X + 6 * number_field_rank_parameter F r ∧
      w_arith.translated_modular_norm.lie_hom_of_commutator R.c ≤ AbcStatement_1.ht X + 6 * number_field_rank_parameter F r := by
  obtain ⟨h_loc_24011, h_loc_14685, -⟩ := field_log_bound_le (F := F) hr
  have hd : (finrank ℚ F : ℝ) ≤ finrank ℚ F * w_arith.translated_modular_norm.number_field_log_bound F :=
    le_mul_of_one_le_right (by positivity) (one_le_field_log_bound F)
  have := one_le_field_log_bound F
  exact ⟨by linarith [hR.bounded_aeval_int], by linarith [hR.map_polynomial_family_comp], by linarith [hR.eval_eq_zero_of_aeval_eq_zero_of_indep]⟩

private theorem number_field_log_bounds (hr : 2 ≤ r) (hR : R.MultiplicativeMajorantFamily X) :
    w_arith.derivation_finset_prod (R.uniform_bound_self_adjoint_integral_matrix ^ r) ≤ number_field_rank_parameter F r ∧ w_arith.derivation_finset_prod (R.exists_subst_hom_preserving_constant ^ r) ≤ number_field_rank_parameter F r ∧
      w_arith.derivation_finset_prod R.nonarchimedean_sum_le_one_mul ≤ number_field_rank_parameter F r ∧ w_arith.derivation_finset_prod R.nb ≤ number_field_rank_parameter F r ∧
      w_arith.derivation_finset_prod R.not_countable_image_ball ≤ number_field_rank_parameter F r ∧ w_arith.derivation_finset_prod R.M₀ ≤ 2 * number_field_rank_parameter F r := by
  obtain ⟨-, h_loc_14685, -, h_loc_2590, h_loc_1481, -, h_arg_8837⟩ := field_log_bound_le (F := F) hr
  obtain ⟨hna, hnb, hnc, hsa, qua_113, h_loc_3537⟩ := R.hn
  have ten_101 (s : ℤ) (hs : s ≠ 0) (h : Real.log |(s : ℝ)| ≤ finrank ℚ F * w_arith.translated_modular_norm.number_field_log_bound F) :
      w_arith.derivation_finset_prod (s ^ r) ≤ number_field_rank_parameter F r := by
    have := integer_power_height_le s r
    rw [int_log_eq_log_abs _ hs] at this
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have hint (s : ℤ) (hs : s ≠ 0)
      (h : Real.log |(s : ℝ)| ≤ (r : ℝ) ^ 4 * finrank ℚ F * w_arith.translated_modular_norm.number_field_log_bound F) :
      w_arith.derivation_finset_prod s ≤ number_field_rank_parameter F r := by
    rw [int_log_eq_log_abs _ hs]
    linarith
  refine ⟨ten_101 _ hsa hR.integer_data_eq.1, ten_101 _ qua_113 hR.integer_ring_data_1.1, hint _ hna hR.uniform_bound_self_adjoint_integral_matrix.1, hint _ hnb hR.exists_subst_hom_preserving_constant.1,
    hint _ hnc hR.sc.1, ?_⟩
  rw [int_log_eq_log_abs _ h_loc_3537]
  linarith [hR.integer_ring_eq, hR.gcd]

private theorem weighted_product_height_bound (hr : 2 ≤ r) (hR : R.MultiplicativeMajorantFamily X) :
    w_arith.derivation_finset_prod R.integral_constant_1 ≤ 5 * number_field_rank_parameter F r ∧ w_arith.derivation_finset_prod R.eval_weighted_homogeneous_scale ≤ 7 * number_field_rank_parameter F r := by
  obtain ⟨h_le_898, h_le_4878, h_le_749, h_le_457, h_le_640, h_arg_3141⟩ := number_field_log_bounds hr hR
  have h : w_arith.derivation_finset_prod R.integral_constant_1 ≤ 5 * number_field_rank_parameter F r := by
    unfold IntegralCoefficientData.integral_constant_1
    linarith [integer_weight_mul_le_2 (R.uniform_bound_self_adjoint_integral_matrix ^ r * R.exists_subst_hom_preserving_constant ^ r * R.nonarchimedean_sum_le_one_mul * R.nb) R.not_countable_image_ball,
      integer_weight_mul_le_2 (R.uniform_bound_self_adjoint_integral_matrix ^ r * R.exists_subst_hom_preserving_constant ^ r * R.nonarchimedean_sum_le_one_mul) R.nb, integer_weight_mul_le_2 (R.uniform_bound_self_adjoint_integral_matrix ^ r * R.exists_subst_hom_preserving_constant ^ r) R.nonarchimedean_sum_le_one_mul,
      integer_weight_mul_le_2 (R.uniform_bound_self_adjoint_integral_matrix ^ r) (R.exists_subst_hom_preserving_constant ^ r)]
  refine ⟨h, ?_⟩
  unfold IntegralCoefficientData.eval_weighted_homogeneous_scale
  linarith [integer_weight_mul_le_2 R.M₀ R.integral_constant_1]

private theorem local_statistic_height_le (hr : 2 ≤ r) (hR : R.MultiplicativeMajorantFamily X) :
    w_arith.translated_modular_norm.lie_hom_of_commutator (integral_presentation_values R w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling) ≤ AbcStatement_1.ht X / r + 4 * number_field_rank_parameter F r ∧
      w_arith.translated_modular_norm.lie_hom_of_commutator (integral_presentation_values R w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100) ≤ AbcStatement_1.ht X / r + 4 * number_field_rank_parameter F r := by
  obtain ⟨hla, hlb, -⟩ := majorant_log_house_bounds hr hR
  obtain ⟨h_loc_24011, h_loc_14685, -⟩ := field_log_bound_le (F := F) hr
  have rea_104 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hT : 0 ≤ number_field_rank_parameter F r := by linarith [one_le_field_log_bound F]
  have height_ratio_le (y : 𝓞 F) (hy : w_arith.translated_modular_norm.lie_hom_of_commutator y ≤ AbcStatement_1.ht X + 6 * number_field_rank_parameter F r) :
      w_arith.translated_modular_norm.lie_hom_of_commutator y / r ≤ AbcStatement_1.ht X / r + 3 * number_field_rank_parameter F r := by
    have h2 : 6 * number_field_rank_parameter F r / r ≤ 3 * number_field_rank_parameter F r := by
      rw [div_le_iff₀ (by linarith)]
      linarith [mul_le_mul_of_nonneg_left rea_104 hT]
    calc w_arith.translated_modular_norm.lie_hom_of_commutator y / r ≤ (AbcStatement_1.ht X + 6 * number_field_rank_parameter F r) / r :=
          div_le_div_of_nonneg_right hy (by linarith)
      _ = AbcStatement_1.ht X / r + 6 * number_field_rank_parameter F r / r := add_div _ _ _
      _ ≤ AbcStatement_1.ht X / r + 3 * number_field_rank_parameter F r := add_le_add_right h2 _
  constructor
  · calc w_arith.translated_modular_norm.lie_hom_of_commutator R.α ≤ w_arith.translated_modular_norm.lie_hom_of_commutator R.a / r + finrank ℚ F * w_arith.translated_modular_norm.number_field_log_bound F := hR.integer_data_eq.2.2
      _ ≤ AbcStatement_1.ht X / r + 3 * number_field_rank_parameter F r + number_field_rank_parameter F r := add_le_add (height_ratio_le _ hla) h_loc_14685
      _ = AbcStatement_1.ht X / r + 4 * number_field_rank_parameter F r := by ring
  · calc w_arith.translated_modular_norm.lie_hom_of_commutator R.β ≤ w_arith.translated_modular_norm.lie_hom_of_commutator (R.c - R.a) / r + finrank ℚ F * w_arith.translated_modular_norm.number_field_log_bound F := hR.integer_ring_data_1.2.2
      _ ≤ AbcStatement_1.ht X / r + 3 * number_field_rank_parameter F r + number_field_rank_parameter F r := add_le_add (height_ratio_le _ hlb) h_loc_14685
      _ = AbcStatement_1.ht X / r + 4 * number_field_rank_parameter F r := by ring

private theorem height_sub_mul_pow_le (hr : 2 ≤ r) (hR : R.MultiplicativeMajorantFamily X) :
    w_arith.translated_modular_norm.lie_hom_of_commutator (R.a * R.ζ ^ r) ≤ AbcStatement_1.ht X + 7 * number_field_rank_parameter F r ∧
      w_arith.translated_modular_norm.lie_hom_of_commutator ((R.c - R.a) * R.ξ ^ r) ≤ AbcStatement_1.ht X + 7 * number_field_rank_parameter F r := by
  obtain ⟨hla, hlb, -⟩ := majorant_log_house_bounds hr hR
  obtain ⟨-, -, matrix_pairing_linear_map, -⟩ := field_log_bound_le (F := F) hr
  exact ⟨by linarith [number_field_log_product_bound hR.integer_data_eq hR.ha],
    by linarith [number_field_log_product_bound hR.integer_ring_data_1 hR.hb]⟩

private theorem polynomial_family_height_le (hr : 2 ≤ r) (hR : R.MultiplicativeMajorantFamily X) :
    w_arith.translated_modular_norm.lie_hom_of_commutator (integral_presentation_values R w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients) ≤ AbcStatement_1.ht X + 18 * number_field_rank_parameter F r ∧
      w_arith.translated_modular_norm.lie_hom_of_commutator (integral_presentation_values R w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122) ≤ AbcStatement_1.ht X + 18 * number_field_rank_parameter F r := by
  obtain ⟨h_le_898, h_le_4878, h_le_749, h_le_457, h_le_640, -⟩ := number_field_log_bounds hr hR
  obtain ⟨-, h_lt_818⟩ := weighted_product_height_bound hr hR
  obtain ⟨h_arg_3410, h_loc_25016⟩ := height_sub_mul_pow_le hr hR
  constructor
  · have e : integral_presentation_values R w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients =
        ((R.eval_weighted_homogeneous_scale * (R.exists_subst_hom_preserving_constant ^ r * R.nb * R.not_countable_image_ball * R.nonarchimedean_sum_le_one_mul) : ℤ) : 𝓞 F) * (R.a * R.ζ ^ r) := by
      change (R.eval_weighted_homogeneous_scale : 𝓞 F) * R.pow_le_uniform_bound * R.first_integral_parameter = _
      unfold IntegralCoefficientData.first_integral_parameter IntegralCoefficientData.pow_le_uniform_bound
      push_cast
      linear_combination (-((R.eval_weighted_homogeneous_scale : 𝓞 F) * R.ζ ^ r * (R.exists_subst_hom_preserving_constant : 𝓞 F) ^ r * R.nb * R.not_countable_image_ball)) * R.complex_linear_part_basis
    rw [e]
    linarith [translated_norm_bound_1 (R.eval_weighted_homogeneous_scale * (R.exists_subst_hom_preserving_constant ^ r * R.nb * R.not_countable_image_ball * R.nonarchimedean_sum_le_one_mul)) (R.a * R.ζ ^ r),
      integer_weight_mul_le_2 R.eval_weighted_homogeneous_scale (R.exists_subst_hom_preserving_constant ^ r * R.nb * R.not_countable_image_ball * R.nonarchimedean_sum_le_one_mul),
      integer_weight_mul_le_2 (R.exists_subst_hom_preserving_constant ^ r * R.nb * R.not_countable_image_ball) R.nonarchimedean_sum_le_one_mul,
      integer_weight_mul_le_2 (R.exists_subst_hom_preserving_constant ^ r * R.nb) R.not_countable_image_ball, integer_weight_mul_le_2 (R.exists_subst_hom_preserving_constant ^ r) R.nb]
  · have e : integral_presentation_values R w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122 =
        ((R.eval_weighted_homogeneous_scale * (R.uniform_bound_self_adjoint_integral_matrix ^ r * R.nonarchimedean_sum_le_one_mul * R.not_countable_image_ball * R.nb) : ℤ) : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
      change (R.eval_weighted_homogeneous_scale : 𝓞 F) * R.degree_height_bounds_of_power_le * R.second_integral_parameter = _
      unfold IntegralCoefficientData.second_integral_parameter IntegralCoefficientData.degree_height_bounds_of_power_le
      push_cast
      linear_combination (-((R.eval_weighted_homogeneous_scale : 𝓞 F) * R.ξ ^ r * (R.uniform_bound_self_adjoint_integral_matrix : 𝓞 F) ^ r * R.nonarchimedean_sum_le_one_mul * R.not_countable_image_ball)) * R.antilinear_part_eq
    rw [e]
    linarith [translated_norm_bound_1 (R.eval_weighted_homogeneous_scale * (R.uniform_bound_self_adjoint_integral_matrix ^ r * R.nonarchimedean_sum_le_one_mul * R.not_countable_image_ball * R.nb)) ((R.c - R.a) * R.ξ ^ r),
      integer_weight_mul_le_2 R.eval_weighted_homogeneous_scale (R.uniform_bound_self_adjoint_integral_matrix ^ r * R.nonarchimedean_sum_le_one_mul * R.not_countable_image_ball * R.nb),
      integer_weight_mul_le_2 (R.uniform_bound_self_adjoint_integral_matrix ^ r * R.nonarchimedean_sum_le_one_mul * R.not_countable_image_ball) R.nb,
      integer_weight_mul_le_2 (R.uniform_bound_self_adjoint_integral_matrix ^ r * R.nonarchimedean_sum_le_one_mul) R.not_countable_image_ball, integer_weight_mul_le_2 (R.uniform_bound_self_adjoint_integral_matrix ^ r) R.nonarchimedean_sum_le_one_mul]

private theorem presentation_height_le (hr : 2 ≤ r) (hR : R.MultiplicativeMajorantFamily X) :
    w_arith.translated_modular_norm.lie_hom_of_commutator (integral_presentation_values R w_arith.translated_modular_norm.IntegralLieBracketBasis.a) ≤ AbcStatement_1.ht X + 18 * number_field_rank_parameter F r ∧
      w_arith.translated_modular_norm.lie_hom_of_commutator (integral_presentation_values R w_arith.translated_modular_norm.IntegralLieBracketBasis.b) ≤ AbcStatement_1.ht X + 18 * number_field_rank_parameter F r ∧
      w_arith.translated_modular_norm.lie_hom_of_commutator (integral_presentation_values R w_arith.translated_modular_norm.IntegralLieBracketBasis.c) ≤ AbcStatement_1.ht X + 18 * number_field_rank_parameter F r ∧
      w_arith.translated_modular_norm.lie_hom_of_commutator (integral_presentation_values R w_arith.translated_modular_norm.IntegralLieBracketBasis.m) ≤ 14 * number_field_rank_parameter F r := by
  obtain ⟨hla, hlb, hlc⟩ := majorant_log_house_bounds hr hR
  obtain ⟨h_arg_1687, h_lt_818⟩ := weighted_product_height_bound hr hR
  have h (y : 𝓞 F) (hy : w_arith.translated_modular_norm.lie_hom_of_commutator y ≤ AbcStatement_1.ht X + 6 * number_field_rank_parameter F r) :
      w_arith.translated_modular_norm.lie_hom_of_commutator ((R.eval_weighted_homogeneous_scale : 𝓞 F) * (R.integral_constant_1 : 𝓞 F) * y) ≤
        AbcStatement_1.ht X + 18 * number_field_rank_parameter F r := by
    rw [← Int.cast_mul]
    linarith [translated_norm_bound_1 (R.eval_weighted_homogeneous_scale * R.integral_constant_1) y, integer_weight_mul_le_2 R.eval_weighted_homogeneous_scale R.integral_constant_1]
  refine ⟨h _ hla, h _ hlb, h _ hlc, ?_⟩
  change w_arith.translated_modular_norm.lie_hom_of_commutator ((R.eval_weighted_homogeneous_scale : 𝓞 F) ^ 2) ≤ _
  rw [← Int.cast_pow, log_height_int_cast]
  have := integer_power_height_le R.eval_weighted_homogeneous_scale 2
  norm_num at this
  linarith

private theorem integral_parameter_height_le (hr : 2 ≤ r) (hR : R.MultiplicativeMajorantFamily X) :
    w_arith.translated_modular_norm.lie_hom_of_commutator R.first_integral_parameter ≤ finrank ℚ F * AbcStatement_1.ht X + 11 * (finrank ℚ F * number_field_rank_parameter F r) ∧
      w_arith.translated_modular_norm.lie_hom_of_commutator R.second_integral_parameter ≤ finrank ℚ F * AbcStatement_1.ht X + 11 * (finrank ℚ F * number_field_rank_parameter F r) ∧
      w_arith.translated_modular_norm.lie_hom_of_commutator R.distinguished_algebraic_integer ≤ finrank ℚ F * AbcStatement_1.ht X + 12 * (finrank ℚ F * number_field_rank_parameter F r) := by
  obtain ⟨h_loc_24011, -, -, -, -, h_loc_5062, -⟩ := field_log_bound_le (F := F) hr
  obtain ⟨h_le_898, h_le_4878, h_le_749, h_le_457, h_le_640, -⟩ := number_field_log_bounds hr hR
  obtain ⟨hla, hlb, hlc⟩ := majorant_log_house_bounds hr hR
  obtain ⟨h_arg_3410, h_loc_25016⟩ := height_sub_mul_pow_le hr hR
  obtain ⟨hU, -⟩ := log_house_bounds_of_integral_coordinates hr hR.uniform_bound_self_adjoint_integral_matrix
  obtain ⟨hV, -⟩ := log_house_bounds_of_integral_coordinates hr hR.exists_subst_hom_preserving_constant
  obtain ⟨hW, -⟩ := log_house_bounds_of_integral_coordinates hr hR.sc
  obtain ⟨hna, hnb, hnc, -⟩ := R.hn
  have hd := one_le_chart_finrank (F := F)
  have exists_normalized_moment_derivative : (0 : ℝ) ≤ finrank ℚ F - 1 := by linarith
  have h_loc_24193 : number_field_rank_parameter F r ≤ finrank ℚ F * number_field_rank_parameter F r :=
    le_mul_of_one_le_left (by linarith [one_le_field_log_bound F]) hd
  have h_loc_10578 : ∏ j, R.transform_germ_index j ^ ex r j ≠ 0 :=
    left_ne_zero_of_mul (R.complex_linear_part_basis ▸ mul_ne_zero (Int.cast_ne_zero.mpr hna) hR.ha)
  have hV0 : ∏ j, R.ub j ^ ex r j ≠ 0 :=
    left_ne_zero_of_mul (R.antilinear_part_eq ▸ mul_ne_zero (Int.cast_ne_zero.mpr hnb) hR.hb)
  have h_ne_zero_699 : ∏ j, R.unit_of_sub_mem_nonunits j ^ ex r j ≠ 0 :=
    left_ne_zero_of_mul (R.aeval_tower_eq_eval_map ▸ mul_ne_zero (Int.cast_ne_zero.mpr hnc) R.hc)
  have la₂ : w_arith.translated_modular_norm.lie_hom_of_commutator (R.ζ ^ r * R.a₂) ≤
      finrank ℚ F * AbcStatement_1.ht X + 8 * (finrank ℚ F * number_field_rank_parameter F r) := by
    have := translated_norm_rank_bound (R.ζ ^ r * R.a₂) _ h_loc_10578
    rw [show R.ζ ^ r * R.a₂ * ∏ j, R.transform_germ_index j ^ ex r j = (R.nonarchimedean_sum_le_one_mul : 𝓞 F) * (R.a * R.ζ ^ r) by
      linear_combination (-(R.ζ ^ r)) * R.complex_linear_part_basis] at this
    linarith [translated_norm_bound_1 R.nonarchimedean_sum_le_one_mul (R.a * R.ζ ^ r),
      mul_le_mul_of_nonneg_left (hU.trans (by linarith : _ ≤ AbcStatement_1.ht X + 7 * number_field_rank_parameter F r)) exists_normalized_moment_derivative]
  have lb₂ : w_arith.translated_modular_norm.lie_hom_of_commutator (R.ξ ^ r * R.b₂) ≤
      finrank ℚ F * AbcStatement_1.ht X + 8 * (finrank ℚ F * number_field_rank_parameter F r) := by
    have := translated_norm_rank_bound (R.ξ ^ r * R.b₂) _ hV0
    rw [show R.ξ ^ r * R.b₂ * ∏ j, R.ub j ^ ex r j = (R.nb : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) by
      linear_combination (-(R.ξ ^ r)) * R.antilinear_part_eq] at this
    linarith [translated_norm_bound_1 R.nb ((R.c - R.a) * R.ξ ^ r),
      mul_le_mul_of_nonneg_left (hV.trans (by linarith : _ ≤ AbcStatement_1.ht X + 7 * number_field_rank_parameter F r)) exists_normalized_moment_derivative]
  have h_le_5500 : w_arith.translated_modular_norm.lie_hom_of_commutator R.c₂ ≤ finrank ℚ F * AbcStatement_1.ht X + 8 * (finrank ℚ F * number_field_rank_parameter F r) := by
    have := translated_norm_rank_bound R.c₂ _ h_ne_zero_699
    rw [show R.c₂ * ∏ j, R.unit_of_sub_mem_nonunits j ^ ex r j = (R.not_countable_image_ball : 𝓞 F) * R.c by rw [R.aeval_tower_eq_eval_map, mul_comm]] at this
    linarith [translated_norm_bound_1 R.not_countable_image_ball R.c, one_le_field_log_bound F,
      mul_le_mul_of_nonneg_left (hW.trans (by linarith : _ ≤ AbcStatement_1.ht X + 7 * number_field_rank_parameter F r)) exists_normalized_moment_derivative]
  refine ⟨?_, ?_, ?_⟩
  · rw [show R.first_integral_parameter = ((R.exists_subst_hom_preserving_constant ^ r * R.nb * R.not_countable_image_ball : ℤ) : 𝓞 F) * (R.ζ ^ r * R.a₂) by
      unfold IntegralCoefficientData.first_integral_parameter; push_cast; ring]
    linarith [translated_norm_bound_1 (R.exists_subst_hom_preserving_constant ^ r * R.nb * R.not_countable_image_ball) (R.ζ ^ r * R.a₂),
      integer_weight_mul_le_2 (R.exists_subst_hom_preserving_constant ^ r * R.nb) R.not_countable_image_ball, integer_weight_mul_le_2 (R.exists_subst_hom_preserving_constant ^ r) R.nb]
  · rw [show R.second_integral_parameter = ((R.uniform_bound_self_adjoint_integral_matrix ^ r * R.nonarchimedean_sum_le_one_mul * R.not_countable_image_ball : ℤ) : 𝓞 F) * (R.ξ ^ r * R.b₂) by
      unfold IntegralCoefficientData.second_integral_parameter; push_cast; ring]
    linarith [translated_norm_bound_1 (R.uniform_bound_self_adjoint_integral_matrix ^ r * R.nonarchimedean_sum_le_one_mul * R.not_countable_image_ball) (R.ξ ^ r * R.b₂),
      integer_weight_mul_le_2 (R.uniform_bound_self_adjoint_integral_matrix ^ r * R.nonarchimedean_sum_le_one_mul) R.not_countable_image_ball, integer_weight_mul_le_2 (R.uniform_bound_self_adjoint_integral_matrix ^ r) R.nonarchimedean_sum_le_one_mul]
  · rw [show R.distinguished_algebraic_integer = ((R.uniform_bound_self_adjoint_integral_matrix ^ r * R.exists_subst_hom_preserving_constant ^ r * R.nonarchimedean_sum_le_one_mul * R.nb : ℤ) : 𝓞 F) * R.c₂ by
      unfold IntegralCoefficientData.distinguished_algebraic_integer; push_cast; ring]
    linarith [translated_norm_bound_1 (R.uniform_bound_self_adjoint_integral_matrix ^ r * R.exists_subst_hom_preserving_constant ^ r * R.nonarchimedean_sum_le_one_mul * R.nb) R.c₂,
      integer_weight_mul_le_2 (R.uniform_bound_self_adjoint_integral_matrix ^ r * R.exists_subst_hom_preserving_constant ^ r * R.nonarchimedean_sum_le_one_mul) R.nb, integer_weight_mul_le_2 (R.uniform_bound_self_adjoint_integral_matrix ^ r * R.exists_subst_hom_preserving_constant ^ r) R.nonarchimedean_sum_le_one_mul,
      integer_weight_mul_le_2 (R.uniform_bound_self_adjoint_integral_matrix ^ r) (R.exists_subst_hom_preserving_constant ^ r)]

private theorem sum_parameters_norm_le (hr : 2 ≤ r) (hR : R.MultiplicativeMajorantFamily X) :
    w_arith.translated_modular_norm.lie_hom_of_commutator R.t₀ ≤ 2 * (finrank ℚ F * AbcStatement_1.ht X) + 11 * (finrank ℚ F * number_field_rank_parameter F r) ∧
      w_arith.translated_modular_norm.lie_hom_of_commutator (R.s₀ + R.t₀) ≤
        2 * (finrank ℚ F * AbcStatement_1.ht X) + 12 * (finrank ℚ F * number_field_rank_parameter F r) := by
  obtain ⟨h_loc_24011, h_loc_14685, -, -, -, -, h_arg_8837⟩ := field_log_bound_le (F := F) hr
  obtain ⟨-, -, -, -, -, h_arg_3141⟩ := number_field_log_bounds hr hR
  obtain ⟨hla, -, hlc⟩ := majorant_log_house_bounds hr hR
  have hd := one_le_chart_finrank (F := F)
  have h_loc_24193 : number_field_rank_parameter F r ≤ finrank ℚ F * number_field_rank_parameter F r :=
    le_mul_of_one_le_left (by linarith [one_le_field_log_bound F]) hd
  have hc := mul_le_mul_of_nonneg_left hR.eval_eq_zero_of_aeval_eq_zero_of_indep (by linarith : (0 : ℝ) ≤ finrank ℚ F)
  have hc0 := mul_nonneg (by linarith : (0 : ℝ) ≤ finrank ℚ F) (modular_norm_nonneg R.c)
  have ls₀ : w_arith.translated_modular_norm.lie_hom_of_commutator R.s₀ ≤ finrank ℚ F * AbcStatement_1.ht X + 2 * (finrank ℚ F * number_field_rank_parameter F r) := by
    linarith [hR.field_equality]
  have h_lt_1203 : w_arith.translated_modular_norm.lie_hom_of_commutator R.t₀ ≤
      2 * (finrank ℚ F * AbcStatement_1.ht X) + 11 * (finrank ℚ F * number_field_rank_parameter F r) := by
    have := translated_norm_rank_bound R.t₀ R.c R.hc
    rw [show R.t₀ * R.c = (R.M₀ : 𝓞 F) + -(R.s₀ * R.a) by linear_combination R.leibniz_defect_le_1] at this
    have hsum := modular_norm_bound (R.M₀ : 𝓞 F) (-(R.s₀ * R.a))
    rw [log_height_int_cast, norm_neg_2] at hsum
    linarith [max_le_add_of_nonneg (integer_log_size_nonneg R.M₀) (modular_norm_nonneg (R.s₀ * R.a)),
      modular_size_mul_le R.s₀ R.a, mul_le_mul_of_nonneg_left hlc (by linarith : (0 : ℝ) ≤ finrank ℚ F - 1),
      one_le_field_log_bound F]
  have hmax : max (w_arith.translated_modular_norm.lie_hom_of_commutator R.s₀) (w_arith.translated_modular_norm.lie_hom_of_commutator R.t₀) ≤
      2 * (finrank ℚ F * AbcStatement_1.ht X) + 11 * (finrank ℚ F * number_field_rank_parameter F r) :=
    max_le (by linarith [one_le_field_log_bound F]) h_lt_1203
  exact ⟨h_lt_1203, by linarith [modular_norm_bound R.s₀ R.t₀, one_le_field_log_bound F]⟩

private theorem presentation_values_norm_le (hr : 2 ≤ r) (hR : R.MultiplicativeMajorantFamily X)
    (h_loc_15676 : 100 * number_field_rank_parameter F r ≤ AbcStatement_1.ht X) (x : w_arith.translated_modular_norm.IntegralLieBracketBasis r) :
    w_arith.translated_modular_norm.lie_hom_of_commutator (integral_presentation_values R x) ≤ 10 * finrank ℚ F * AbcStatement_1.ht X := by
  obtain ⟨h_loc_24011, -, -, -, -, h_loc_5062, -⟩ := field_log_bound_le (F := F) hr
  obtain ⟨hla, hlb, hlc⟩ := majorant_log_house_bounds hr hR
  obtain ⟨h_loc_8361, h_arg_5956⟩ := polynomial_family_height_le hr hR
  obtain ⟨la, lb, lc, lm⟩ := presentation_height_le hr hR
  obtain ⟨la₁, lb₁, h_arg_1652⟩ := integral_parameter_height_le hr hR
  obtain ⟨h_lt_1203, smooth_exterior_expression⟩ := sum_parameters_norm_le hr hR
  obtain ⟨-, ga, transform_germ_index⟩ := log_house_bounds_of_integral_coordinates hr hR.uniform_bound_self_adjoint_integral_matrix
  obtain ⟨-, gb, ub⟩ := log_house_bounds_of_integral_coordinates hr hR.exists_subst_hom_preserving_constant
  obtain ⟨-, gc, unit_of_sub_mem_nonunits⟩ := log_house_bounds_of_integral_coordinates hr hR.sc
  have hd := one_le_chart_finrank (F := F)
  have hL := one_le_field_log_bound F
  have hT : 0 ≤ number_field_rank_parameter F r := by linarith
  have hH : 0 ≤ AbcStatement_1.ht X := by linarith
  have h_loc_24193 : number_field_rank_parameter F r ≤ finrank ℚ F * number_field_rank_parameter F r := le_mul_of_one_le_left hT hd
  have h_le_6266 : AbcStatement_1.ht X ≤ finrank ℚ F * AbcStatement_1.ht X := le_mul_of_one_le_left hH hd
  have h_le_7695 : 100 * (finrank ℚ F * number_field_rank_parameter F r) ≤ finrank ℚ F * AbcStatement_1.ht X := by
    linarith [mul_le_mul_of_nonneg_left h_loc_15676 (by linarith : (0 : ℝ) ≤ finrank ℚ F)]
  obtain ⟨lα, h_loc_24667⟩ : w_arith.translated_modular_norm.lie_hom_of_commutator (integral_presentation_values R w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling) ≤ AbcStatement_1.ht X + 4 * number_field_rank_parameter F r ∧
      w_arith.translated_modular_norm.lie_hom_of_commutator (integral_presentation_values R w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100) ≤ AbcStatement_1.ht X + 4 * number_field_rank_parameter F r := by
    have h_loc_2273 : AbcStatement_1.ht X / r ≤ AbcStatement_1.ht X :=
      div_le_self hH (by exact_mod_cast (by omega : 1 ≤ r))
    obtain ⟨lα, h_loc_24667⟩ := local_statistic_height_le hr hR
    exact ⟨lα.trans (add_le_add_left h_loc_2273 _), h_loc_24667.trans (add_le_add_left h_loc_2273 _)⟩
  rcases x with i | i | ⟨v, j⟩
  · fin_cases i
    · exact lα.trans (by linarith)
    · exact h_loc_24667.trans (by linarith)
    · exact h_loc_8361.trans (by linarith)
    · exact h_arg_5956.trans (by linarith)
    · exact la.trans (by linarith)
    · exact lb.trans (by linarith)
    · exact lc.trans (by linarith)
    · exact lm.trans (by linarith)
    · exact h_lt_1203.trans (by linarith)
    · exact smooth_exterior_expression.trans (by linarith)
    · change w_arith.translated_modular_norm.lie_hom_of_commutator R.distinguished_integer_1 ≤ _
      unfold IntegralCoefficientData.distinguished_integer_1
      linarith [modular_size_mul_le ((∏ j, R.transform_germ_index j ^ (ex r j - 1)) * ∏ j, R.ub j ^ (ex r j - 1))
          (∏ j, R.unit_of_sub_mem_nonunits j ^ (ex r j - 1)),
        modular_size_mul_le (∏ j, R.transform_germ_index j ^ (ex r j - 1)) (∏ j, R.ub j ^ (ex r j - 1))]
  · fin_cases i
    · change w_arith.translated_modular_norm.lie_hom_of_commutator (R.t₀ * R.second_integral_parameter * R.distinguished_algebraic_integer) ≤ _
      linarith [modular_size_mul_le (R.t₀ * R.second_integral_parameter) R.distinguished_algebraic_integer, modular_size_mul_le R.t₀ R.second_integral_parameter]
    · change w_arith.translated_modular_norm.lie_hom_of_commutator ((R.s₀ + R.t₀) * R.first_integral_parameter * R.distinguished_algebraic_integer) ≤ _
      linarith [modular_size_mul_le ((R.s₀ + R.t₀) * R.first_integral_parameter) R.distinguished_algebraic_integer,
        modular_size_mul_le (R.s₀ + R.t₀) R.first_integral_parameter]
    · change w_arith.translated_modular_norm.lie_hom_of_commutator (R.t₀ * R.second_integral_parameter * R.first_integral_parameter -
        (R.s₀ + R.t₀) * R.first_integral_parameter * R.second_integral_parameter) ≤ _
      have hsub := modular_norm_bound (R.t₀ * R.second_integral_parameter * R.first_integral_parameter)
        (-((R.s₀ + R.t₀) * R.first_integral_parameter * R.second_integral_parameter))
      rw [norm_neg_2, ← sub_eq_add_neg] at hsub
      have hmax : max (w_arith.translated_modular_norm.lie_hom_of_commutator (R.t₀ * R.second_integral_parameter * R.first_integral_parameter))
          (w_arith.translated_modular_norm.lie_hom_of_commutator ((R.s₀ + R.t₀) * R.first_integral_parameter * R.second_integral_parameter)) ≤
          4 * (finrank ℚ F * AbcStatement_1.ht X) + 34 * (finrank ℚ F * number_field_rank_parameter F r) :=
        max_le
          (by linarith [modular_size_mul_le (R.t₀ * R.second_integral_parameter) R.first_integral_parameter, modular_size_mul_le R.t₀ R.second_integral_parameter])
          (by linarith [modular_size_mul_le ((R.s₀ + R.t₀) * R.first_integral_parameter) R.second_integral_parameter,
            modular_size_mul_le (R.s₀ + R.t₀) R.first_integral_parameter])
      linarith
  · fin_cases v
    · exact (transform_germ_index j).trans (by linarith)
    · exact (ub j).trans (by linarith)
    · exact (unit_of_sub_mem_nonunits j).trans (by linarith)

end invariant_pair_family

theorem majorant_log_height_bound {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 2 ≤ r) (X : F)
    (R : IntegralCoefficientData F r) (hR : R.MultiplicativeMajorantFamily X)
    (h_loc_15676 : (combined_polynomial_bound_1 (finrank ℚ F) r : ℝ) * w_arith.translated_modular_norm.number_field_log_bound F ≤ AbcStatement_1.ht X) :
    (∀ x, w_arith.translated_modular_norm.lie_hom_of_commutator (integral_presentation_values R x) ≤ 10 * finrank ℚ F * AbcStatement_1.ht X) ∧
      (∀ x ∈ ({w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122, w_arith.translated_modular_norm.IntegralLieBracketBasis.a, w_arith.translated_modular_norm.IntegralLieBracketBasis.b, w_arith.translated_modular_norm.IntegralLieBracketBasis.c} :
          Set (w_arith.translated_modular_norm.IntegralLieBracketBasis r)),
        w_arith.translated_modular_norm.lie_hom_of_commutator (integral_presentation_values R x) ≤ AbcStatement_1.ht X + combined_polynomial_bound_1 (finrank ℚ F) r * w_arith.translated_modular_norm.number_field_log_bound F) ∧
      (w_arith.translated_modular_norm.lie_hom_of_commutator (integral_presentation_values R w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling) ≤
          AbcStatement_1.ht X / r + combined_polynomial_bound_1 (finrank ℚ F) r * w_arith.translated_modular_norm.number_field_log_bound F ∧
        w_arith.translated_modular_norm.lie_hom_of_commutator (integral_presentation_values R w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100) ≤
          AbcStatement_1.ht X / r + combined_polynomial_bound_1 (finrank ℚ F) r * w_arith.translated_modular_norm.number_field_log_bound F) ∧
      w_arith.translated_modular_norm.lie_hom_of_commutator (integral_presentation_values R w_arith.translated_modular_norm.IntegralLieBracketBasis.m) ≤ combined_polynomial_bound_1 (finrank ℚ F) r * w_arith.translated_modular_norm.number_field_log_bound F := by
  rw [number_field_log_bound_eq_scaled] at h_loc_15676 ⊢
  obtain ⟨h_loc_8361, h_arg_5956⟩ := polynomial_family_height_le hr hR
  obtain ⟨la, lb, lc, lm⟩ := presentation_height_le hr hR
  have hT : 0 ≤ number_field_rank_parameter F r := by
    linarith [(field_log_bound_le (F := F) hr).1, one_le_field_log_bound F]
  refine ⟨presentation_values_norm_le hr hR h_loc_15676, fun x hx => ?_, ?_, by linarith⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> linarith
  · have h4 : 4 * number_field_rank_parameter F r ≤ 100 * number_field_rank_parameter F r := by linarith
    obtain ⟨lα, h_loc_24667⟩ := local_statistic_height_le hr hR
    exact ⟨lα.trans (add_le_add_right h4 _), h_loc_24667.trans (add_le_add_right h4 _)⟩

end ExplicitBounds_1.NumberFieldIdeals_2

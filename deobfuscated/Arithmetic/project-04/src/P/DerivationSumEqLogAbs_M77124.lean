import P.ShiftedPolynomialRelations_M83255
import P.FgAdjoinAndIsTranscendenceBasis_M11848

noncomputable section
namespace w_arith.F
open NumberField Module w_arith.translated_modular_norm
open Ari_102.Pri_101.PrimeSupport_2 (ex)

theorem height_pow_le_2 (x : ℤ) : ∀ n : ℕ, derivation_finset_prod (x ^ n) ≤ n * derivation_finset_prod x
  | 0 => by simp [derivation_finset_prod]
  | n + 1 => by
    rw [pow_succ]
    have h1 := integer_height_mul_le (x ^ n) x
    have h2 := height_pow_le_2 x n
    push_cast
    linarith

theorem derivation_sum_eq_log_abs (n : ℤ) (hn : n ≠ 0) : derivation_finset_prod n = Real.log |(n : ℝ)| := by
  unfold derivation_finset_prod
  rw [max_eq_right]
  exact_mod_cast Int.one_le_abs hn

theorem one_le_ex_1 (r : ℕ) (hr : 2 ≤ r) (j : Fin (r ^ 2 + 1)) : 1 ≤ ex r j := by
  unfold ex
  split_ifs with h
  · omega
  · have : (j : ℕ) ≠ 0 := fun h' => h (Fin.ext h')
    omega

set_option maxHeartbeats 1000000 in
theorem finite_polynomial_family_bound_1 : arithmetic_specialization_condition_6 := by
  intro hL F _ _ r hr X R hB hh
  obtain ⟨hX, ha, hb, eval_eq_zero_of_aeval_eq_zero_of_indep, bounded_aeval_int, map_polynomial_family_comp, h_arg_1563, gcd, inv_product_pos_and_le_inv_mul_pow, ⟨h_arg_1378, h_arg_9234, h_arg_2731⟩, ⟨exists_uniform_quadratic_action_bound, h_loc_10522, h_arg_11585⟩, ⟨semiconj_complexify_pow, polynomial_bound_property, h_arg_5598⟩,
    ⟨h_arg_14616, h_arg_9830, h_arg_12739⟩, ⟨h_arg_2880, h_arg_9184, h_arg_7037⟩, integer_ring_eq, field_equality⟩ := hB
  obtain ⟨hna, hnb, hnc, hsa, qua_113, first_period_eq⟩ := R.hn
  have lmul : ∀ x y : 𝓞 F, lie_hom_of_commutator (x * y) ≤ lie_hom_of_commutator x + lie_hom_of_commutator y := fun x y => (hL F x y).1
  have residue_basis_lifts_add_1 : ∀ x y : 𝓞 F, lie_hom_of_commutator (x + y) ≤ max (lie_hom_of_commutator x) (lie_hom_of_commutator y) + 1 := fun x y => (hL F x y).2.1
  have polynomial_subspace_neg_top : ∀ x : 𝓞 F, lie_hom_of_commutator (-x) = lie_hom_of_commutator x := fun x => (hL F x 0).2.2.1
  have h_loc_12883 : ∀ x : 𝓞 F, 0 ≤ lie_hom_of_commutator x := fun x => (hL F x 0).2.2.2.1
  have primitive_root_specialization : ∀ x y : 𝓞 F, y ≠ 0 → lie_hom_of_commutator x ≤ lie_hom_of_commutator (x * y) + ((finrank ℚ F : ℝ) - 1) * lie_hom_of_commutator y :=
    fun x y hy => (hL F x y).2.2.2.2.1 hy
  have h_loc_21714 : ∀ x : 𝓞 F, x ≠ 0 → log_residue_norm x ≤ (finrank ℚ F : ℝ) * lie_hom_of_commutator x :=
    fun x hx => ((hL F x x).2.2.2.2.2.1 hx).2
  have lint : ∀ n : ℤ, lie_hom_of_commutator (n : 𝓞 F) = derivation_finset_prod n := fun n => ((hL F 0 0).2.2.2.2.2.2.2 n).1
  have lsub : ∀ x y : 𝓞 F, lie_hom_of_commutator (x - y) ≤ max (lie_hom_of_commutator x) (lie_hom_of_commutator y) + 1 := fun x y => by
    have := residue_basis_lifts_add_1 x (-y)
    rw [polynomial_subspace_neg_top y, ← sub_eq_add_neg] at this
    exact this
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have coefficient_norm_4 : 1 ≤ number_field_log_bound F := one_le_number_field_log_bound_1 F
  have rea_104 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hE : ((integral_degree_bound_5 (finrank ℚ F) : ℕ) : ℝ) = 100 * ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    unfold integral_degree_bound_5; push_cast; ring
  have hcF : ((ideal_complexity_bound (finrank ℚ F) r : ℕ) : ℝ) =
      100 * (((integral_degree_bound_5 (finrank ℚ F) : ℕ) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4) := by
    unfold ideal_complexity_bound; push_cast; ring
  set L : ℝ := number_field_log_bound F with h_le_2234
  set H : ℝ := AbcStatement_1.ht X with h_loc_20275
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ((integral_degree_bound_5 (finrank ℚ F) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4) * L := ⟨_, rfl⟩
  have has_matrix_derivative_at_ratio : 0 ≤ (finrank ℚ F : ℝ) := by linarith
  have h_lt_325 : 0 ≤ L := by linarith
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have hlo_128 : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ (by linarith)
  have h_loc_20398 : (r : ℝ) ≤ (r : ℝ) ^ 4 := by
    calc (r : ℝ) = r * 1 := by ring
      _ ≤ r * r ^ 3 := mul_le_mul_of_nonneg_left hlo_128 hr0
      _ = r ^ 4 := by ring
  have h_loc_7583 : (0 : ℝ) ≤ (r : ℝ) ^ 4 := by positivity
  have hlo_173 : (finrank ℚ F : ℝ) + 1 ≤ ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    have h1 : (1 : ℝ) ≤ ((finrank ℚ F : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
    calc (finrank ℚ F : ℝ) + 1 = ((finrank ℚ F : ℝ) + 1) * 1 := by ring
      _ ≤ ((finrank ℚ F : ℝ) + 1) * ((finrank ℚ F : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = ((finrank ℚ F : ℝ) + 1) ^ 3 := by ring
  have number_field_polynomial_4 : 100 * ((finrank ℚ F : ℝ) + 1) ≤ (integral_degree_bound_5 (finrank ℚ F) : ℝ) := by rw [hE]; linarith
  have hQ : ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4 = (finrank ℚ F : ℝ) * (r : ℝ) ^ 4 + (r : ℝ) ^ 4 := by ring
  have h_le_7993 : 0 ≤ (finrank ℚ F : ℝ) * (r : ℝ) ^ 4 := mul_nonneg has_matrix_derivative_at_ratio h_loc_7583
  have hrd : (r : ℝ) * (finrank ℚ F : ℝ) ≤ (r : ℝ) ^ 4 * (finrank ℚ F : ℝ) := mul_le_mul_of_nonneg_right h_loc_20398 has_matrix_derivative_at_ratio
  have tof : ∀ c : ℝ, c ≤ (integral_degree_bound_5 (finrank ℚ F) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4 → c * L ≤ T := fun c hc => by
    rw [hT]; exact mul_le_mul_of_nonneg_right hc h_lt_325
  have h_loc_24011 : 1 * L ≤ T := tof 1 (by linarith)
  have h_loc_14685 : (finrank ℚ F : ℝ) * L ≤ T := tof (finrank ℚ F : ℝ) (by linarith)
  have matrix_pairing_linear_map : (r : ℝ) * L ≤ T := tof r (by linarith)
  have h_loc_2590 : (r : ℝ) * (finrank ℚ F : ℝ) * L ≤ T := tof _ (by linarith)
  have h_loc_5062 : (r : ℝ) ^ 4 * L ≤ T := tof _ (by linarith)
  have h_loc_1481 : (r : ℝ) ^ 4 * (finrank ℚ F : ℝ) * L ≤ T := tof _ (by linarith)
  have h_loc_22193 : (integral_degree_bound_5 (finrank ℚ F) : ℝ) * L ≤ T := tof (integral_degree_bound_5 (finrank ℚ F) : ℝ) (by linarith)
  have h_le_6417 : (finrank ℚ F : ℝ) ≤ (finrank ℚ F : ℝ) * L := le_mul_of_one_le_right has_matrix_derivative_at_ratio coefficient_norm_4
  have t1 : 1 ≤ T := by linarith
  have h_loc_17254 : 3 * (finrank ℚ F : ℝ) + 1 ≤ 4 * T := by linarith
  have adjoint_relation_of_local_coordinates : 0 ≤ T := by linarith
  have h_loc_18083 : 100 * T ≤ H := by
    have : 100 * T = ((ideal_complexity_bound (finrank ℚ F) r : ℕ) : ℝ) * L := by rw [hcF, hT]; ring
    linarith
  have H0 : 0 ≤ H := by linarith
  have h_loc_7785 : (finrank ℚ F : ℝ) * T ≤ (finrank ℚ F : ℝ) * H / 100 := by
    have := mul_le_mul_of_nonneg_left (show T ≤ H / 100 by linarith) has_matrix_derivative_at_ratio
    linarith [show (finrank ℚ F : ℝ) * (H / 100) = (finrank ℚ F : ℝ) * H / 100 by ring]
  have h_le_6266 : H ≤ (finrank ℚ F : ℝ) * H := le_mul_of_one_le_left H0 hd
  have h_le_2681 : T ≤ (finrank ℚ F : ℝ) * T := le_mul_of_one_le_left adjoint_relation_of_local_coordinates hd
  have exists_normalized_moment_derivative : 0 ≤ (finrank ℚ F : ℝ) - 1 := by linarith
  have h_le_8081 : 0 ≤ (finrank ℚ F : ℝ) * H := mul_nonneg has_matrix_derivative_at_ratio H0
  have h_le_4640 : 0 ≤ (finrank ℚ F : ℝ) * T := mul_nonneg has_matrix_derivative_at_ratio adjoint_relation_of_local_coordinates
  have hla : lie_hom_of_commutator R.a ≤ H + 6 * T := by linarith
  have hlc : lie_hom_of_commutator R.c ≤ H + 6 * T := by linarith
  have hlb : lie_hom_of_commutator (R.c - R.a) ≤ H + 6 * T := by linarith
  have h_le_8455 : derivation_finset_prod R.M₀ ≤ 2 * T := by rw [derivation_sum_eq_log_abs _ first_period_eq]; linarith
  have pow_le_pow_mul_1 : ∀ s : ℤ, s ≠ 0 → Real.log |(s : ℝ)| ≤ (finrank ℚ F : ℝ) * L → derivation_finset_prod (s ^ r) ≤ T := fun s hs h1 => by
    have h2 := height_pow_le_2 s r
    rw [derivation_sum_eq_log_abs _ hs] at h2
    have h3 := mul_le_mul_of_nonneg_left h1 hr0
    linarith
  have h_le_898 : derivation_finset_prod (R.uniform_bound_self_adjoint_integral_matrix ^ r) ≤ T := pow_le_pow_mul_1 _ hsa h_arg_14616
  have h_le_4878 : derivation_finset_prod (R.exists_subst_hom_preserving_constant ^ r) ≤ T := pow_le_pow_mul_1 _ qua_113 h_arg_2880
  have exists_factorial_unit_bound : ∀ s : ℤ, s ≠ 0 → Real.log |(s : ℝ)| ≤ (r : ℝ) ^ 4 * (finrank ℚ F : ℝ) * L → derivation_finset_prod s ≤ T := fun s hs h1 => by
    rw [derivation_sum_eq_log_abs _ hs]; linarith
  have h_le_749 : derivation_finset_prod R.nonarchimedean_sum_le_one_mul ≤ T := exists_factorial_unit_bound _ hna h_arg_1378
  have h_le_457 : derivation_finset_prod R.nb ≤ T := exists_factorial_unit_bound _ hnb exists_uniform_quadratic_action_bound
  have h_le_640 : derivation_finset_prod R.not_countable_image_ball ≤ T := exists_factorial_unit_bound _ hnc semiconj_complexify_pow
  have pm := integer_height_mul_le
  have h_le_3973 : derivation_finset_prod R.M₁ ≤ 5 * T := by
    unfold ShiftedPolynomialRelations.M₁
    have := pm (R.uniform_bound_self_adjoint_integral_matrix ^ r * R.exists_subst_hom_preserving_constant ^ r * R.nonarchimedean_sum_le_one_mul * R.nb) R.not_countable_image_ball
    have := pm (R.uniform_bound_self_adjoint_integral_matrix ^ r * R.exists_subst_hom_preserving_constant ^ r * R.nonarchimedean_sum_le_one_mul) R.nb
    have := pm (R.uniform_bound_self_adjoint_integral_matrix ^ r * R.exists_subst_hom_preserving_constant ^ r) R.nonarchimedean_sum_le_one_mul
    have := pm (R.uniform_bound_self_adjoint_integral_matrix ^ r) (R.exists_subst_hom_preserving_constant ^ r)
    linarith
  have h_lt_818 : derivation_finset_prod R.μ ≤ 7 * T := by
    unfold ShiftedPolynomialRelations.μ; have := pm R.M₀ R.M₁; linarith
  have prime_dvd_of_deriv_eq_zero_of_residue_eq_zero : ∀ n : ℤ, n ≠ 0 → (n : 𝓞 F) ≠ 0 := fun n hn => Int.cast_ne_zero.mpr hn
  have complex_linear_part_basis : (R.nonarchimedean_sum_le_one_mul : 𝓞 F) * R.a = R.U * R.a₂ := R.complex_linear_part_basis
  have antilinear_part_eq : (R.nb : 𝓞 F) * (R.c - R.a) = R.V * R.b₂ := R.antilinear_part_eq
  have aeval_tower_eq_eval_map : (R.not_countable_image_ball : 𝓞 F) * R.c = R.W * R.c₂ := R.aeval_tower_eq_eval_map
  have leibniz_defect_le_1 : R.s₀ * R.a + R.t₀ * R.c = R.M₀ := R.leibniz_defect_le_1
  have hc0 : R.c ≠ 0 := R.hc
  have hU : R.U ≠ 0 := fun h0 => mul_ne_zero (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero _ hna) ha (by rw [complex_linear_part_basis, h0, zero_mul])
  have hV : R.V ≠ 0 := fun h0 => mul_ne_zero (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero _ hnb) hb (by rw [antilinear_part_eq, h0, zero_mul])
  have hW : R.W ≠ 0 := fun h0 => mul_ne_zero (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero _ hnc) hc0 (by rw [aeval_tower_eq_eval_map, h0, zero_mul])
  have h_loc_318 : lie_hom_of_commutator R.U ≤ H + 7 * T := by
    have : lie_hom_of_commutator R.U ≤ lie_hom_of_commutator R.a + (r : ℝ) ^ 4 * L := h_arg_9234 (fun j => ex r j) (fun j => le_rfl)
    linarith
  have h_loc_5738 : lie_hom_of_commutator R.V ≤ H + 7 * T := by
    have : lie_hom_of_commutator R.V ≤ lie_hom_of_commutator (R.c - R.a) + (r : ℝ) ^ 4 * L := h_loc_10522 (fun j => ex r j) (fun j => le_rfl)
    linarith
  have has_lift : lie_hom_of_commutator R.W ≤ H + 7 * T := by
    have : lie_hom_of_commutator R.W ≤ lie_hom_of_commutator R.c + (r : ℝ) ^ 4 * L := polynomial_bound_property (fun j => ex r j) (fun j => le_rfl)
    linarith
  have h_loc_8797 : ∀ (u : Fin (r ^ 2 + 1) → 𝓞 F) (y : 𝓞 F),
      (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) → lie_hom_of_commutator (∏ j, u j ^ k j) ≤ lie_hom_of_commutator y + (r : ℝ) ^ 4 * L) →
      lie_hom_of_commutator y ≤ H + 6 * T → lie_hom_of_commutator (∏ j, u j ^ (ex r j - 1)) ≤ H + 7 * T := fun u y hs hy => by
    have := hs (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    linarith
  have root_system_element : ∀ (u : Fin (r ^ 2 + 1) → 𝓞 F) (y : 𝓞 F),
      (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) → lie_hom_of_commutator (∏ j, u j ^ k j) ≤ lie_hom_of_commutator y + (r : ℝ) ^ 4 * L) →
      lie_hom_of_commutator y ≤ H + 6 * T → ∀ j, lie_hom_of_commutator (u j) ≤ H + 7 * T := fun u y hs hy j => by
    have h1 := hs (fun i => if i = j then 1 else 0) (fun i => by
      split_ifs with hij
      · subst hij; exact one_le_ex_1 r hr i
      · exact Nat.zero_le _)
    have h2 : (∏ i, u i ^ (if i = j then 1 else 0)) = u j := by
      rw [Finset.prod_eq_single j (fun i _ hij => by simp [hij]) (fun hj => absurd (Finset.mem_univ j) hj)]
      simp
    rw [h2] at h1
    linarith
  have h_le_5575 : lie_hom_of_commutator (R.a * R.ζ ^ r) ≤ H + 7 * T := by
    have h1 : log_residue_norm R.a / (finrank ℚ F : ℝ) ≤ lie_hom_of_commutator R.a := by
      rw [div_le_iff₀ (by linarith)]; have := h_loc_21714 R.a ha; linarith
    linarith
  have h_le_6364 : lie_hom_of_commutator ((R.c - R.a) * R.ξ ^ r) ≤ H + 7 * T := by
    have h1 : log_residue_norm (R.c - R.a) / (finrank ℚ F : ℝ) ≤ lie_hom_of_commutator (R.c - R.a) := by
      rw [div_le_iff₀ (by linarith)]; have := h_loc_21714 _ hb; linarith
    linarith
  have quotient_mem_of_mul_eq : ∀ s : ℝ, 0 ≤ s → (H + s) / r ≤ H / r + s / 2 := fun s hs => by
    rw [add_div]
    have : s / r ≤ s / 2 := div_le_div_of_nonneg_left hs (by norm_num) rea_104
    linarith
  have h_le_5857 : lie_hom_of_commutator (integral_presentation_values R IntegralLieBracketBasis.exists_bounded_projective_scaling) ≤ H / r + 4 * T := by
    show lie_hom_of_commutator R.α ≤ _
    have h1 : lie_hom_of_commutator R.a / r ≤ (H + 6 * T) / r := div_le_div_of_nonneg_right hla hr0
    have := quotient_mem_of_mul_eq (6 * T) (by linarith)
    linarith
  have h_le_4335 : lie_hom_of_commutator (integral_presentation_values R IntegralLieBracketBasis.loc_100) ≤ H / r + 4 * T := by
    show lie_hom_of_commutator R.β ≤ _
    have h1 : lie_hom_of_commutator (R.c - R.a) / r ≤ (H + 6 * T) / r := div_le_div_of_nonneg_right hlb hr0
    have := quotient_mem_of_mul_eq (6 * T) (by linarith)
    linarith
  have exists_residue_relation : lie_hom_of_commutator (integral_presentation_values R IntegralLieBracketBasis.exists_polynomial_circuit_coefficients) ≤ H + 18 * T := by
    have e : integral_presentation_values R IntegralLieBracketBasis.exists_polynomial_circuit_coefficients = ((R.μ * (R.exists_subst_hom_preserving_constant ^ r * R.nb * R.not_countable_image_ball * R.nonarchimedean_sum_le_one_mul) : ℤ) : 𝓞 F) * (R.a * R.ζ ^ r) := by
      show (R.μ : 𝓞 F) * R.U * R.a₁ = _
      unfold ShiftedPolynomialRelations.a₁; push_cast
      linear_combination (-((R.μ : 𝓞 F) * R.ζ ^ r * (R.exists_subst_hom_preserving_constant : 𝓞 F) ^ r * R.nb * R.not_countable_image_ball)) * complex_linear_part_basis
    rw [e]
    have h1 := lmul ((R.μ * (R.exists_subst_hom_preserving_constant ^ r * R.nb * R.not_countable_image_ball * R.nonarchimedean_sum_le_one_mul) : ℤ) : 𝓞 F) (R.a * R.ζ ^ r)
    rw [lint] at h1
    have := pm R.μ (R.exists_subst_hom_preserving_constant ^ r * R.nb * R.not_countable_image_ball * R.nonarchimedean_sum_le_one_mul)
    have := pm (R.exists_subst_hom_preserving_constant ^ r * R.nb * R.not_countable_image_ball) R.nonarchimedean_sum_le_one_mul
    have := pm (R.exists_subst_hom_preserving_constant ^ r * R.nb) R.not_countable_image_ball
    have := pm (R.exists_subst_hom_preserving_constant ^ r) R.nb
    linarith
  have intertwining_of_separated_weights : lie_hom_of_commutator (integral_presentation_values R IntegralLieBracketBasis.exi_122) ≤ H + 18 * T := by
    have e : integral_presentation_values R IntegralLieBracketBasis.exi_122 = ((R.μ * (R.uniform_bound_self_adjoint_integral_matrix ^ r * R.nonarchimedean_sum_le_one_mul * R.not_countable_image_ball * R.nb) : ℤ) : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
      show (R.μ : 𝓞 F) * R.V * R.b₁ = _
      unfold ShiftedPolynomialRelations.b₁; push_cast
      linear_combination (-((R.μ : 𝓞 F) * R.ξ ^ r * (R.uniform_bound_self_adjoint_integral_matrix : 𝓞 F) ^ r * R.nonarchimedean_sum_le_one_mul * R.not_countable_image_ball)) * antilinear_part_eq
    rw [e]
    have h1 := lmul ((R.μ * (R.uniform_bound_self_adjoint_integral_matrix ^ r * R.nonarchimedean_sum_le_one_mul * R.not_countable_image_ball * R.nb) : ℤ) : 𝓞 F) ((R.c - R.a) * R.ξ ^ r)
    rw [lint] at h1
    have := pm R.μ (R.uniform_bound_self_adjoint_integral_matrix ^ r * R.nonarchimedean_sum_le_one_mul * R.not_countable_image_ball * R.nb)
    have := pm (R.uniform_bound_self_adjoint_integral_matrix ^ r * R.nonarchimedean_sum_le_one_mul * R.not_countable_image_ball) R.nb
    have := pm (R.uniform_bound_self_adjoint_integral_matrix ^ r * R.nonarchimedean_sum_le_one_mul) R.not_countable_image_ball
    have := pm (R.uniform_bound_self_adjoint_integral_matrix ^ r) R.nonarchimedean_sum_le_one_mul
    linarith
  have h_loc_16812 : ∀ y : 𝓞 F, lie_hom_of_commutator y ≤ H + 6 * T → lie_hom_of_commutator ((R.μ : 𝓞 F) * (R.M₁ : 𝓞 F) * y) ≤ H + 18 * T := fun y hy => by
    have e : (R.μ : 𝓞 F) * (R.M₁ : 𝓞 F) * y = ((R.μ * R.M₁ : ℤ) : 𝓞 F) * y := by push_cast; ring
    rw [e]
    have h1 := lmul ((R.μ * R.M₁ : ℤ) : 𝓞 F) y
    rw [lint] at h1
    have := pm R.μ R.M₁
    linarith
  have legendre_parameter : lie_hom_of_commutator (integral_presentation_values R IntegralLieBracketBasis.a) ≤ H + 18 * T := h_loc_16812 _ hla
  have h_le_5680 : lie_hom_of_commutator (integral_presentation_values R IntegralLieBracketBasis.b) ≤ H + 18 * T := h_loc_16812 _ hlb
  have h_le_120 : lie_hom_of_commutator (integral_presentation_values R IntegralLieBracketBasis.c) ≤ H + 18 * T := h_loc_16812 _ hlc
  have lm : lie_hom_of_commutator (integral_presentation_values R IntegralLieBracketBasis.m) ≤ 14 * T := by
    show lie_hom_of_commutator ((R.μ : 𝓞 F) ^ 2) ≤ _
    rw [pow_two]
    have := lmul (R.μ : 𝓞 F) (R.μ : 𝓞 F)
    rw [lint] at this
    linarith
  have extension_submodule_condition : lie_hom_of_commutator (R.ζ ^ r * R.a₂) ≤ (finrank ℚ F : ℝ) * H + 8 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.ζ ^ r * R.a₂ * R.U = (R.nonarchimedean_sum_le_one_mul : 𝓞 F) * (R.a * R.ζ ^ r) := by
      linear_combination (-(R.ζ ^ r)) * complex_linear_part_basis
    have h1 := primitive_root_specialization (R.ζ ^ r * R.a₂) R.U hU
    rw [e] at h1
    have h2 := lmul (R.nonarchimedean_sum_le_one_mul : 𝓞 F) (R.a * R.ζ ^ r)
    rw [lint] at h2
    have h3 := mul_le_mul_of_nonneg_left h_loc_318 exists_normalized_moment_derivative
    linarith
  have backward_orbit_bound : lie_hom_of_commutator (R.ξ ^ r * R.b₂) ≤ (finrank ℚ F : ℝ) * H + 8 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.ξ ^ r * R.b₂ * R.V = (R.nb : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
      linear_combination (-(R.ξ ^ r)) * antilinear_part_eq
    have h1 := primitive_root_specialization (R.ξ ^ r * R.b₂) R.V hV
    rw [e] at h1
    have h2 := lmul (R.nb : 𝓞 F) ((R.c - R.a) * R.ξ ^ r)
    rw [lint] at h2
    have h3 := mul_le_mul_of_nonneg_left h_loc_5738 exists_normalized_moment_derivative
    linarith
  have h_le_3026 : lie_hom_of_commutator R.c₂ ≤ (finrank ℚ F : ℝ) * H + 8 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.c₂ * R.W = (R.not_countable_image_ball : 𝓞 F) * R.c := by linear_combination (-1 : 𝓞 F) * aeval_tower_eq_eval_map
    have h1 := primitive_root_specialization R.c₂ R.W hW
    rw [e] at h1
    have h2 := lmul (R.not_countable_image_ball : 𝓞 F) R.c
    rw [lint] at h2
    have h3 := mul_le_mul_of_nonneg_left has_lift exists_normalized_moment_derivative
    linarith
  have exists_residue_relation_for_swap_matrix : lie_hom_of_commutator R.a₁ ≤ (finrank ℚ F : ℝ) * H + 11 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.a₁ = ((R.exists_subst_hom_preserving_constant ^ r * R.nb * R.not_countable_image_ball : ℤ) : 𝓞 F) * (R.ζ ^ r * R.a₂) := by
      unfold ShiftedPolynomialRelations.a₁; push_cast; ring
    rw [e]
    have h1 := lmul ((R.exists_subst_hom_preserving_constant ^ r * R.nb * R.not_countable_image_ball : ℤ) : 𝓞 F) (R.ζ ^ r * R.a₂)
    rw [lint] at h1
    have := pm (R.exists_subst_hom_preserving_constant ^ r * R.nb) R.not_countable_image_ball
    have := pm (R.exists_subst_hom_preserving_constant ^ r) R.nb
    linarith
  have lb1 : lie_hom_of_commutator R.b₁ ≤ (finrank ℚ F : ℝ) * H + 11 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.b₁ = ((R.uniform_bound_self_adjoint_integral_matrix ^ r * R.nonarchimedean_sum_le_one_mul * R.not_countable_image_ball : ℤ) : 𝓞 F) * (R.ξ ^ r * R.b₂) := by
      unfold ShiftedPolynomialRelations.b₁; push_cast; ring
    rw [e]
    have h1 := lmul ((R.uniform_bound_self_adjoint_integral_matrix ^ r * R.nonarchimedean_sum_le_one_mul * R.not_countable_image_ball : ℤ) : 𝓞 F) (R.ξ ^ r * R.b₂)
    rw [lint] at h1
    have := pm (R.uniform_bound_self_adjoint_integral_matrix ^ r * R.nonarchimedean_sum_le_one_mul) R.not_countable_image_ball
    have := pm (R.uniform_bound_self_adjoint_integral_matrix ^ r) R.nonarchimedean_sum_le_one_mul
    linarith
  have residue_sum_smul_1 : lie_hom_of_commutator R.c₁ ≤ (finrank ℚ F : ℝ) * H + 12 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.c₁ = ((R.uniform_bound_self_adjoint_integral_matrix ^ r * R.exists_subst_hom_preserving_constant ^ r * R.nonarchimedean_sum_le_one_mul * R.nb : ℤ) : 𝓞 F) * R.c₂ := by
      unfold ShiftedPolynomialRelations.c₁; push_cast; ring
    rw [e]
    have h1 := lmul ((R.uniform_bound_self_adjoint_integral_matrix ^ r * R.exists_subst_hom_preserving_constant ^ r * R.nonarchimedean_sum_le_one_mul * R.nb : ℤ) : 𝓞 F) R.c₂
    rw [lint] at h1
    have := pm (R.uniform_bound_self_adjoint_integral_matrix ^ r * R.exists_subst_hom_preserving_constant ^ r * R.nonarchimedean_sum_le_one_mul) R.nb
    have := pm (R.uniform_bound_self_adjoint_integral_matrix ^ r * R.exists_subst_hom_preserving_constant ^ r) R.nonarchimedean_sum_le_one_mul
    have := pm (R.uniform_bound_self_adjoint_integral_matrix ^ r) (R.exists_subst_hom_preserving_constant ^ r)
    linarith
  have h_le_3614 : lie_hom_of_commutator R.s₀ ≤ (finrank ℚ F : ℝ) * H + 7 * ((finrank ℚ F : ℝ) * T) := by
    have h1 := mul_le_mul_of_nonneg_left hlc has_matrix_derivative_at_ratio
    linarith only [field_equality, h1, h_loc_22193, h_le_2681]
  have weight_lt_of_forall_direction_lt : lie_hom_of_commutator R.t₀ ≤ 2 * ((finrank ℚ F : ℝ) * H) + 16 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.t₀ * R.c = (R.M₀ : 𝓞 F) + -(R.s₀ * R.a) := by linear_combination leibniz_defect_le_1
    have h1 := primitive_root_specialization R.t₀ R.c hc0
    rw [e] at h1
    have h2 := residue_basis_lifts_add_1 (R.M₀ : 𝓞 F) (-(R.s₀ * R.a))
    rw [lint, polynomial_subspace_neg_top] at h2
    have h3 := lmul R.s₀ R.a
    have h4 : max (derivation_finset_prod R.M₀) (lie_hom_of_commutator (R.s₀ * R.a)) ≤ derivation_finset_prod R.M₀ + lie_hom_of_commutator (R.s₀ * R.a) :=
      max_le (by linarith [h_loc_12883 (R.s₀ * R.a)]) (by linarith [arithmetic_product_nonneg R.M₀])
    have h5 := mul_le_mul_of_nonneg_left hlc exists_normalized_moment_derivative
    linarith
  have smooth_exterior_expression : lie_hom_of_commutator (R.s₀ + R.t₀) ≤ 2 * ((finrank ℚ F : ℝ) * H) + 17 * ((finrank ℚ F : ℝ) * T) := by
    have h1 := residue_basis_lifts_add_1 R.s₀ R.t₀
    have h2 : max (lie_hom_of_commutator R.s₀) (lie_hom_of_commutator R.t₀) ≤ 2 * ((finrank ℚ F : ℝ) * H) + 16 * ((finrank ℚ F : ℝ) * T) := max_le (by linarith) weight_lt_of_forall_direction_lt
    linarith
  have h_le_5103 : lie_hom_of_commutator (integral_presentation_values R IntegralLieBracketBasis.exists_bounded_degree_map) ≤ 3 * H + 21 * T := by
    show lie_hom_of_commutator R.φ ≤ _
    unfold ShiftedPolynomialRelations.φ
    have h1 := h_loc_8797 R.transform_germ_index R.a h_arg_9234 hla
    have h2 := h_loc_8797 R.ub (R.c - R.a) h_loc_10522 hlb
    have h3 := h_loc_8797 R.unit_of_sub_mem_nonunits R.c polynomial_bound_property hlc
    have := lmul ((∏ j, R.transform_germ_index j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1))) (∏ j, R.unit_of_sub_mem_nonunits j ^ (ex r j - 1))
    have := lmul (∏ j, R.transform_germ_index j ^ (ex r j - 1)) (∏ j, R.ub j ^ (ex r j - 1))
    linarith
  have h_le_1555 : lie_hom_of_commutator (integral_presentation_values R (IntegralLieBracketBasis.q 0)) ≤ 4 * ((finrank ℚ F : ℝ) * H) + 39 * ((finrank ℚ F : ℝ) * T) := by
    show lie_hom_of_commutator (R.t₀ * R.b₁ * R.c₁) ≤ _
    have := lmul (R.t₀ * R.b₁) R.c₁
    have := lmul R.t₀ R.b₁
    linarith
  have h_le_8838 : lie_hom_of_commutator (integral_presentation_values R (IntegralLieBracketBasis.q 1)) ≤ 4 * ((finrank ℚ F : ℝ) * H) + 40 * ((finrank ℚ F : ℝ) * T) := by
    show lie_hom_of_commutator ((R.s₀ + R.t₀) * R.a₁ * R.c₁) ≤ _
    have := lmul ((R.s₀ + R.t₀) * R.a₁) R.c₁
    have := lmul (R.s₀ + R.t₀) R.a₁
    linarith
  have h_le_8705 : lie_hom_of_commutator (integral_presentation_values R (IntegralLieBracketBasis.q 2)) ≤ 4 * ((finrank ℚ F : ℝ) * H) + 40 * ((finrank ℚ F : ℝ) * T) := by
    show lie_hom_of_commutator (R.t₀ * R.b₁ * R.a₁ - (R.s₀ + R.t₀) * R.a₁ * R.b₁) ≤ _
    have h1 := lsub (R.t₀ * R.b₁ * R.a₁) ((R.s₀ + R.t₀) * R.a₁ * R.b₁)
    have := lmul (R.t₀ * R.b₁) R.a₁
    have := lmul R.t₀ R.b₁
    have := lmul ((R.s₀ + R.t₀) * R.a₁) R.b₁
    have := lmul (R.s₀ + R.t₀) R.a₁
    have h2 : max (lie_hom_of_commutator (R.t₀ * R.b₁ * R.a₁)) (lie_hom_of_commutator ((R.s₀ + R.t₀) * R.a₁ * R.b₁)) ≤
        4 * ((finrank ℚ F : ℝ) * H) + 39 * ((finrank ℚ F : ℝ) * T) := max_le (by linarith) (by linarith)
    linarith
  have h_loc_13172 := root_system_element R.transform_germ_index R.a h_arg_9234 hla
  have lub := root_system_element R.ub (R.c - R.a) h_loc_10522 hlb
  have h_loc_15961 := root_system_element R.unit_of_sub_mem_nonunits R.c polynomial_bound_property hlc
  have h_loc_2273 : H / r ≤ H := div_le_self H0 (by linarith)
  have h_loc_5153 : ((ideal_complexity_bound (finrank ℚ F) r : ℕ) : ℝ) * L = 100 * T := by rw [hcF, hT]; ring
  refine ⟨fun x => ?_, fun x hx => ?_, ⟨?_, ?_⟩, ?_⟩
  · rcases x with i | i | ⟨v, j⟩
    · fin_cases i
      · exact le_trans h_le_5857 (by linarith)
      · exact le_trans h_le_4335 (by linarith)
      · exact le_trans exists_residue_relation (by linarith)
      · exact le_trans intertwining_of_separated_weights (by linarith)
      · exact le_trans legendre_parameter (by linarith)
      · exact le_trans h_le_5680 (by linarith)
      · exact le_trans h_le_120 (by linarith)
      · exact le_trans lm (by linarith)
      · exact le_trans (weight_lt_of_forall_direction_lt : lie_hom_of_commutator (integral_presentation_values R IntegralLieBracketBasis.s) ≤ _) (by linarith)
      · exact le_trans (smooth_exterior_expression : lie_hom_of_commutator (integral_presentation_values R IntegralLieBracketBasis.t) ≤ _) (by linarith)
      · exact le_trans h_le_5103 (by linarith)
    · fin_cases i
      · exact le_trans h_le_1555 (by linarith)
      · exact le_trans h_le_8838 (by linarith)
      · exact le_trans h_le_8705 (by linarith)
    · fin_cases v
      · exact le_trans (h_loc_13172 j : lie_hom_of_commutator (integral_presentation_values R (IntegralLieBracketBasis.u 0 j)) ≤ _) (by linarith)
      · exact le_trans (lub j : lie_hom_of_commutator (integral_presentation_values R (IntegralLieBracketBasis.u 1 j)) ≤ _) (by linarith)
      · exact le_trans (h_loc_15961 j : lie_hom_of_commutator (integral_presentation_values R (IntegralLieBracketBasis.u 2 j)) ≤ _) (by linarith)
  · rw [h_loc_5153]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
  · rw [h_loc_5153]; linarith
  · rw [h_loc_5153]; linarith
  · rw [h_loc_5153]; linarith

end w_arith.F

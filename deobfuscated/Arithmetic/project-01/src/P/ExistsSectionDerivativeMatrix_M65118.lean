import P.BlockDiagonalAdjoint_M55655
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition.G
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem linear_map_mem_of_real_span {𝔩 : Lie g} (f : upper_half_plane_relation g ℝ →ₗ[ℝ] upper_half_plane_relation g ℝ) (U : Submodule ℝ (upper_half_plane_relation g ℝ)) (h : ∀ A ∈ 𝔩, f (toR A) ∈ U) :
    ∀ Y ∈ derivation_residue_set 𝔩, f Y ∈ U := fun _ hy =>
  (Submodule.span_le (p := U.comap f)).2 (by rintro _ ⟨z, hz, rfl⟩; exact h z hz) hy
theorem bracket_span_le {𝔩 : Lie g} {x : upper_half_plane_relation g ℝ} {U : Submodule ℝ (upper_half_plane_relation g ℝ)} (h : ∀ A ∈ 𝔩, x * toR A - toR A * x ∈ U) :
    ∀ Y ∈ derivation_residue_set 𝔩, x * Y - Y * x ∈ U := linear_map_mem_of_real_span (LinearMap.mulLeft ℝ x - LinearMap.mulRight ℝ x) U h
theorem conjugate_mem_residue_set {α : GermExpressionBound g} {𝔩 h_arg_6425 : Lie g} (h : ∀ A ∈ 𝔩, period_relation_action ℚ α A ∈ h_arg_6425) : ∀ Y ∈ derivation_residue_set 𝔩, period_relation_action ℝ α Y ∈ derivation_residue_set h_arg_6425 :=
  linear_map_mem_of_real_span (LinearMap.mulRight ℝ (integral_matrix_over_ring ℝ α⁻¹) ∘ₗ LinearMap.mulLeft ℝ (integral_matrix_over_ring ℝ α)) _ fun A hA => by
    have := to_real_mem_lie (h A hA)
    have e : ∀ β : GermExpressionBound g, toR (integral_matrix_over_ring ℚ β) = integral_matrix_over_ring ℝ β := fun β => to_real_of_int β.1
    rwa [period_relation_action, to_real_mul, to_real_mul, e, e] at this
theorem commutator_mem_chart {R : Type} [CommRing R] {x y : upper_half_plane_relation g R} (h : PlaceSpecialization x) (k : PlaceSpecialization y) : PlaceSpecialization (x * y - y * x) := by
  simp only [PlaceSpecialization, transpose_sub, transpose_mul] at h k ⊢
  linear_combination (norm := noncomm_ring) yᵀ * h - k * x - xᵀ * k + h * y
theorem exists_section_derivative_matrix {𝔫 K : Lie g} {x : upper_half_plane_relation g ℚ}
    (pf : ∀ A ∈ 𝔫, A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔫, ∃ B ∈ 𝔫, C = A * B - B * A})
    (h : ∀ a ∈ 𝔫, x * a - a * x ∈ K.normalizer) (le : 𝔫 ≤ K) : ∀ y ∈ 𝔫, x * y - y * x ∈ K := fun y hy =>
  (Submodule.span_le (p := K.toSubmodule.comap (LinearMap.mulLeft ℚ x - LinearMap.mulRight ℚ x))).2 (by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have := sub_mem ((LieSubalgebra.mem_normalizer_iff _ _).1 (h a ha) b (le hb))
      ((LieSubalgebra.mem_normalizer_iff _ _).1 (h b hb) a (le ha))
    change x * _ - _ * x ∈ K
    convert this using 1
    simp only [Ring.lie_def]; noncomm_ring) (pf y hy)

theorem exists_quartic_duplication_matrix (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (exi_119 : period_coordinate_list) (exists_affine_fourth_power_repr : exponential_coordinate_list) (lie_compatible_arithmetic_action : continuous_polynomial_condition_36) {G : Type} [Group G] {ρ : Bool → G →* GermExpressionBound g} {𝒯}
    (F : Inv_100 ρ 𝒯) (𝔪 : Lie g) {s} (hs : s ∈ 𝒯) (hm : complex_of_rooted_direction_system (s false) ∈ derivation_residue_set 𝔪) : ∃ 𝔫 : Lie g,
    (∀ Y, Y ∈ derivation_residue_set 𝔫 ↔ PlaceSpecialization Y ∧ ∀ γ, period_relation_action ℝ (ρ false γ) Y ∈ derivation_residue_set 𝔪) ∧ ∀ t ∈ 𝒯, lie_subspace_compatible 𝔫 (t false) := by
  have ex : ∀ γ, ∃ 𝔩 : Lie g, ∀ Y, Y ∈ derivation_residue_set 𝔩 ↔ period_relation_action ℝ (ρ false γ) Y ∈ derivation_residue_set 𝔪 := fun γ => by
    obtain ⟨𝔩, h⟩ := (lie_compatible_arithmetic_action g _ ((exists_square_decomposition_of_quartic g).2.1 (ρ false γ)⁻¹).1).1 𝔪
    refine ⟨𝔩, fun Y => ⟨conjugate_mem_residue_set (fun A hA => (intertwine_conj_iff h _).2 (by rwa [period_action_inv])) Y, fun hY => ?_⟩⟩
    have := conjugate_mem_residue_set (fun A hA => (intertwine_conj_iff h A).1 hA) _ hY
    rwa [period_action_inv] at this
  choose f hf using ex
  obtain ⟨𝔰, s1, s2⟩ := (exists_affine_fourth_power_repr g).2.1
  have mem : ∀ Y, Y ∈ derivation_residue_set (sInf (insert 𝔰 (Set.range f))) ↔ PlaceSpecialization Y ∧ ∀ γ, period_relation_action ℝ (ρ false γ) Y ∈ derivation_residue_set 𝔪 := fun Y => by
    rw [(exists_affine_fourth_power_repr g).1]
    simp only [Submodule.mem_iInf, Set.forall_mem_insert, Set.forall_mem_range, s2, hf]
  refine ⟨_, mem, fun t ht => ⟨F.mem t ht _, fun A hA => (s1 A).1 ((SetLike.le_def.1 (sInf_le (Set.mem_insert _ _))) hA), fun A hA => ?_⟩⟩
  generalize sInf (insert 𝔰 (Set.range f)) = 𝔫 at *
  obtain ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := F.split false
  have st : ∀ γ, ∀ x ∈ derivation_residue_set 𝔫, period_relation_action ℝ (ρ false γ) x ∈ derivation_residue_set 𝔫 := fun γ x hx =>
    (mem _).2 ⟨place_specialization_action _ _ ((mem x).1 hx).1, fun δ => by rw [← period_action_map_mul, ← map_mul]; exact ((mem x).1 hx).2 _⟩
  have le : ∀ x ∈ derivation_residue_set 𝔫, x ∈ derivation_residue_set 𝔪 := fun x hx => by
    have := ((mem x).1 hx).2 1
    rwa [map_one, one_action_apply_2] at this
  have e : ∀ x, Z * x - x * Z = (complex_of_rooted_direction_system (s false) * x - x * complex_of_rooted_direction_system (s false)) -
      ((complex_of_rooted_direction_system (s false) - Z) * x - x * (complex_of_rooted_direction_system (s false) - Z)) := fun x => by noncomm_ring
  have hx := to_real_mem_lie hA
  have int_109 : Z * toR A - toR A * Z ∈ derivation_residue_set 𝔫 := (mem _).2 ⟨by
    rw [e]
    exact place_specialization_sub (commutator_mem_chart ((l1 g).1 _ (F.mem s hs _)).2.1 ((mem _).1 hx).1) ((mem _).1 (determinant_product_equations_of_fintype _ st s hs _ hx)).1,
    fun γ => by
    rw [period_action_sub, period_relation_action_mul_1, period_relation_action_mul_1, map_zeta_ratio_inv_action, e]
    exact sub_mem (((exi_119 g).2.2 𝔪).2.2.1 _ hm _ (le _ (st γ _ hx))) (le _ (determinant_product_equations_of_fintype _ st s hs _ (st γ _ hx)))⟩
  convert add_mem int_109 (determinant_product_equations_of_fintype _ st t ht _ hx) using 1
  noncomm_ring

theorem polynomial_height_of_valuation_conditions (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (exi_119 : period_coordinate_list) (exists_affine_fourth_power_repr : exponential_coordinate_list) (polynomial_continuity_2 : polynomial_continuity_condition_17) (lie_normalizer_reduction_1 : lie_normalizer_reduction_2) (polynomial_matrix_data_5 : small_range_lie_subspace_laws) (lie_compatible_arithmetic_action : continuous_polynomial_condition_36) (eval_eq_zero_of_mapped_theta_vanishing : minimal_prime_count_and_generator_bounds) :
    number_field_polynomial_height_condition_6 := fun g => by
  obtain ⟨c, eval_eq_zero_of_mapped_theta_vanishing⟩ := eval_eq_zero_of_mapped_theta_vanishing g
  refine ⟨c, fun G _ ρ 𝒯 𝔥 h_arg_9587 N F s hs τ hτ ha ⟨x, x1, deformed_anticommutator, cubic_parameter_bound⟩ ha' hd hn => ?_⟩
  obtain ⟨𝔫, mem, exists_spanning_field_generators⟩ := exists_quartic_duplication_matrix l1 exists_square_decomposition_of_quartic exi_119 exists_affine_fourth_power_repr lie_compatible_arithmetic_action F 𝔥.normalizer hs (derivation_residue_set_mono_1 𝔥.le_normalizer ha.1.2.2)
  obtain ⟨𝔨, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := (lie_normalizer_reduction_1 g 𝔫 _).1 (exists_spanning_field_generators s hs)
  have pf := ((lie_normalizer_reduction_1 g 𝔨 _).2 mul_106).2.1
  have blo_104 := ((l1 g).1 _ hn.1).1
  have ana_103 : ∀ Y, Y ∈ dist_le_of_approximates_linear (s false) ↔ complex_of_rooted_direction_system (s false) * Y + Y * complex_of_rooted_direction_system (s false) = 0 := fun Y => Iff.rfl
  have m1 : 𝔨 ≤ subobject_of_weighted_submodule (s false) := mul_106.2 _ fun Y ⟨mixed_anticommutator_eq_scaled_delta, y2⟩ => by
    have h_le_4472 := ((mem Y).1 (derivation_residue_set_mono_1 shifted_commutator_sandwich_eq_zero mixed_anticommutator_eq_scaled_delta)).2 1
    rw [map_one, one_action_apply_2] at h_le_4472
    have distinguished_value_2 := bracket_span_le (((exists_affine_fourth_power_repr g).2.2.1 𝔥 Y).1 h_le_4472) _ ha.1.2.2
    have h_loc_9460 := bracket_span_le (x := complex_of_rooted_direction_system (s false)) (U := derivation_residue_set (subobject_of_weighted_submodule (s false))) (fun A hA => by
      have := bracket_span_le (x := toR A) (U := derivation_residue_set (subobject_of_weighted_submodule (s false))) (fun B hB => by
        have := to_real_mem_lie (ha.2 A hA B hB)
        rwa [to_real_sub, to_real_mul, to_real_mul] at this) _ ha.1.2.2
      simpa only [neg_sub] using neg_mem this) _ distinguished_value_2
    have h_loc_14151 := (ana_103 Y).1 y2
    refine ((derivation_residue_set (subobject_of_weighted_submodule (s false))).smul_mem_iff (show ((4 : ℕ) : ℝ) ≠ 0 by norm_num)).1 ?_
    rw [Nat.cast_smul_eq_nsmul]
    convert h_loc_9460 using 1
    linear_combination (norm := noncomm_ring) blo_104 * Y + 3 * Y * blo_104 - 2 * h_loc_14151 * complex_of_rooted_direction_system (s false)
  obtain ⟨-, -, d1, d2, -⟩ := (polynomial_matrix_data_5 g _).2.1 h_arg_9587 ha'.1
  have dot_product_singleton_words : 𝔨 ≤ h_arg_9587 := m1.trans (((exists_affine_fourth_power_repr g).2.2.2.2 _ hn.1).2 _ ((d2 _).1 ((d1 _).2 hn)).2.2)
  have ad_cube_apply_eq_ad_apply : subobject_of_weighted_submodule (τ false) ≤ 𝔫.normalizer :=
    ((exists_affine_fourth_power_repr g).2.2.2.2 _ ha'.1.1).2 _ (((exists_affine_fourth_power_repr g).2.2.1 𝔫 _).2 (exists_spanning_field_generators τ hτ).2.2)
  obtain ⟨N', n1, power_growth_estimate_of_le_pow⟩ := eval_eq_zero_of_mapped_theta_vanishing h_arg_9587 𝔨 _ N hn mul_106.1 dot_product_singleton_words (fun y hy => (LieSubalgebra.mem_normalizer_iff _ _).2
    (exists_section_derivative_matrix pf (fun a h => scaled_product_le_scaled_sq (exists_section_derivative_matrix pf (fun a h => ad_cube_apply_eq_ad_apply (ha'.2 y hy a (dot_product_singleton_words h))) shifted_commutator_sandwich_eq_zero a h)) le_rfl)) pf hd
  refine ⟨𝔨, N', fun h0 => cubic_parameter_bound ?_, mul_106, m1, power_growth_estimate_of_le_pow, by exact_mod_cast n1⟩
  have := (((polynomial_continuity_2 g 𝔫 _ (exists_spanning_field_generators s hs)).2.2.2.1 𝔨 mul_106.1).1.1 ad_mul_vec_eq_inclusion_mul_ad_mul_projection.symm.subset)
    ⟨bracket_span_le (exists_spanning_field_generators s hs).2.2 x ((mem x).2 ⟨x1, deformed_anticommutator⟩), (ana_103 _).2 (by linear_combination (norm := noncomm_ring) blo_104 * x - x * blo_104)⟩
  have z := linear_map_mem_of_real_span (𝔩 := 𝔨) LinearMap.id ⊥ (fun A hA => by
    rw [h0, LieSubalgebra.mem_bot] at hA
    rw [hA, Submodule.mem_bot]; ext; simp [toR]) _ this
  exact (sub_eq_zero.1 z).symm

theorem local_valuation_transfer_of_bounds : polynomial_height_from_coefficient_norm := fun l1 exists_square_decomposition_of_quartic exi_119 exists_affine_fourth_power_repr _ polynomial_continuity_2 lie_normalizer_reduction_1 polynomial_matrix_data_5 lie_compatible_arithmetic_action eval_eq_zero_of_mapped_theta_vanishing => polynomial_height_of_valuation_conditions l1 exists_square_decomposition_of_quartic exi_119 exists_affine_fourth_power_repr polynomial_continuity_2 lie_normalizer_reduction_1 polynomial_matrix_data_5 lie_compatible_arithmetic_action eval_eq_zero_of_mapped_theta_vanishing

end SiegelGeometry.weighted_degree_sequence_condition.G

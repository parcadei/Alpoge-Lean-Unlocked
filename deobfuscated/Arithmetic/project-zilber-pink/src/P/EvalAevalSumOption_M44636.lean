import P.ExistsCommonValuationDenominator_M37873
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms.intermediate_field_property_2
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem exists_common_denominator_expression (m1 : block_coordinate_linearity_and_recovery) {𝔫 : Lie g} {B : Submodule ℚ (is_projective_tensor_power g r ℚ)} {L : Sub r} (h : IndicatorDecomposition 𝔫 B L) (A : upper_half_plane_relation (g + r) ℚ) :
    A ∈ mk false 𝔫 B L ↔ ∃ a ∈ 𝔫, ∃ v ∈ B, ∃ S ∈ L, A = bounded_aeval_of_common_denominator 0 a v S := by
  rw [((m1 g r).2.2.2 false 𝔫 B L h).1]
  exact ⟨fun ⟨c, hc, h⟩ => hc rfl ▸ h, fun h => ⟨0, fun _ => rfl, h⟩⟩
theorem rational_matrix_evaluation_bound (a : upper_half_plane_relation g ℚ) (v : is_projective_tensor_power g r ℚ) (S : IteratedIdealBounds r ℚ) :
    is_admissible_matrix.toC (bounded_aeval_of_common_denominator 0 a v S) = bounded_aeval_of_common_denominator 0 (is_admissible_matrix.toC a) (v.map Rat.cast) (S.map Rat.cast) := by rw [complexify_block_matrix_2, Rat.cast_zero]
theorem map_rat_cast_zero {m n : Type} : (0 : Matrix m n ℚ).map (Rat.cast : ℚ → ℂ) = 0 := Matrix.map_zero _ Rat.cast_zero
theorem complexify_zero : is_admissible_matrix.toC (0 : upper_half_plane_relation g ℚ) = 0 := map_rat_cast_zero
theorem eval_aeval_sum_option {G : ℕ} (T : WittCoordinateLift G) (x y : upper_half_plane_relation G ℂ) : ev T (x - y) = ev T x - ev T y := by
  simp only [ev, Matrix.mul_sub, Matrix.sub_mul]

theorem eval_block_matrix (m1 : block_coordinate_linearity_and_recovery) (number_field_polynomial_data_2 : upper_half_plane_action_laws) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) {ζ : upper_half_plane_relation g ℂ} (h1 : PlaceSpecialization ζ)
    (h2 : ζ * exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T)) = exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T)) * ζ) :
    ev T (bounded_aeval_of_common_denominator 0 ζ (-(ζ * exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T))) (-((2 : ℂ)⁻¹ • bilinear_operation_bound (exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T)) (ζ * exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T))))) = 0 := by
  obtain ⟨shifted_commutator_sandwich_eq_zero, -, mul_106, -⟩ := number_field_polynomial_data_2 g r T hT
  have blo_104 : PlaceSpecialization (exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T))) := place_specialization_of_symmetric_matrix hT.2.1
  rw [real_matrix_map_mul] at mul_106
  generalize exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T) = u at *
  generalize exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T)) = j at *
  have h3 : bilinear_operation_bound (ζ * u) (j * u) = 0 := by
    have h4 : bilinear_operation_bound (ζ * u) (j * u) = -bilinear_operation_bound (ζ * u) (j * u) := by
      conv_lhs => rw [pairing_mul_skew h1, ← Matrix.mul_assoc, h2, Matrix.mul_assoc, ← pairing_mul_skew blo_104, bilinear_operation_skew]
    exact (smul_eq_zero.1 ((two_smul ℂ _).trans (add_eq_zero_iff_eq_neg.2 h4))).resolve_left two_ne_zero
  have h4 : bounded_aeval_of_common_denominator 0 ζ (-(ζ * u)) (-((2 : ℂ)⁻¹ • bilinear_operation_bound u (ζ * u))) * transfer_invariant_valuation_predicate T =
      transfer_invariant_valuation_predicate T * bounded_aeval_of_common_denominator 0 ζ (-(ζ * u)) (-((2 : ℂ)⁻¹ • bilinear_operation_bound u (ζ * u))) := by
    rw [← sub_eq_zero, mul_106, block_matrix_commutator m1 h1 blo_104, ← denominator_at_zero]
    congr 1
    · rw [h2, sub_self]
    · rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2]
      module
    · rw [bilinear_operation_skew u, ← tensor_power_pairing_eq (-(ζ * u)), map_sub, map_smul, map_neg, LinearMap.neg_apply, LinearMap.neg_apply,
        tensor_power_pairing_eq, tensor_power_pairing_eq, h3]
      module
  rw [mem_eval_image_iff shifted_commutator_sandwich_eq_zero, Matrix.sub_mul, ← h4, Matrix.smul_mul, Matrix.one_mul, ← Matrix.mul_one (I • _), Matrix.smul_mul,
    ← Matrix.mul_smul, ← Matrix.mul_sub, Matrix.mul_assoc, complex_structure_sq_eq_neg_one shifted_commutator_sandwich_eq_zero, Matrix.mul_zero]

theorem submodule_analytic_continuity : upper_half_plane_lift_condition := by
  intro m1 number_field_polynomial_data_2 analytic_compatibility weighted_monomial_mem exists_polynomial_of_zero_free_homogeneous g r 𝔫 B L T H exi_200 hN eq_zero_of_orthogonal_brackets hH hUp hM
  have hT : T ∈ theta_coordinate_value_pow_four_transform g r := hN.1
  obtain ⟨n0, -, power_growth_estimate_of_le_pow⟩ := ((analytic_compatibility g r T hT).2.1 𝔫 B L exi_200).2.1 hN
  have z0 : PlaceSpecialization (0 : upper_half_plane_relation g ℂ) := zero_family_of_tendsto_at_top
  have h_mem_1812 : ∀ a ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫, PlaceSpecialization a := fun a ha => place_specialization_of_lie_mem exi_200.1 ha
  have hA1 : ∀ A ∈ mk false 𝔫 B L, ∀ x ∈ H, is_admissible_matrix.toC A * x - x * is_admissible_matrix.toC A ∈ H := fun A hA x hx => by
    obtain ⟨a, v, S, h1, h2, rfl, -⟩ := hUp x hx
    exact hM A hA H 0 a v S h1 h2 hH fun y hy => hH y hy _ hx
  have hA2 : ∀ a ∈ 𝔫, ∀ a' ∈ 𝔫, ∀ v ∈ B, bounded_aeval_of_common_denominator 0 (is_admissible_matrix.toC a * is_admissible_matrix.toC a' - is_admissible_matrix.toC a' * is_admissible_matrix.toC a)
      (is_admissible_matrix.toC a * v.map (Rat.cast : ℚ → ℂ)) 0 ∈ H := fun a ha a' ha' v wed_100 => by
    have h1 := hM _ ((exists_common_denominator_expression m1 exi_200 _).2 ⟨a, ha, 0, B.zero_mem, 0, L.zero_mem, rfl⟩) H 0 (is_admissible_matrix.toC a')
      (v.map Rat.cast) 0 (place_specialization_complexification (exi_200.1 a' ha')) isSymm_zero hH fun x hx => by
        have h2 := H.neg_mem (hA1 _ ((exists_common_denominator_expression m1 exi_200 _).2 ⟨a', ha', v, wed_100, 0, L.zero_mem, rfl⟩) x hx)
        rwa [neg_sub, rational_matrix_evaluation_bound, map_rat_cast_zero] at h2
    rwa [rational_matrix_evaluation_bound, specialization_bracket m1 (place_specialization_complexification (exi_200.1 a ha)) (place_specialization_complexification (exi_200.1 a' ha')), map_rat_cast_zero, Matrix.mul_zero, sub_zero,
      tensor_pairing_zero_left] at h1
  obtain ⟨H0, h_ne_zero_173⟩ : ∃ H0 : Submodule ℂ (upper_half_plane_relation g ℂ), ∀ a, a ∈ H0 ↔ bounded_aeval_of_common_denominator 0 a (0 : is_projective_tensor_power g r ℂ) 0 ∈ H :=
    ⟨H.comap (assemble_block_linear_map m1 ℂ ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ LinearMap.inl ℂ _ _), fun _ => Iff.rfl⟩
  obtain ⟨N, h_loc_4948⟩ : ∃ N : Submodule ℂ (is_projective_tensor_power g r ℂ), ∀ x, x ∈ N ↔ bounded_aeval_of_common_denominator 0 0 x 0 ∈ H ∧
      ∀ y : is_projective_tensor_power g r ℂ, (∀ a ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫, a * y = 0) → bilinear_operation_bound x y = 0 :=
    ⟨H.comap (assemble_block_linear_map m1 ℂ ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ LinearMap.inl ℂ _ _) ⊓
      ⨅ (y : is_projective_tensor_power g r ℂ) (_ : ∀ a ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫, a * y = 0), LinearMap.ker ((tensor_power_pairing ℂ).flip y), fun x => by
        simp only [Submodule.mem_inf, Submodule.mem_iInf]; rfl⟩
  have hn : ∀ a ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫, bounded_aeval_of_common_denominator 0 a (0 : is_projective_tensor_power g r ℂ) 0 ∈ H := fun a ha =>
    (h_ne_zero_173 a).1 (linear_map_mem_of_span H0 (fun A hA => rat_cast_matrix_mem_of_mem_span H0 (by
      rintro _ ⟨a, ha, a', ha', rfl⟩
      have h1 := hA2 a ha a' ha' 0 B.zero_mem
      rw [map_rat_cast_zero, Matrix.mul_zero, ← to_complex_mul, ← to_complex_mul, ← complexify_sub] at h1
      exact (h_ne_zero_173 _).2 h1) (eq_zero_of_orthogonal_brackets A hA)) ha)
  have hact : ∀ (ζ : upper_half_plane_relation g ℂ) (v : is_projective_tensor_power g r ℂ) (S : IteratedIdealBounds r ℂ), PlaceSpecialization ζ →
      (∀ b ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫, ζ * b = b * ζ) → bounded_aeval_of_common_denominator 0 ζ v S ∈ H → ∀ a ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫, a * v ∈ N := by
    intro ζ v S h1 h2 h3 a ha
    have h4 := hH _ (hn a ha) _ h3
    rw [specialization_bracket m1 (h_mem_1812 a ha) h1, h2 a ha, sub_self, Matrix.mul_zero, sub_zero, tensor_pairing_zero_left] at h4
    exact (h_loc_4948 _).2 ⟨h4, fun y hy => by rw [pairing_mul_skew (h_mem_1812 a ha), hy a ha, pairing_eq_zero_of_orthogonal, neg_zero]⟩
  have hst : ∀ a ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫, ∀ x ∈ N, a * x ∈ N := fun a ha x hx =>
    hact 0 x 0 z0 (fun _ _ => by rw [Matrix.zero_mul, Matrix.mul_zero]) ((h_loc_4948 x).1 hx).1 a ha
  have h_loc_1268 : ∀ x ∈ N, ∀ x' ∈ N, bounded_aeval_of_common_denominator 0 0 (0 : is_projective_tensor_power g r ℂ) (bilinear_operation_bound x x') ∈ H := fun x hx x' hx' => by
    have h1 := hH _ ((h_loc_4948 x).1 hx).1 _ ((h_loc_4948 x').1 hx').1
    rwa [specialization_bracket m1 z0 z0, sub_self, Matrix.zero_mul, Matrix.zero_mul, sub_self] at h1
  have exists_extension_matrix_data : ∀ h ∈ H, ∃ (n ζ : upper_half_plane_relation g ℂ) (x y : is_projective_tensor_power g r ℂ) (S : IteratedIdealBounds r ℂ),
      h = bounded_aeval_of_common_denominator 0 (n + ζ) (x + y) S ∧ n ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫 ∧ PlaceSpecialization ζ ∧
      ζ * exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T)) = exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T)) * ζ ∧ (∀ b ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫, ζ * b = b * ζ) ∧
      (∀ z : upper_half_plane_relation g ℂ, (∀ b ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫, z * b = b * z) → ζ * z = z * ζ) ∧
      (∀ y : is_projective_tensor_power g r ℂ, (∀ a ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫, a * y = 0) → ζ * y = 0) ∧ x ∈ N ∧ (∀ a ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫, a * y = 0) ∧
      bounded_aeval_of_common_denominator 0 ζ y S ∈ H ∧ ∀ x ∈ N, ζ * x ∈ N := by
    intro h hh
    obtain ⟨a, v, S, h1, -, rfl, h2, h3⟩ := hUp h hh
    obtain ⟨ζ, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison, card_orthogonal_set_le⟩ := exists_polynomial_of_zero_free_homogeneous g 𝔫 _ a n0 h1 h2 h3
    have differential_generating_system_seven : ∀ y : is_projective_tensor_power g r ℂ, (∀ a ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫, a * y = 0) → ζ * y = 0 := fun y hy => by
      ext i j
      exact congrFun (card_orthogonal_set_le (fun k => y k j) fun b hb => funext fun i => congrFun (congrFun (hy b hb) i) j) i
    have h4 := H.sub_mem hh (hn _ shifted_commutator_sandwich_eq_zero)
    rw [has_complexity_bound_subring m1, sub_self, sub_sub_cancel, sub_zero, sub_zero] at h4
    obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := weighted_monomial_mem g r 𝔫 _ N v n0 fun b hb => ⟨hact ζ v S mul_106 scaled_product_le_scaled_sq h4 b hb, hst b hb⟩
    have h5 := H.sub_mem h4 ((h_loc_4948 _).1 mixed_anticommutator_eq_scaled_delta).1
    rw [has_complexity_bound_subring m1, sub_self, sub_sub_cancel, sub_zero, sub_zero] at h5
    refine ⟨a - ζ, ζ, v - y, y, S, by rw [sub_add_cancel, sub_add_cancel], shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison, differential_generating_system_seven, mixed_anticommutator_eq_scaled_delta, y2, h5,
      fun x hx => ?_⟩
    have abv_100 := hH _ h5 _ ((h_loc_4948 x).1 hx).1
    rw [specialization_bracket m1 mul_106 z0, Matrix.mul_zero, Matrix.zero_mul, sub_self, Matrix.zero_mul, sub_zero, bilinear_operation_skew,
      ((h_loc_4948 x).1 hx).2 y y2, neg_zero] at abv_100
    exact (h_loc_4948 _).2 ⟨abv_100, fun y hy => by rw [pairing_mul_skew mul_106, differential_generating_system_seven y hy, pairing_eq_zero_of_orthogonal, neg_zero]⟩
  have hw : ∀ (a : upper_half_plane_relation g ℂ) (v : is_projective_tensor_power g r ℂ) S, PlaceSpecialization a →
      bounded_aeval_of_common_denominator 0 a v S * bounded_aeval_of_common_denominator 1 0 0 0 - bounded_aeval_of_common_denominator 1 0 0 0 * bounded_aeval_of_common_denominator 0 a v S = bounded_aeval_of_common_denominator 0 0 v ((2 : ℂ) • S) := fun a v S ha => by
    rw [block_matrix_commutator m1 ha z0]; simp [pairing_eq_zero_of_orthogonal]
  obtain ⟨U, hU⟩ : ∃ U : Submodule ℂ (upper_half_plane_relation (g + r) ℂ), ∀ z, z ∈ U ↔
      ∃ h ∈ H, h * bounded_aeval_of_common_denominator 1 0 (0 : is_projective_tensor_power g r ℂ) 0 - bounded_aeval_of_common_denominator 1 0 0 0 * h = z :=
    ⟨H.map (LinearMap.mulRight ℂ (bounded_aeval_of_common_denominator 1 0 0 0) - LinearMap.mulLeft ℂ (bounded_aeval_of_common_denominator 1 0 0 0)), fun _ => Iff.rfl⟩
  intro A hA
  obtain ⟨h, hh, e⟩ := (hU _).1 (hM A hA U 1 0 0 0 z0 isSymm_zero (fun k hk z hz => by
    obtain ⟨h, hh, rfl⟩ := (hU z).1 hz
    obtain ⟨n, ζ, x, y, S, rfl, a1, a2, -, le_one_sub_inv_mul, -, iterate_ack_le_higher_ack, a7, iterate_ack_six_le_ack_eight, hierarchy_le_of_domain_vector, -⟩ := exists_extension_matrix_data h hh
    obtain ⟨n', ζ', x', y', S', rfl, evr_100, blm_100, -, -, auxiliary_height_bound, polynomial_matrix_data_1, ideal_polynomial_data, hlo_149, assemble_block_matrix, h_loc_24637⟩ := exists_extension_matrix_data k hk
    have s1 : PlaceSpecialization (n' + ζ') := (matrix_subspace_2 g ℂ).add_mem (h_mem_1812 _ evr_100) blm_100
    rw [hw _ _ _ ((matrix_subspace_2 g ℂ).add_mem (h_mem_1812 _ a1) a2), specialization_bracket m1 s1 z0]
    have h1 := hH _ assemble_block_matrix _ hierarchy_le_of_domain_vector
    rw [specialization_bracket m1 blm_100 a2, auxiliary_height_bound ζ le_one_sub_inv_mul, sub_self, polynomial_matrix_data_1 y iterate_ack_six_le_ack_eight, iterate_ack_le_higher_ack y' hlo_149, sub_self] at h1
    refine (hU _).2 ⟨_, H.add_mem ((h_loc_4948 _).1 (N.add_mem (hst _ evr_100 x a7) (h_loc_24637 x a7))).1
      (H.smul_mem (2 : ℂ)⁻¹ (H.add_mem (h_loc_1268 x' ideal_polynomial_data x a7) h1)), ?_⟩
    rw [block_matrix_add m1, smul_bounded_aeval m1, block_matrix_add m1]
    simp only [add_zero, mul_zero, smul_zero, zero_add]
    rw [hw _ _ _ z0, smul_inv_smul₀ two_ne_zero]
    congr 1
    · simp
    · simp [Matrix.mul_add, Matrix.add_mul, polynomial_matrix_data_1 y iterate_ack_six_le_ack_eight, iterate_ack_six_le_ack_eight n' evr_100]
    · rw [← tensor_power_pairing_eq (x' + y'), map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, tensor_power_pairing_eq, tensor_power_pairing_eq,
        tensor_power_pairing_eq, tensor_power_pairing_eq, bilinear_operation_skew y' x, ((h_loc_4948 x).1 a7).2 y' hlo_149, ((h_loc_4948 x').1 ideal_polynomial_data).2 y iterate_ack_six_le_ack_eight, neg_zero, add_zero,
        zero_add]) fun x hx => (hU _).2 ⟨x, hx, rfl⟩)
  obtain ⟨a, ha, v, wed_100, S, hS, rfl⟩ := (exists_common_denominator_expression m1 exi_200 A).1 hA
  obtain ⟨n, ζ, x, y, S', rfl, a1, a2, a3, -, -, iterate_ack_le_higher_ack, a7, -, hierarchy_le_of_domain_vector, h_le_4510⟩ := exists_extension_matrix_data h hh
  rw [rational_matrix_evaluation_bound, hw _ _ _ (place_specialization_complexification (exi_200.1 a ha)), hw _ _ _ ((matrix_subspace_2 g ℂ).add_mem (h_mem_1812 _ a1) a2)] at e
  obtain ⟨-, e1, e2⟩ := parameters_eq_of_evaluation_eq m1 e
  have spe_100 := smul_right_injective _ (two_ne_zero (α := ℂ)) e2
  have hB : ∀ a ∈ 𝔫, ∀ a' ∈ 𝔫, is_admissible_matrix.toC a * (is_admissible_matrix.toC a' * exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T)) ∈ N := fun a ha a' ha' => by
    have h1 := mem_extended_matrix_subspace (power_growth_estimate_of_le_pow a' ha')
    rw [real_matrix_map_mul, toR, rational_matrix_fixed] at h1
    refine extended_matrix_subspace_le (N.comap (mulLeftLinearMap (Fin r) ℂ (is_admissible_matrix.toC a))) (fun w hw => (h_loc_4948 _).2 ⟨?_, fun y hy => ?_⟩) h1
    · have h2 := hA2 a ha 0 𝔫.zero_mem w hw
      rwa [complexify_zero, Matrix.mul_zero, Matrix.zero_mul, sub_self] at h2
    · rw [mulLeftLinearMap_apply, pairing_mul_skew (place_specialization_complexification (exi_200.1 a ha)), hy _ (complexification_mem_span ha), pairing_eq_zero_of_orthogonal, neg_zero]
  obtain ⟨y₀, mixed_anticommutator_eq_scaled_delta, y2⟩ := weighted_monomial_mem g r 𝔫 _ N (exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T)) n0 fun b hb => ⟨linear_map_mem_of_span
    (N.comap (mulRightLinearMap (power_series_order_ideal g) ℂ (exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T)))) (fun A hA => rat_cast_matrix_mem_of_mem_span _ (by
      rintro _ ⟨a, ha, a', ha', rfl⟩
      change is_admissible_matrix.toC (a * a' - a' * a) * exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T) ∈ N
      rw [complexify_sub, to_complex_mul, to_complex_mul, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      exact N.sub_mem (hB a ha a' ha') (hB a' ha' a ha)) (eq_zero_of_orthogonal_brackets A hA)) hb, hst b hb⟩
  have h1 := h_le_4510 _ mixed_anticommutator_eq_scaled_delta
  rw [Matrix.mul_sub, iterate_ack_le_higher_ack y₀ y2, sub_zero] at h1
  have h2 := h_loc_1268 _ mixed_anticommutator_eq_scaled_delta _ h1
  rw [← tensor_power_pairing_eq, map_sub, LinearMap.sub_apply, tensor_power_pairing_eq, tensor_power_pairing_eq, bilinear_operation_skew y₀, ((h_loc_4948 _).1 h1).2 y₀ y2, neg_zero,
    sub_zero] at h2
  refine ⟨_, H.sub_mem (H.add_mem (H.add_mem (hn _ (complexification_mem_span ha)) ((h_loc_4948 x).1 a7).1) hierarchy_le_of_domain_vector)
    (H.add_mem ((h_loc_4948 _).1 h1).1 (H.smul_mem (2 : ℂ)⁻¹ h2)), ?_⟩
  rw [eq_comm, ← sub_eq_zero, ← eval_aeval_sum_option, ← eval_block_matrix m1 number_field_polynomial_data_2 hT a2 a3, rational_matrix_evaluation_bound, smul_bounded_aeval m1, block_matrix_add m1, block_matrix_add m1, block_matrix_add m1,
    has_complexity_bound_subring m1, has_complexity_bound_subring m1, ← e1, ← spe_100]
  congr 2 <;> simp

end is_admissible_matrix.holds_for_admissible_forms.intermediate_field_property_2

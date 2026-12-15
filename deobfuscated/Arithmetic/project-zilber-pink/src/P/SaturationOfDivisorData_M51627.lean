import P.EvalEqZeroOfAevalEqZeroOfIndep_M19359
import P.PrimeDegreeBoundsMapCastIntMatrix_M98250
import P.Matrix_Complex_M91603

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.subfield_descent
open SiegelGeometry Matrix Complex MvPolynomial Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n M : ℕ}

theorem fourier_coefficient_derivative_formula (l : ComplexMatrixIdentities) (evr_100 : vector_submodule_of_matrix) {T : WittCoordinateLift (g + (n + 1))} (hT : T ∈ theta_coordinate_value_pow_four_transform g (n + 1)) (t : ℂ) (k : is_admissible_complex_matrix g (n + 1) M) :
    co M (T + conjugate_commutation_criterion g n t) k = ex ((exi_110 k.1 0 : ℂ) * (t * exi_110 k.1 0) / 2) * co M T k := by
  obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := elliptic_parameter_and_semisimple l hT (is_symm_smul_single_zero (n := n) t)
  rw [conjugate_commutation_criterion, (((evr_100 g _).1 _ c1).2.2.2 M k).1, (((evr_100 g _).1 _ hT).2.2.2 M k).1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, add_mulVec, dotProduct_add,
    add_div, ex_add_2, ← mul_assoc, mul_comm]
  congr 3
  simp [smul_mulVec, single_mulVec, dotProduct, Function.update_apply]
theorem fiber_eq_iff_exists_translation (l : ComplexMatrixIdentities) {T T' : WittCoordinateLift (g + (n + 1))} (hT : T ∈ theta_coordinate_value_pow_four_transform g (n + 1)) :
    T' ∈ analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g (successor_subspace n)) T ↔ ∃ t, T' = T + conjugate_commutation_criterion g n t := by
  rw [(((l.module_condition_1 g _).2.2 T hT).2.2.2.2.2 _ is_symm_of_mem_successor).2.2.2]
  exact ⟨fun ⟨S, a, b⟩ => let ⟨t, e⟩ := mem_extended_subspace_iff_scalar_single.1 a; ⟨t, by rw [b, conjugate_commutation_criterion, e]⟩, fun ⟨t, e⟩ => ⟨_, mem_extended_subspace_iff_scalar_single.2 ⟨t, rfl⟩, e⟩⟩
theorem analytic_along_translation (l : ComplexMatrixIdentities) (evr_100 : vector_submodule_of_matrix) {T : WittCoordinateLift (g + (n + 1))} (hT : T ∈ theta_coordinate_value_pow_four_transform g (n + 1)) {f : WittCoordinateLift (g + (n + 1)) → ℂ}
    (hf : f ∈ F.exists_valuation_comparison_family (co M)) : AnalyticOnNhd ℂ (fun t => f (T + conjugate_commutation_criterion g n t)) Set.univ := by
  obtain ⟨k, P, -, -, rfl⟩ := hf
  refine fun t _ => analytic_at_mv_polynomial_eval_of_coords (fun i => ?_) P
  simp only [fourier_coefficient_derivative_formula l evr_100 hT, ex]
  fun_prop
theorem finrank_successor_subspace : Module.finrank ℚ (successor_subspace n) = 1 := finrank_span_singleton fun e => by simpa using congrFun (congrFun e 0) 0

variable (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (k : AdmissibleMatrixHypotheses) (b : ComplexMatrixHypotheses) {c : ℝ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} (hg : Num_100 g M c 𝒯)
  {D : dist_le_of_observable_family_close g (n + 1) M (successor_subspace n)} {D₀ : dist_le_of_observable_family_close g (n + 1) M ⊥}
include b hg in
theorem saturation_of_divisor_data {W : Set (WittCoordinateLift (g + (n + 1)))} : F.Closed_1 (theta_coordinate_value_pow_four_transform g (n + 1)) D.exists_valuation_comparison_family W ↔
    F.Closed_1 (theta_coordinate_value_pow_four_transform g (n + 1)) (F.exists_valuation_comparison_family (co M)) W ∧ ∀ T ∈ W, analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g (successor_subspace n)) T ⊆ W := by
  have := ((b.group_admissibility g _ M c 𝒯 hg _ D).2.1 ⊤).2.1 W
  rwa [Subfield.coe_top] at this
include G l k b hg in
theorem dimension_eq_of_matrix_domain {W : Set (WittCoordinateLift (g + (n + 1)))} (h : F.matrix_domain_condition (theta_coordinate_value_pow_four_transform g (n + 1)) D.exists_valuation_comparison_family W) :
    F.matrix_domain_condition (theta_coordinate_value_pow_four_transform g (n + 1)) (F.exists_valuation_comparison_family (co M)) W ∧
      F.dim (theta_coordinate_value_pow_four_transform g (n + 1)) (F.exists_valuation_comparison_family (co M)) W = F.dim (theta_coordinate_value_pow_four_transform g (n + 1)) D.exists_valuation_comparison_family W + 1 := by
  have H : WeightedAutomorphyFactor := ⟨G.f.matrix_nondegenerate, G.f.binary_map_property_1, l.scalar_field_condition, l.group_field_condition, l.continuous_group_condition, l.analytic_matrix_condition_20⟩
  obtain ⟨c1, c2⟩ := (saturation_of_divisor_data b hg).1 h.1
  have core : ∀ Y, F.Closed_1 (theta_coordinate_value_pow_four_transform g (n + 1)) (F.exists_valuation_comparison_family (co M)) Y →
      F.Closed_1 (theta_coordinate_value_pow_four_transform g (n + 1)) D.exists_valuation_comparison_family {T ∈ theta_coordinate_value_pow_four_transform g (n + 1) | ∀ t, T + conjugate_commutation_criterion g n t ∈ Y} := fun Y weierstrass_coordinate_data =>
    (saturation_of_divisor_data b hg).2 ⟨closed_of_separating_functions (fun _ h => h.1) fun T hT coordinate_not_mem => by
      obtain ⟨t, ht⟩ := not_forall.1 fun h => coordinate_not_mem ⟨hT, h⟩
      obtain ⟨f, x, y, z⟩ := exists_vanishing_ne_zero (closed_preimage_of_valuation_comparison (a := fun T => T + conjugate_commutation_criterion g n t) (fun T h => mem_transform_add_conjugate H h t) _ id
        (fun T h => ⟨1, one_ne_zero, by rw [one_smul]; exact funext (fourier_coefficient_derivative_formula l b.hB1 h t)⟩) weierstrass_coordinate_data) hT fun h => ht h.2
      exact ⟨f, x, fun q hq => y q ⟨hq.1, hq.2 t⟩, z⟩, fun T hT T' h' => by
      obtain ⟨t, rfl⟩ := (fiber_eq_iff_exists_translation l hT.1).1 h'
      exact ⟨h'.1, fun u => by rw [translation_add H hT.1]; exact hT.2 _⟩⟩
  have z0 : ∀ T : WittCoordinateLift (g + (n + 1)), T + conjugate_commutation_criterion g n 0 = T := fun T => by
    rw [conjugate_commutation_criterion, zero_smul, show idempotent_glue_mul g (0 : WittCoordinateLift (n + 1)) = 0 from (witt_coordinate_inclusion g _).map_zero, add_zero]
  have sum_mul_map_sub_sum : F.matrix_domain_condition (theta_coordinate_value_pow_four_transform g (n + 1)) (F.exists_valuation_comparison_family (co M)) W := ⟨c1, h.2.1, fun Y Z weierstrass_coordinate_data nat_matrix_cast s => by
    refine (h.2.2 _ _ (core Y weierstrass_coordinate_data) (core Z nat_matrix_cast) fun T hT => ?_).imp (fun x T hT => z0 T ▸ (x hT).2 0)
      fun x T hT => z0 T ▸ (x hT).2 0
    have m := combine_coordinate_families c1 hT
    by_contra hn
    obtain ⟨t, ht⟩ := not_forall.1 fun h => hn (Or.inl ⟨m, h⟩)
    obtain ⟨u, hu⟩ := not_forall.1 fun h => hn (Or.inr ⟨m, h⟩)
    obtain ⟨f, x1, deformed_anticommutator, cubic_parameter_bound⟩ := exists_vanishing_ne_zero weierstrass_coordinate_data (mem_transform_add_conjugate H m t) ht
    obtain ⟨f', mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := exists_vanishing_ne_zero nat_matrix_cast (mem_transform_add_conjugate H m u) hu
    exact ((analytic_along_translation l b.hB1 m x1).eq_zero_or_eq_zero_of_mul_eq_zero (analytic_along_translation l b.hB1 m mixed_anticommutator_eq_scaled_delta) (fun w _ =>
      mul_eq_zero.2 ((s (c2 T hT ((fiber_eq_iff_exists_translation l m).2 ⟨w, rfl⟩))).imp (deformed_anticommutator _) (y2 _))) isPreconnected_univ).elim
      (fun e => cubic_parameter_bound (e t trivial)) fun e => h_le_4472 (e u trivial)⟩
  refine ⟨sum_mul_map_sub_sum, ?_⟩
  obtain ⟨⟨h_arg_14064, dyadic_quadratic_valuation_bound⟩, transfer_definable_iff_from_distinguished_model⟩ := b.finite_index_condition_24 g (n + 1) M c 𝒯 hg
  obtain ⟨s, hs⟩ := ((G.f.level_subgroup_1 _ _ _ D.θ).1 W h.1).1
  obtain ⟨_, _, K, -, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, -, -, card_orthogonal_set_le⟩ := exists_countable_alg_closed_superset_finite_basis s
  have submodule_size_bound : F.Closed_1 (theta_coordinate_value_pow_four_transform g (n + 1)) (F.complex_point_set D.θ K) W := closed_mono_coefficients (Subfield.closure_le.2 card_orthogonal_set_le) hs
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := (b.group_admissibility g _ M c 𝒯 hg _ D).2.1 K
  obtain ⟨p, p1, p2⟩ := (G.f.binary_polynomial_1 _ _ _ _ _ dyadic_quadratic_valuation_bound).1 W K sum_mul_map_sub_sum (Set.countable_coe_iff.1 ad_mul_vec_eq_inclusion_mul_ad_mul_projection)
  have m := combine_coordinate_families c1 p1
  have e1 : F.exists_column_choice_for_det_product (theta_coordinate_value_pow_four_transform g (n + 1)) (co M) K p = W := (point_closure_subset_closed ((definable_formula_exists_arrays W).1 submodule_size_bound).1 p1).antisymm p2
  have e2 : D.exists_column_choice_for_det_product K p = W := (point_closure_subset_closed submodule_size_bound p1).antisymm fun T t => ⟨(p2 t).1, fun f hf => (p2 t).2 f (bracket_quadratic_form_le hf)⟩
  obtain ⟨c₀, h₀⟩ := Function.ne_iff.1 (dyadic_quadratic_valuation_bound.ne p m)
  have spe_100 := (((G.f.binary_polynomial_1 _ _ _ _ _ dyadic_quadratic_valuation_bound).2 transfer_definable_iff_from_distinguished_model K mul_106 p m).2 c₀ h₀).2
  have finite_prime_condition_of_max_valuation_diff := (eva_104 p m).2.2.1 mul_106
  have integral_polynomial_hypothesis_of_aux_conditions := (eva_104 p m).2.2.2 ((c2 p p1).trans p2)
  rw [e1] at spe_100
  rw [e2] at finite_prime_condition_of_max_valuation_diff
  rw [finrank_successor_subspace] at integral_polynomial_hypothesis_of_aux_conditions
  rw [finite_prime_condition_of_max_valuation_diff, ← integral_polynomial_hypothesis_of_aux_conditions]
  exact eq_of_forall_le_iff fun j => (spe_100 j).trans ((k.hRK _ _ K _ _ (dyadic_quadratic_valuation_bound.ne p m) (dyadic_quadratic_valuation_bound.ne p m)).1 c₀ h₀ j).symm
include G l in
theorem orbit_image_of_sequence_subset {S : Set (WittCoordinateLift (g + (n + 1)))} (h : D₀.is_subalgebra_orbit_image S) {x : WittCoordinateLift (g + (n + 1))} (hx : x ∈ theta_coordinate_value_pow_four_transform g (n + 1))
    (s : analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g (successor_subspace n)) x ⊆ S) : D.is_subalgebra_orbit_image S := by
  obtain ⟨𝔥, T, a, -, rfl⟩ := h
  obtain ⟨-, nu, mu, -⟩ := ((l.module_condition_1 g _).2.2 x hx).2.2.2.2.2 _ is_symm_of_mem_successor
  obtain ⟨Dc, Φ, Ξ, ch⟩ := l.admissible_continuity g _ _ x nu
  obtain ⟨def_101, ist_100, matrix_criterion_of_valuation_reduction, -, cubic_threshold_le⟩ := ch.op
  obtain ⟨_, ⟨γ, hγ, rfl⟩, y⟩ := l.finite_analytic_condition_6 g _ _ Dc Φ ((fun γ : GermExpressionBound (g + (n + 1)) => arithmeticAction_1 γ.1 '' analytic_sequence_of_auxiliary_hypotheses 𝔥 T) '' (iterated_ratio_analytic_criterion g (n + 1) M : Set _))
    def_101 (ist_100.isConnected ⟨0, matrix_criterion_of_valuation_reduction⟩) ch.ana_103 ((Set.to_countable _).image _) (by
      rintro _ ⟨γ, hγ, rfl⟩
      obtain ⟨𝔩, cl⟩ := exists_rational_local_matrix_data G γ 𝔥
      obtain ⟨map_zeta_ratio_inv_action, -, determinant_product_equations_of_fintype, -⟩ := (transfer_lie_bounds G l (germ_computable_of_mem l hγ) cl).2.2 _ a.1
      exact ⟨𝔩, _, map_zeta_ratio_inv_action (a.exists_spanning_field_generators l), determinant_product_equations_of_fintype⟩) (by rw [cubic_threshold_le]; exact fun _ h => h.1)
    ⟨0, matrix_criterion_of_valuation_reduction, Filter.mem_of_superset (def_101.mem_nhds matrix_criterion_of_valuation_reduction) fun w hw => by
      obtain ⟨γ, hγ, T', x1, deformed_anticommutator⟩ := s (cubic_threshold_le ▸ Set.mem_image_of_mem Φ hw)
      exact ⟨_, ⟨γ, hγ, rfl⟩, T', x1, deformed_anticommutator.symm⟩⟩
  obtain ⟨𝔩, cl⟩ := exists_rational_local_matrix_data G γ 𝔥
  obtain ⟨-, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, -⟩ := (transfer_lie_bounds G l (germ_computable_of_mem l hγ) cl).2.2 _ a.1
  simp only [cubic_threshold_le, determinant_product_equations_of_fintype] at y
  have affine_relation_system_and := (map_zeta_ratio_inv_action a).mem_auxiliary_sequence_of_small_range.1 (y (mem_analytic_sequence_of_transform _ hx))
  rw [← (map_zeta_ratio_inv_action a).chart_fiber_eq affine_relation_system_and] at y
  refine ⟨𝔥, T, a, (transfer_lie_bounds G l (admissible_inv l (germ_computable_of_mem l hγ)) (rational_and_local_matrix_data_symm γ cl)).2.1 _ fun A hA => ?_, rfl⟩
  obtain ⟨Y, hY, rfl⟩ := ((l.scalar_field_condition g _).2.2.1 _ A).1 hA
  have e1 := ((l.analytic_continuity_2 g _ _ x nu).2.2.2.1 𝔩 (affine_relation_system_and.exists_spanning_field_generators l)).2.2.1
  have e2 : eval_eq_sum_of_degree_cover (bounded_doubled_coordinates g (successor_subspace n) ⊓ 𝔩) x = eval_eq_sum_of_degree_cover (bounded_doubled_coordinates g (successor_subspace n)) x :=
    Submodule.eq_of_le_of_finrank_le (e1.le.trans inf_le_left) (compatible_lie_subspaces l nu (affine_relation_system_and.exists_spanning_field_generators l) y)
  exact (l.analytic_continuity_2 g _ 𝔩 x (affine_relation_system_and.exists_spanning_field_generators l)).2.2.2.2 Y ((e2.ge.trans e1.le) (scaled_coordinates_mem_degree_cover hY x)).2
include G l k b hg in
theorem valuation_family_of_transform (sp : D.Spec) (subgroup_image_eq_orbit : F.zilber_pink_height_bound_2 (theta_coordinate_value_pow_four_transform g (n + 1)) (F.exists_valuation_comparison_family (co M)) D₀.is_subalgebra_orbit_image) {V W : Set (WittCoordinateLift (g + (n + 1)))}
    (is_adic_complete_span_singleton : F.Closed_1 (theta_coordinate_value_pow_four_transform g (n + 1)) D.exists_valuation_comparison_family V) (o : F.domain_pair_condition (theta_coordinate_value_pow_four_transform g (n + 1)) D.exists_valuation_comparison_family D.is_subalgebra_orbit_image V W) :
    F.domain_pair_condition (theta_coordinate_value_pow_four_transform g (n + 1)) (F.exists_valuation_comparison_family (co M)) D₀.is_subalgebra_orbit_image V W ∧ {S | D₀.is_subalgebra_orbit_image S ∧ W ⊆ S} = {S | D.is_subalgebra_orbit_image S ∧ W ⊆ S} := by
  obtain ⟨x, hx⟩ := o.1.2.1
  have eq : ∀ W', W ⊆ W' → {S | D₀.is_subalgebra_orbit_image S ∧ W' ⊆ S} = {S | D.is_subalgebra_orbit_image S ∧ W' ⊆ S} := fun W' s => Set.ext fun S =>
    and_congr_left fun h => ⟨fun a => orbit_image_of_sequence_subset G l a (combine_coordinate_families o.1.1 hx) ((((saturation_of_divisor_data b hg).1 o.1.1).2 x hx).trans (s.trans h)),
      fun ⟨𝔥, T, a, u, e⟩ => ⟨𝔥, T, a, (first_factor_comparison bot_le).trans u, e⟩⟩
  obtain ⟨⟨h_arg_14064, dyadic_quadratic_valuation_bound⟩, transfer_definable_iff_from_distinguished_model⟩ := b.finite_index_condition_24 g (n + 1) M c 𝒯 hg
  have no := (G.f.siegel_finiteness _ _ _ _ _ dyadic_quadratic_valuation_bound).1
  obtain ⟨s1, s2⟩ := dimension_eq_of_matrix_domain G l k b hg o.1
  refine ⟨⟨s1, o.2.1, fun W' tez_100 twm_100 analytic_tensor_entry => ?_⟩, eq W subset_rfl⟩
  obtain ⟨s, hs⟩ := ((G.f.level_subgroup_1 _ _ _ D.θ).1 V is_adic_complete_span_singleton).1
  obtain ⟨_, _, K, -, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, -, -, card_orthogonal_set_le⟩ := exists_countable_alg_closed_superset_finite_basis s
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, -⟩ := (b.group_admissibility g _ M c 𝒯 hg _ D).2.1 K
  obtain ⟨p, p1, p2⟩ := (G.f.binary_polynomial_1 _ _ _ _ _ dyadic_quadratic_valuation_bound).1 W' K tez_100 (Set.countable_coe_iff.1 ad_mul_vec_eq_inclusion_mul_ad_mul_projection)
  have mixed_anticommutator_eq_scaled_delta : W' ⊆ D.exists_column_choice_for_det_product K p := fun T t => ⟨(p2 t).1, fun f hf => (p2 t).2 f (bracket_quadratic_form_le hf)⟩
  have y2 := ((G.f.binary_polynomial_1 _ _ _ D.θ D.𝒯 D.model).2 (b.group_admissibility g _ M c 𝒯 hg _ D).1 K mul_106 p (combine_coordinate_families tez_100.1 p1)).1
  have h_le_4472 := o.2.2 _ y2 (twm_100.trans_subset mixed_anticommutator_eq_scaled_delta) (point_closure_subset_closed (closed_mono_coefficients (Subfield.closure_le.2 card_orthogonal_set_le) hs) (analytic_tensor_entry p1))
  obtain ⟨S, hS⟩ := subgroup_image_eq_orbit.2 W s1
  obtain ⟨S', hS'⟩ := subgroup_image_eq_orbit.2 W' tez_100
  have a := hS
  have a' := hS'
  rw [eq W subset_rfl] at a
  rw [eq W' twm_100.subset] at a'
  have a'' : IsLeast {S | D.is_subalgebra_orbit_image S ∧ F.exists_column_choice_for_det_product (theta_coordinate_value_pow_four_transform g (n + 1)) D.θ K p ⊆ S} S' :=
    ⟨⟨a'.1.1, point_closure_subset_closed (closed_mono_coefficients (algebraic_closure_le_factor_field K) (dist_le_of_observable_family_close.orbit_image_closed G sp a'.1.1)) (a'.1.2 p1)⟩,
      fun _ h => a'.2 ⟨h.1, mixed_anticommutator_eq_scaled_delta.trans h.2⟩⟩
  have sum_mul_map_sub_sum := fun S h => (sp.sub S h).1
  have d1 := (dimension_eq_of_matrix_domain G l k b hg (sum_mul_map_sub_sum S a.1.1)).2
  have d2 := (dimension_eq_of_matrix_domain G l k b hg (sum_mul_map_sub_sum S' a'.1.1)).2
  have d3 := (dimension_eq_of_matrix_domain G l k b hg y2).2
  have analytic_complexity_bound := (G.f.symplectic_shift _ _ _ no).2.2.2.1 W' (F.exists_column_choice_for_det_product (theta_coordinate_value_pow_four_transform g (n + 1)) D.θ K p) mixed_anticommutator_eq_scaled_delta
  unfold F.local_derivation_defect at h_le_4472 ⊢
  rw [is_admissible_matrix.K.NaturalArithmetic_4.dimension_eq_infimum (D.algebra_tower_comparison G).bdd sum_mul_map_sub_sum a, is_admissible_matrix.K.NaturalArithmetic_4.dimension_eq_infimum (D.algebra_tower_comparison G).bdd sum_mul_map_sub_sum a''] at h_le_4472
  rw [is_admissible_matrix.K.NaturalArithmetic_4.dimension_eq_infimum no.bdd subgroup_image_eq_orbit.1 hS, is_admissible_matrix.K.NaturalArithmetic_4.dimension_eq_infimum no.bdd subgroup_image_eq_orbit.1 hS']
  omega
end is_admissible_matrix.subfield_descent

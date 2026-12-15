import P.ExistsUniversalSupportPolynomial_M78183
import P.PolynomialSumRangeBound_M96150
import P.AffineRelationSystem_M29571
set_option autoImplicit false
noncomputable section
namespace differentiable_function_integral_estimate.rational_matrix_bound
open Matrix Complex Filter Topology SiegelGeometry is_admissible_matrix
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym scalar_tower_polynomial_comparison)
open MvPolynomial (X aeval rename)
open PolynomialMatrix_4 (ContainsSpecialLinear_1 E)
open is_admissible_matrix.galois_equivariant_correspondence_growth (sym_apply_comm local_component_add_block add_symmetric_glue_mem)
open is_admissible_matrix.galois_equivariant_correspondence_growth.has_bounded_valuation_representation

theorem polynomial_estimate_of_ad_cube (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (deriv_eq_sub_base_value : holds_for_admissible_forms.mutual_dependence_and_separation_1) (h_le_2310 : holds_for_admissible_forms.analytic_coordinate_action_laws) (tensor_valuation_bound : holds_for_admissible_forms.continuous_derivative_bound_3) (ci : holds_for_admissible_forms.analytic_local_inverse_criterion) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (evr_100 : vector_submodule_of_matrix) (combine_algebra_blocks : admissible_weight)
    (good : square_corner_number_field_polynomial_condition) (polynomial_matrix_of_admissible : finite_polynomial_family_for_frames) : indexed_period_witness_of_nonvanishing := by
  rintro g M lv r R exists_common_period_mod_ideal T₀ hT₀ c₀ eva_108 v ⟨y, mixed_anticommutator_eq_scaled_delta, frame_residual, y2, h_le_4472⟩
  have h_loc_17560 : Ari_100 6 g M := ⟨lv.1, (Nat.factorial_dvd_factorial (PolynomialMatrix_4.exp_bound_mono (by norm_num) _)).trans lv.2⟩
  have g_of_lefschetz_and_symmetric_operators := (good g M h_loc_17560).good
  have b := combine_algebra_blocks g r M _ _ g_of_lefschetz_and_symmetric_operators
  have U := AnalyticFieldExtensions.exists_universal_support_polynomial exists_square_decomposition_of_quartic deriv_eq_sub_base_value tensor_valuation_bound dot_product_singleton_words ad_cube_apply_eq_ad_apply evr_100 b
  obtain ⟨𝓔, decode_assignment, E2⟩ := polynomial_matrix_of_admissible g M h_loc_17560 r R exists_common_period_mod_ideal (none, c₀ none)
  have one : 1 ≤ E 10 R := PolynomialMatrix_4.exists_alg_hom_of_relations 10 ((PolynomialMatrix_4.exists_alg_hom_of_relations 95 lv.1).trans exists_common_period_mod_ideal.1)
  have two : E 9 R ≤ E 10 R := PolynomialMatrix_4.exp_bound_mono (by norm_num) R
  generalize E 9 R = N' at decode_assignment two
  generalize E 10 R = N at h_le_4472 one two
  clear lv h_loc_17560 exists_common_period_mod_ideal
  obtain ⟨S, s1, s2⟩ := exists_symmetric_matrix_with_coordinates (fun o => log (is_admissible_matrix.co M T₀ (none, c₀ none) / is_admissible_matrix.co M T₀ (o, c₀ o)) / (2 * Real.pi * I))
    (by rw [div_self (eva_108 none), log_one, zero_div])
  obtain ⟨T, eT⟩ : ∃ T, T = T₀ + idempotent_glue_mul g S := ⟨_, rfl⟩
  have hT : T ∈ theta_coordinate_value_pow_four_transform g r := eT ▸ add_symmetric_glue_mem hT₀ s1
  have aeval_sum_eq_zero_iff : local_component_lifting T = local_component_lifting T₀ := eT ▸ local_component_add_block _ _
  have complex_phase_1 : ∀ o, nonpos_of_binary_coordinates T o = nonpos_of_binary_coordinates T₀ o := fun o => congrArg (· *ᵥ valuation_nat_eq_one_of_comap_eq o) (by rw [eT]; ext i j; simp [adjoint_conjugate_bracket_coordinates])
  have eq_zero_of_forall_lie_eq_zero : ∀ p : is_admissible_complex_matrix g r M, is_admissible_matrix.co M T p = y 0 p * is_admissible_matrix.co M T₀ (none, c₀ none) := fun ⟨o, c⟩ => by
    have a1 : is_admissible_matrix.co M T (o, c) = is_admissible_matrix.co M T₀ (o, c) * ex (eventually_bounded_family_relation_of_mem_adjoin S o) := by
      rw [eT, ← orbit_coordinates_zero_one, (orbit_mem_and_coordinates hT₀ isSymm_zero rfl s1 1).2, coefficient_eq_mul_exp hT₀.1, mul_assoc, ← number_field_prime_condition_16.determinant_product_equations_add]
      simp [nonpos_of_binary_coordinates, coordinate_weight_eq_one, adjoint_conjugate_bracket_coordinates, eventually_bounded_family_relation_of_mem_adjoin]
    rw [a1, s2, ex, mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log (div_ne_zero (eva_108 none) (eva_108 o)), frame_residual]
    ring
  have u0 : ∀ o, y 0 (o, c₀ o) = 1 := fun o => by rw [frame_residual]; exact div_self (eva_108 o)
  have n1 : ∀ o, is_admissible_matrix.co M T (o, c₀ o) ≠ 0 := fun o => by rw [eq_zero_of_forall_lie_eq_zero, u0, one_mul]; exact eva_108 none
  have n0 := n1 none
  have ye : ∀ k, y 0 k = is_admissible_matrix.co M T k / is_admissible_matrix.co M T (none, c₀ none) := fun k => by
    rw [eq_zero_of_forall_lie_eq_zero, eq_zero_of_forall_lie_eq_zero, u0, one_mul, mul_div_cancel_right₀ _ (eva_108 none)]
  have algebraic_relation_of_cofinite_specializations : ∀ p c, y 0 p = tangent_minor_cross_identity M (c₀ none) (local_component_lifting T₀) c → v p = 0 := fun p c e =>
    (hasDerivAt_pi.1 y2 p).unique ((hasDerivAt_const _ (tangent_minor_cross_identity M (c₀ none) (local_component_lifting T₀) c)).congr_of_eventuallyEq
      ((h_le_4472 (X (.inr p) - X (.inl (some c))) ((weighted_bounds_subst _ _).mono one) (by rw [← frame_residual]; simpa [sub_eq_zero] using e)).mono
        fun s h => by simpa [sub_eq_zero] using h))
  have cn : ∀ c, y 0 (none, c) = tangent_minor_cross_identity M (c₀ none) (local_component_lifting T₀) c := fun c => by
    rw [frame_residual, tangent_minor_cross_identity, ← coeff_none_eq_eval hT₀.1, ← coeff_none_eq_eval hT₀.1]
  rw [← frame_residual] at h_le_4472
  have h_loc_15320 : sym (scalar_tower_polynomial_comparison T) = T := CompatibleRealComplexCoordinates.sym_of_symmetric hT.1
  have v0 : scalar_tower_polynomial_comparison T ∈ {v : invariant_forms_submodule (g + r) | sym v ∈ theta_coordinate_value_pow_four_transform g r} := show sym _ ∈ theta_coordinate_value_pow_four_transform g r by rwa [h_loc_15320]
  have xa := analyticAt_pi_iff.1 mixed_anticommutator_eq_scaled_delta
  have on : AnalyticFieldExtensions.power_series_evaluation_condition {v : invariant_forms_submodule (g + r) | sym v ∈ theta_coordinate_value_pow_four_transform g r} (fun v => is_admissible_matrix.co M (sym v)) (none, c₀ none) (scalar_tower_polynomial_comparison T) (y 0) :=
    ⟨v0, by simpa only [h_loc_15320] using n0, funext fun k => by simp only [F.exists_intermediate_field_with_indep_generators, h_loc_15320, ye]⟩
  obtain ⟨ψ, psi_middle_block, psi_right_coordinate, valuation_append_apply⟩ := U.lift ci h_le_2310 on
  have psi_cast_add : ψ (y 0) = scalar_tower_polynomial_comparison T := on.2.2 ▸ psi_right_coordinate.self_of_nhds
  have ne : ∀ k, is_admissible_matrix.co M T k ≠ 0 → ∀ᶠ s in 𝓝 0, y s k ≠ 0 := fun k hk =>
    (xa _).continuousAt.eventually_ne ((ye k).trans_ne (div_ne_zero hk n0))
  have off : ∀ᶠ s in 𝓝 0, uniform_polynomial_criterion (relation_witness_subsets g M) (y s) := by
    obtain ⟨⟨V, hV, a1⟩, -⟩ := b.off _ hT
    filter_upwards [V.eventually_all.2 fun c hc => ne _ (Finset.prod_ne_zero_iff.1 a1 c hc),
      eventually_all.2 fun o => ne _ (n1 o)] with s s1 s2
    exact ⟨⟨V, hV, Finset.prod_ne_zero_iff.2 s1⟩, fun o => ⟨c₀ o, s2 o⟩⟩
  have weighted_product_pos_and_bound : ∀ (x : is_admissible_complex_matrix g r M → ℂ) (f : MvPolynomial (Option (is_admissible_complex_matrix g r M)) ℤ), aeval (Sum.elim (fun o : Option (FiniteRelationWitnesses g M) =>
      o.elim (galois_equivariant_correspondence_growth.dou_100 M) (tangent_minor_cross_identity M (c₀ none) (local_component_lifting T₀))) x) (rename (fun o => o.elim (.inl none) .inr) f) =
      aeval (fun o : Option (is_admissible_complex_matrix g r M) => o.elim (galois_equivariant_correspondence_growth.dou_100 M) x) f := fun x f => by
    rw [MvPolynomial.aeval_rename]
    congr 2
    funext o; cases o <;> rfl
  have exists_polynomial_relations_of_integral : ∀ᶠ s in 𝓝 0, ∀ f ∈ 𝓔, aeval (fun o : Option (is_admissible_complex_matrix g r M) => o.elim (galois_equivariant_correspondence_growth.dou_100 M) (y s)) f = 0 :=
    𝓔.eventually_all.2 fun f hf => (h_le_4472 _ (WeightedIrreducibilityBounds.mono (zero_free_polydisc_rename (decode_assignment f hf).1 _) two)
      (by rw [weighted_product_pos_and_bound, funext ye]; exact (decode_assignment f hf).2 T hT n0)).mono fun s h => (weighted_product_pos_and_bound _ f).symm.trans h
  have affine_lie_morphism_of_torsion_fixed : ∀ᶠ s in 𝓝 0, AnalyticFieldExtensions.power_series_evaluation_condition {v : invariant_forms_submodule (g + r) | sym v ∈ theta_coordinate_value_pow_four_transform g r} (fun v => is_admissible_matrix.co M (sym v)) (none, c₀ none)
      (ψ (y s)) (y s) := by
    filter_upwards [off, exists_polynomial_relations_of_integral, mixed_anticommutator_eq_scaled_delta.continuousAt.eventually valuation_append_apply] with s s1 s2 determinant_product_equations_of_pos
    obtain ⟨τ, t1, t2, matrix_submodule_bound_combined⟩ := E2 (y s) s2 s1
    have := CompatibleRealComplexCoordinates.sym_of_symmetric t1.1
    exact determinant_product_equations_of_pos ⟨scalar_tower_polynomial_comparison τ, show sym _ ∈ theta_coordinate_value_pow_four_transform g r by rwa [this], by simpa only [this] using t2,
      funext fun k => by simpa only [F.exists_intermediate_field_with_indep_generators, this] using congrFun matrix_submodule_bound_combined k⟩
  obtain ⟨w, hw⟩ : ∃ w, HasDerivAt (fun s => ψ (y s)) w 0 := ⟨_, (psi_middle_block.comp mixed_anticommutator_eq_scaled_delta).differentiableAt.hasDerivAt⟩
  have ln : HasDerivAt (fun s : ℂ => scalar_tower_polynomial_comparison T + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add (scalar_tower_polynomial_comparison T)
  have sl : ∀ s : ℂ, sym (scalar_tower_polynomial_comparison T + s • w) = T + s • sym w := fun s =>
    ((CompatibleRealComplexCoordinates.invariant_form_coordinates_1 _).map_add _ _).trans (congrArg₂ (· + ·) h_loc_15320 ((CompatibleRealComplexCoordinates.invariant_form_coordinates_1 _).map_smul _ _))
  have coeff_add_2 := analyticAt_pi_iff.1 (U.ana_103 _ v0)
  have main : ∀ p : is_admissible_complex_matrix g r M, HasDerivAt
      (fun s : ℂ => is_admissible_matrix.co M (T + s • sym w) p / is_admissible_matrix.co M (T + s • sym w) (none, c₀ none)) (v p) 0 := fun p => by
    have a1 := ((coeff_add_2 p).fun_div (coeff_add_2 (none, c₀ none)) (by simpa only [h_loc_15320] using n0)).differentiableAt.hasFDerivAt
    have a2 := a1.comp_hasDerivAt_of_eq 0 hw psi_cast_add.symm
    have a3 := a1.comp_hasDerivAt_of_eq 0 ln (by simp)
    rw [← (a2.congr_of_eventuallyEq (affine_lie_morphism_of_torsion_fixed.mono fun s s1 => (congrFun s1.2.2 p).symm)).unique (hasDerivAt_pi.1 y2 p)]
    simp only [Function.comp_def, sl] at a3
    exact a3
  have d0 := (coeff_add_2 (none, c₀ none)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 ln (by simp)
  simp only [Function.comp_def, sl] at d0
  generalize fderiv ℂ (fun v => is_admissible_matrix.co M (sym v) (none, c₀ none)) (scalar_tower_polynomial_comparison T) w = D at d0
  have d1 := d0.continuousAt.eventually_ne (y := 0) (by simpa using n0)
  have t0 : local_component_lifting (sym w : WittCoordinateLift (g + r)) = 0 := by
    refine g_of_lefschetz_and_symmetric_operators.base.scalar_eq_zero_of_tangent_relation (local_component_lifting T) hT.2 _ (D / is_admissible_matrix.co M T (none, c₀ none)) ((sym_apply_comm w).submatrix _) fun i => ?_
    have a1 := (main (none, i)).fun_mul d0
    rw [algebraic_relation_of_cofinite_specializations _ _ (cn i), zero_mul, zero_add, zero_smul, add_zero] at a1
    rw [← coeff_none_eq_eval hT.1, div_mul_comm]
    refine HasDerivAt.deriv (a1.congr_of_eventuallyEq ?_)
    filter_upwards [d1] with s s2
    rw [div_mul_cancel₀ _ s2, coeff_none_eq_eval (hT.1.add ((sym_apply_comm w).smul s))]
    rfl
  refine ⟨sym w, sym_apply_comm w, t0, fun ⟨o, c⟩ => ?_⟩
  have a1 := (main (o, c)).fun_div (main (o, c₀ o)) (by simpa using ⟨n1 o, n0⟩)
  rw [algebraic_relation_of_cofinite_specializations (o, c₀ o) _ ((u0 o).trans ((u0 none).symm.trans (cn _))), zero_smul, add_zero, ← ye (o, c₀ o), u0, mul_zero,
    sub_zero, mul_one, one_pow, div_one] at a1
  have a2 := has_deriv_at_theta_ratio (τ := local_component_lifting T) hT.2 (nonpos_of_binary_coordinates T o) (nonpos_of_binary_coordinates (sym w) o) (s := 0) (c₁ := c₀ o) (by
    rw [zero_smul, add_zero]; exact left_ne_zero_of_mul (coefficient_eq_mul_exp (M := M) hT.1 o _ ▸ n1 o)) c
  rw [← aeval_sum_eq_zero_iff, ← complex_phase_1]
  refine (a1.unique (a2.congr_of_eventuallyEq ?_)).trans (by rw [zero_smul, add_zero])
  filter_upwards [d1] with s s2
  rw [div_div_div_cancel_right₀ s2, ← orbit_coordinates_zero_1, orbit_coordinate_quotient hT ⟨sym_apply_comm w, t0⟩ isSymm_zero]

end differentiable_function_integral_estimate.rational_matrix_bound

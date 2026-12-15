import P.HomogeneousBoundOfUniqueness_M68664

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.PolynomialRelations_8.H
export finite_scale_index.smooth_action_condition_1 (BoundedAlgebraicInteger bounded_complex_family galois_label_integrality_condition BoundedArithmeticTheta WeightedIrreducibilityBounds siegel_family_number_field_valuation_condition polynomial_group_condition polynomial_system_condition_28 square_corner_polynomial_hypothesis analytic_polynomial_condition_4 differential_growth_estimate EmbeddingParameters GaloisRigidEquations analytic_growth_hypothesis_1 kronecker_local_valuation_condition iterate_growth_polynomial_condition galois_rigid_equations_of_embedding_parameters Inv_100 number_field_absolute_value_comparison integral_differential_condition_2 differential_integrality_condition_2 even_theta_independence)
open Matrix finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.analytic_on_complex_ball.P finite_scale_index.is_adjoint_weight_basis.Int_101 SiegelGeometry.scalar_extension_condition_1 MvPolynomial
open W (matrix_sequence_congruence bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation valuative_differential_condition bounded_presentation_embedding rational_matrix_bound_2 determinant_product_equations WronskianValuationBounds GermExpressionBound ThetaLevelHypotheses isi_100 BoundedCentralizerWitness differential_anticommutes_with_action Int compatible_level_coordinates bounded_complex_family BoundedAlgebraicInteger)
open analytic_on_complex_ball (local_parameter sum_100 smooth_continuity_condition_2)
variable {D : IsHypersurfacePresentation} {κ κ' : Type} {β β' : ℝ}
theorem bounded_complex_family_of_range_subset {x : κ → ℂ} {x' : κ' → ℂ} (h : bounded_complex_family β x) (l : β ≤ β') (n : x' ≠ 0) (e : ∀ i, ∃ j, x' i = x j) : bounded_complex_family β' x' :=
  ⟨n, h.2.imp fun _ a => ⟨a.1, fun i => (e i).elim fun j q => q ▸ smooth_action_condition_1.P.mono (a.2 j) l⟩⟩
theorem exists_bounded_int_eval_ne_zero : differential_integrality_condition_2 → number_field_absolute_value_comparison → even_theta_independence := fun valuation_bound_of_trace_nondegeneracy homogeneous_bound_of_uniqueness D₀ y₀ t₀ C n => by
  obtain ⟨c₁, ⟨w₀, η⟩, ⟨wei_121, eta_pos⟩, h1⟩ := valuation_bound_of_trace_nondegeneracy D₀ y₀ t₀ C n
  obtain ⟨_, _, _, _, _, _, C'⟩ := C
  obtain ⟨c₂, _, -, h2⟩ := homogeneous_bound_of_uniqueness η eta_pos D₀ y₀ t₀ C'.cut n
  obtain ⟨a₁, p1⟩ : Int_100 fun W => W + (W + W ^ n ^ 2) ^ c₂ := by pb
  obtain ⟨a₂, p2⟩ : Int_100 fun W => (W ^ a₁ + (W + W ^ a₁ + (W ^ a₁) ^ c₂) ^ c₁ + 2) ^ c₂ := by pb
  beta_reduce at p1 p2
  refine ⟨a₁ + a₂, w₀, wei_121, fun D ι X t s hn b E M w B m0 ad_cube_apply_eq_ad_apply ⟨k, hk⟩ => ?_⟩
  have shifted_commutator_sandwich_eq_zero : k ≤ w := hk ▸ Nat.le_mul_of_pos_left k wei_121
  have q : ∀ W, X + M + w + 2 ≤ W → W + (X + M ^ D.n ^ 2 + w + 2) ^ c₂ ≤ W ^ a₁ := fun W l => le_trans (by
    have : M ^ D.n ^ 2 ≤ W ^ n ^ 2 := by gcongr <;> omega
    exact Nat.add_le_add_left (Nat.pow_le_pow_left (by omega) _) _) (p1 W (by omega))
  obtain ⟨W, hW⟩ : ∃ W, W = X + M + w + B + 2 := ⟨_, rfl⟩
  have bracket_quadratic_form_le := q W (by omega)
  obtain ⟨F, hF⟩ := h1 D ι X t s hn b E M k (W ^ a₁) ((W ^ a₁) ^ c₂) m0 ad_cube_apply_eq_ad_apply
  obtain ⟨r, z, w', v, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, four_tuple_coordinates, h_loc_6351⟩ := h2 D ι X t s hn b E _ _ _ w _ F (field_tower_polynomial_criterion m0 ad_cube_apply_eq_ad_apply) (by omega) (by positivity) (hk ▸ hF)
  refine ⟨r, z, w', v, map_zeta_ratio_inv_action, ⟨fun i => filtered_section_one_iff.1 (determinant_product_equations_of_fintype.1 i), fun f h => determinant_product_equations_of_fintype.2 f (filtered_section_one_iff.2 h)⟩, unit_equation_ratio_height_le.trans ((Nat.le_add_left _ _).trans
    ((q _ le_rfl).trans (Nat.pow_le_pow_right (by omega) (by omega)))), four_tuple_coordinates, fun l y u e x v0 z0 =>
      bounded_complex_family_of_range_subset (h_loc_6351 l y (affine_lie_morphism_mono_1 u (by omega)) e (germ_bound_of_dvd x (by omega)) v0) ?_ z0 fun i => ⟨some i, rfl⟩⟩
  have : (W ^ a₁ + (X + M + k + W ^ a₁ + (W ^ a₁) ^ c₂ + 2) ^ c₁ + 2) ^ c₂ ≤ (X + M + w + B + 2) ^ (a₁ + a₂) :=
    hW ▸ le_trans (by gcongr (_ + ?_ ^ _ + _) ^ _; omega) ((p2 W (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  exact mod_cast this

end finite_scale_index.is_adjoint_weight_basis.PolynomialRelations_8.H

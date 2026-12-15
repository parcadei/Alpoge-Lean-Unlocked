import P.ExistsFiniteFiberOffExceptionalSet_M21702
import P.AnalyticPolynomialOfLieHeight_M85809
import P.ExistsMultipleOfEigenvalueMem_M56004

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.PolynomialSpecialization_18
open SiegelGeometry is_admissible_matrix.C Filter Topology MvPolynomial Matrix
open SiegelGeometry.F (exists_valuation_comparison_family exists_intermediate_field_with_indep_generators)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open ArithmeticMatrix.observable_filtration_of_binary_height_bound (algebraic_of_affine_coordinates filtration_polynomial_data exists_multiple_of_eigenvalue_mem local_parameter local_parameter_mem_of_elimination)
theorem polynomial_bound_of_embedding_weights (a : ArithmeticMatrix.EmbeddingWeightHypotheses) : ArithmeticMatrix.infinite_place_polynomial_bound_1 := fun g => ThresholdIndexedPath.mono (is_admissible_matrix.ThresholdIndexedPath.eve_100 (a.b.analytic_number_field_condition g) (local_orbit_comparison a.l a.b g)) fun M _ ⟨⟨c, 𝒯, hg⟩, commuting_span_involution_bound⟩ r 𝔩 T n => by
  have b := a.b.adm_100 g r M c 𝒯 hg
  obtain ⟨⟨h_arg_14064, local_congruence_of_intertwining⟩, -⟩ := a.b.finite_index_condition_24 g r M c 𝒯 hg
  obtain ⟨s, commuting_span_involution_bound⟩ := commuting_span_involution_bound r 𝔩 T n
  have hW : analytic_sequence_of_auxiliary_hypotheses 𝔩 T ⊆ theta_coordinate_value_pow_four_transform g r := fun _ h => h.1
  have : Countable (GermExpressionBound (g + r)) := have : Countable (upper_half_plane_relation (g + r) ℤ) := inferInstanceAs (Countable (_ → _ → ℤ)); Subtype.countable
  obtain ⟨K, submodule_size_bound, r1⟩ := algebraic_of_affine_coordinates a.G a.k local_congruence_of_intertwining hW (m := dyadic_quadratic_valuation_bound 𝔩 T) (fun δ : {δ : GermExpressionBound (g + r) // lie_subspace_compatible 𝔩 (arithmeticAction_1 δ.1 s) ∧ dyadic_quadratic_valuation_bound 𝔩 (arithmeticAction_1 δ.1 s) = dyadic_quadratic_valuation_bound 𝔩 T} =>
    analytic_sequence_of_auxiliary_hypotheses 𝔩 (arithmeticAction_1 δ.1.1 s)) (fun δ => let ⟨D, Φ, _, h⟩ := a.l.admissible_continuity g r 𝔩 _ δ.2.1; ⟨_, δ.2.2.le, D, Φ, h.op.2.2.2.2.ge, analytic_comp_along_curve a.b h⟩)
      fun z h => let ⟨δ, d, γ, u, e⟩ := commuting_span_involution_bound z h.1 h.2; ⟨⟨δ, d⟩, _, e, polarization_symm (((b.mem γ).1 u).2 z h.1)⟩
  obtain ⟨D, Φ, _, h⟩ := a.l.admissible_continuity g r 𝔩 T n
  obtain ⟨v, f, -⟩ := filtration_polynomial_data a.G a.k local_congruence_of_intertwining hW h.op.1 h.op.2.1 h.op.2.2.1 h.op.2.2.2.2 (analytic_comp_along_curve a.b h) (scalar_eq_zero_of_tangent_relation a.b b h) (fun x m c h0 cl => by
    obtain ⟨K, K1, K2, ev⟩ := exists_finite_valuation_cover_2 a.G a.l b n (fun s k => ArithmeticMatrix.exponential_coordinate_list.finite_translates_meeting_compact a s k n) m h0
    obtain ⟨q, hq, q0, e⟩ := exists_multiple_of_eigenvalue_mem K2 (fun x u => coeff_ne_zero_of_det_transform b (K1 u).1) (fun c => (continuous_on_coordinate_map a.b.hB1 M c).mono fun x u => (K1 u).1) ev cl
    obtain ⟨γ, u, y, hy, rfl⟩ := (K1 hq).2
    have p := ((b.mem γ).1 u).2 y hy.1
    exact ⟨y, hy, ArithmeticMatrix.observable_filtration_of_binary_height_bound.projective_ratio_map (ArithmeticMatrix.observable_filtration_of_binary_height_bound.right_coordinate_ne_zero p q0) h0 ((funext fun i => (C.homogeneous_coordinate_ratios p c i).symm).trans e)⟩) K submodule_size_bound r1
  refine (congrArg (F.Closed_1 (theta_coordinate_value_pow_four_transform g r) (exists_valuation_comparison_family (co M))) (Set.Subset.antisymm (fun x m => ?_) ?_)).mp v.1
  · obtain ⟨y, hy, p⟩ := f x m
    obtain ⟨γ, u, e⟩ := b.sep y hy.1 x m.1 p
    exact ⟨γ, u, y, hy, e⟩
  rintro _ ⟨γ, u, y, hy, rfl⟩
  exact local_parameter_mem_of_elimination ⟨hy.1, fun _ _ e => e y hy⟩ (matrix_action_mem_of_maps_le a.G a.l (germ_computable_of_mem a.l u) hy.1) (((b.mem γ).1 u).2 y hy.1)
end is_admissible_matrix.PolynomialSpecialization_18

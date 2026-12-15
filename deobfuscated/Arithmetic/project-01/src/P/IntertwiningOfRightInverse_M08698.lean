import P.IsIntegralOfPrimeLocalTests_M62199
import P.CompatibilityOfIteration_M55080
set_option autoImplicit false

noncomputable section
open Filter Topology

namespace ProjectiveVarieties_1.centralizes_rational_vector
namespace matrix_index_list_1
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {G : ExteriorOperatorData n V} {Z₀ Z : CompactChartedSpace n} {K₀ : ProjectiveImageCriterion G Z₀} {K : ProjectiveImageCriterion G Z}
  {Φ : Z₀.M ≃ₜ Z.M}

theorem intertwining_of_right_inverse (d2 : chart_representation_and_extension_laws) (d3 : continuous_derivative_condition_3) {e : K.S →L[ℂ] K₀.S} {e' : K₀.S →L[ℂ] K.S} (he : projective_pullback_compatible K₀ K Φ e) (r : ∀ u, e (e' u) = u)
    {X : K.S →L[ℂ] K.S} {X₀ : K₀.S →L[ℂ] K₀.S} {a : Z.M → V →L[ℂ] V} {a₀ : Z₀.M → V →L[ℂ] V} (hX : K.ContinuousAutomorphismLift X a) (h_le_5730 : K₀.ContinuousAutomorphismLift X₀ a₀)
    (h : ∀ x, ∃ c : AnalyticLocalSection n Z.M, is_regular_section c ∧ is_regular_section (adjoin_generator_comparison Φ c) ∧ Φ x ∈ c.source ∧ G.section_operator_1 a c (c (Φ x)) = G.section_operator_1 a₀ (adjoin_generator_comparison Φ c) (c (Φ x))) :
    compare_local_sections e e' X = X₀ := by
  have key : ∀ s, e (X s) = X₀ (e s) := fun s => K₀.inj (funext fun x => by
    obtain ⟨c, sc, exists_subst_hom_preserving_constant, m, q⟩ := h x
    have m₀ : x ∈ (adjoin_generator_comparison Φ c).source := ⟨trivial, m⟩
    have t : c (Φ x) ∈ c.target := c.map_source m
    have t₀ : c (Φ x) ∈ (adjoin_generator_comparison Φ c).target := (adjoin_generator_comparison Φ c).map_source m₀
    have e1 : G.rep (K.ι (X s)) c (c (Φ x)) = G.section_operator_1 a c (c (Φ x)) (G.rep (K.ι s) c (c (Φ x))) := by
      rw [show K.ι (X s) = fun x => a x (K.ι s x) from funext (hX s)]
      exact (((d3 n V G Z).2.1 c sc _ t).1 a).2.1 (K.ι s)
    have e2 : G.rep (K₀.ι (X₀ (e s))) (adjoin_generator_comparison Φ c) (c (Φ x)) = G.section_operator_1 a₀ (adjoin_generator_comparison Φ c) (c (Φ x)) (G.rep (K₀.ι (e s)) (adjoin_generator_comparison Φ c) (c (Φ x))) := by
      rw [show K₀.ι (X₀ (e s)) = fun x => a₀ x (K₀.ι (e s) x) from funext (h_le_5730 (e s))]
      exact (((d3 n V G Z₀).2.1 _ exists_subst_hom_preserving_constant _ t₀).1 a₀).2.1 (K₀.ι (e s))
    have spe_100 : G.rep (K₀.ι (e (X s))) (adjoin_generator_comparison Φ c) (c (Φ x)) = G.rep (K₀.ι (X₀ (e s))) (adjoin_generator_comparison Φ c) (c (Φ x)) := by
      rw [he c sc (X s) _ t, e1, e2, he c sc s _ t, q]
    have tez_100 := (((d2 n V G Z₀).1 (K₀.ι (e (X s))) x).2 _ exists_subst_hom_preserving_constant m₀).1
    have twm_100 := (((d2 n V G Z₀).1 (K₀.ι (X₀ (e s))) x).2 _ exists_subst_hom_preserving_constant m₀).1
    have analytic_tensor_entry := congrArg (G.Γ (section_linearization (adjoin_generator_comparison Φ c) (c (Φ x)))) spe_100
    exact tez_100.trans (analytic_tensor_entry.trans twm_100.symm))
  exact ContinuousLinearMap.ext fun u => (key (e' u)).trans (congrArg X₀ (r u))

end matrix_index_list_1

theorem finite_bound_of_extended_differentials : ExtendedDifferentialHypotheses → differentiability_condition_33 := by
  intro H n V _ _ _ G Z K Z₀ K₀ Φ valuation_div_two_le sc
  obtain ⟨transfer_definable_iff_from_distinguished_model, integral_of_derivation_valuation_bounds⟩ := (H.scaled_corrections_mem_valuation_subring n Z₀ Z Φ).2 valuation_div_two_le
  obtain ⟨df', -⟩ := (H.scaled_corrections_mem_valuation_subring n Z₀ Z Φ).1 transfer_definable_iff_from_distinguished_model
  obtain ⟨e, he, -⟩ := H.BinaryPolynomial_1 n V G Z K Z₀ K₀ Φ transfer_definable_iff_from_distinguished_model
  obtain ⟨e', lie_bracket_eq_zero_of_ne, -⟩ := H.BinaryPolynomial_1 n V G Z₀ K₀ Z K Φ.symm df'
  have iso := (H.finite_place_chordal_distance_properties n V G Z K Z₀ K₀ Φ transfer_definable_iff_from_distinguished_model e e' he lie_bracket_eq_zero_of_ne).1
  have number_field_evaluation_estimate := H.height_condition_finitely_generated_subfield n V G Z K Z₀ K₀ Φ transfer_definable_iff_from_distinguished_model e e' he lie_bracket_eq_zero_of_ne sc
  obtain ⟨p, b', f'⟩ := (H.finite_witnesses_for_derivation_defect_drop n V G Z).2 K
  obtain ⟨p₀, h_arg_8248, f₀'⟩ := (H.finite_witnesses_for_derivation_defect_drop n V G Z₀).2 K₀
  have cont_diff_at_smul_fderiv_apply : ∀ (Z : CompactChartedSpace n) (c : AnalyticLocalSection n Z.M), differentiable_chart_transitions c → is_regular_section c := fun Z c h => ((H.D1 n Z).1 c h).1
  have theta_conjugation_inverse_matrix : ∀ (Z : CompactChartedSpace n) (K : ProjectiveImageCriterion G Z), K.ContinuousAutomorphismLift K.P.N fun _ => G.N := fun Z K =>
    (H.ContinuousDifferentiation n V G Z K).1 (fun _ => G.N) ((H.number_field_extension_property n V G Z).2.2.2.1 (fun _ => G.N) (List.Mem.head _))
  have cN : compare_local_sections e e' K.P.N = K₀.P.N := matrix_index_list_1.intertwining_of_right_inverse H.D2 H.number_field_extension_property he iso.right (theta_conjugation_inverse_matrix Z K) (theta_conjugation_inverse_matrix Z₀ K₀) fun x => by
    obtain ⟨c, hc, m⟩ : ∃ c : AnalyticLocalSection n Z.M, differentiable_chart_transitions c ∧ Φ x ∈ c.source := ⟨_, Z.integral_of_derivation_valuation_bounds (Φ x), mem_chart_source _ _⟩
    have m₀ : x ∈ (adjoin_generator_comparison Φ c).source := ⟨trivial, m⟩
    have t₀ : c (Φ x) ∈ (adjoin_generator_comparison Φ c).target := (adjoin_generator_comparison Φ c).map_source m₀
    exact ⟨c, cont_diff_at_smul_fderiv_apply Z c hc, cont_diff_at_smul_fderiv_apply Z₀ _ (integral_of_derivation_valuation_bounds c hc), m, ((H.number_field_extension_property n V G Z).2.2.1 c hc _ (c.map_source m)).2.2.1.trans
      ((H.number_field_extension_property n V G Z₀).2.2.1 _ (integral_of_derivation_valuation_bounds c hc) _ t₀).2.2.1.symm⟩
  refine ⟨(H.analytic_slice_decomposition K.S K.P K₀.S K₀.P e e' _ _ b' h_arg_8248 p p₀ iso f' f₀').1, fun r r₀ b b₀ f f₀ μ μ₀ h => ?_⟩
  obtain ⟨-, -, inv, -⟩ := H.analytic_slice_decomposition K.S K.P K₀.S K₀.P e e' r r₀ b b₀ p p₀ iso f f₀
  obtain ⟨-, c2, -, integer_ring_criterion_of_saturation⟩ := H.analytic_section_polynomial_bound K.S K.P K₀.S K₀.P e e' r r₀ b b₀ p p₀ iso f f₀ cN
  obtain rfl : r = r₀ := (H.analytic_slice_decomposition K.S K.P K₀.S K₀.P e e' r r₀ b b₀ p p₀ iso f f₀).1
  have k : continuous_linear_family_condition_1 μ := fun z => by
    obtain ⟨c, W, a, -⟩ := h (Φ.symm z)
    rw [Φ.apply_symm_apply] at a
    exact ⟨c, W, a⟩
  have k₀ : continuous_linear_family_condition_1 μ₀ := fun x => by
    obtain ⟨c, W, -, a⟩ := h x
    exact ⟨_, W, a⟩
  obtain ⟨a1, -, a3, -⟩ := H.K1 n V G Z K μ k
  have arithmetic_analytic_parametrization_base_change : compare_local_sections e e' (K.translated_coordinate_estimate μ) = K₀.translated_coordinate_estimate μ₀ := matrix_index_list_1.intertwining_of_right_inverse H.D2 H.number_field_extension_property he iso.right a1 (H.K1 n V G Z₀ K₀ μ₀ k₀).1 fun x => by
    obtain ⟨c, W, ⟨h1, h2, h3⟩, g1, g2, lift_compatibility_of_intertwining⟩ := h x
    refine ⟨c, cont_diff_at_smul_fderiv_apply Z c h1, cont_diff_at_smul_fderiv_apply Z₀ _ g1, h2, ?_⟩
    have u0 : dist_le_of_approximates_linear (local_linear_field μ₀ (adjoin_generator_comparison Φ c) (c (Φ x))) = dist_le_of_approximates_linear (fderiv ℝ W (c (Φ x))) := lift_compatibility_of_intertwining.self_of_nhds.2
    have u := h3.self_of_nhds.2.trans u0.symm
    have t₀ : c (Φ x) ∈ (adjoin_generator_comparison Φ c).target := (adjoin_generator_comparison Φ c).map_source g2
    rw [(((H.number_field_extension_property n V G Z).2.2.1 c h1 _ (c.map_source h2)).2.2.2.2.2.2.1 μ).1, (((H.number_field_extension_property n V G Z₀).2.2.1 _ g1 _ t₀).2.2.2.2.2.2.1 μ₀).1]
    unfold ExteriorOperatorData.translated_coordinate_estimate
    rw [u]
  have curve_point_bound_of_auxiliary_bounds := c2 _ a3
  rw [integer_ring_criterion_of_saturation number_field_evaluation_estimate] at inv curve_point_bound_of_auxiliary_bounds
  have q := matrix_index_list_1.compatibility_of_iteration (completion_tuple b (K.translated_coordinate_estimate μ)) inv
  rw [curve_point_bound_of_auxiliary_bounds, arithmetic_analytic_parametrization_base_change] at q
  have v1 := ((H.M0 _).2 (completion_tuple b (K.translated_coordinate_estimate μ)) (completion_tuple b (K.translated_coordinate_estimate μ))).1
  have v2 := ((H.M0 _).2 (completion_tuple b₀ (K₀.translated_coordinate_estimate μ₀)) (completion_tuple b₀ (K₀.translated_coordinate_estimate μ₀))).1
  exact matrix_index_list_1.norm_eq_of_inner_self_eq (v1.trans (q.symm.trans v2.symm))

end ProjectiveVarieties_1.centralizes_rational_vector

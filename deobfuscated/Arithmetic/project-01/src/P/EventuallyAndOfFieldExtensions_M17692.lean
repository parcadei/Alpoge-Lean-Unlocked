import P.GeneralPosition_M55112

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def level_action_with_cyclotomic_multiplier (g M : ℕ) : Prop := ∀ (σ : ℂ ≃+* ℂ), ∀ τ ∈ exi_130 g, ∃ τ' u, GaloisLevelCompatibility σ τ τ' u ∧
  ∃ k : ℤ, u (2 * M ^ 2) = fromBlocks (k • 1) 0 0 1 ∧ σ (ex (1 / (2 * M ^ 2))) = ex (k / (2 * M ^ 2))
def lie_witness_of_nonvanishing_on_ball (g M : ℕ) : Prop := ∀ (τ : ℂ → WittCoordinateLift g) (c₀ : FiniteRelationWitnesses g M), PowerSeriesIntegralModel τ →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, number_field_evaluation_estimate M (τ t) c₀ ≠ 0) → ∃ 𝔩 : Lie g, lie_subspace_compatible 𝔩 (τ 0) ∧
    (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 (τ 0)) ∧
    ∀ a b, complex_family_growth a (exists_uniform_residue_bound τ) → complex_family_growth b (fun t => tangent_minor_cross_identity M c₀ (τ t)) → dyadic_quadratic_valuation_bound 𝔩 (τ 0) + 1 ≤ a + b
def weighted_matrix_germ_condition (g M : ℕ) (c : ℝ) : Prop := ∀ (V : Set (WittCoordinateLift g)) (ε : ℝ), Closed_1 (level_function_space M) V → 0 < ε →
  ∃ C : ℝ, ∀ (T : ℝ) (S : Finset (WittCoordinateLift g)) (v : WittCoordinateLift g → HomogeneousDerivationPolynomial g ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ Med_100 c p ∧ weighted_witt_matrix_condition ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ a b, |(v p a b : ℝ)| ≤ T) →
    C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (τ : ℂ → WittCoordinateLift g) (w : ℂ → HomogeneousDerivationPolynomial g ℂ),
      PowerSeriesIntegralModel τ ∧ DifferentiablePointGerm (exists_uniform_residue_bound w) ∧ τ 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ complex_family_growth 1 (exists_uniform_residue_bound w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ V ∧ weighted_witt_matrix_condition (w t) (τ t)
def mem_subgroup_of_congruent_to_one : Prop := ∀ g (c : ℝ), 0 < c → ThresholdIndexedPath fun M => weighted_matrix_germ_condition g M c
theorem polynomial_condition_of_presentation (h : differential_field_condition_15) : mem_subgroup_of_congruent_to_one := fun g c hc =>
  let ⟨M₀, h₀, h₁⟩ := h g
  ⟨M₀, h₀, fun M a b V ε hV hε => h₁ M a b V c ε hV hc hε⟩
def witt_lift_neighborhood (M : ℕ) (p : WittCoordinateLift g) : Set (WittCoordinateLift g) := mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (exists_uniform_specialization_bounds (subobject_of_weighted_submodule p))
def bounded_witt_lifts (M : ℕ) (S : Set (WittCoordinateLift g)) (N : ℕ) : Prop :=
  ∃ (𝔥 : Lie g) (τ : WittCoordinateLift g), SmallRangeSequence 𝔥 τ ∧ subalgebra_compatibility (𝔥 : Set (upper_half_plane_relation g ℚ)) N ∧ S = mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (exists_uniform_specialization_bounds 𝔥)
def dou_100 (M : ℕ) : ℂ := ex (1 / (2 * M ^ 2))
def exists_bounded_conjugate_cocharacter (τ : WittCoordinateLift g) : upper_half_plane_relation g ℂ := (-I) • toC (complex_of_rooted_direction_system τ)
def Over (Γ : Subgroup (GermExpressionBound g)) (M : ℕ) : Prop := ∀ γ : GermExpressionBound g, congruent_at_prime M γ.1 1 → γ ∈ Γ

def adjoint_relation_of_local_coordinates : Prop := ∀ g M, 0 < M → level_action_with_cyclotomic_multiplier g M →
  (∀ σ : ℂ ≃+* ℂ, σ (dou_100 M) = dou_100 M → ∀ p ∈ exi_130 g, ∃ p' u, GaloisLevelCompatibility σ p p' u ∧ F.FilteredMatrixExpansion (exi_130 g) (number_field_evaluation_estimate M) σ p p') ∧
  ∀ p : WittCoordinateLift g, complex_matrix_function_condition p → ∀ c₀ c, tangent_minor_cross_identity M c₀ p c ∈ F.Alg_100
def extension_polynomial_atlas_condition : Prop := ∀ g M 𝒯, Sig_100 g M 𝒯 →
  (∀ S, dyadic_derivation_condition (trace_span_of_paired_scalars g M) S ↔ ∃ (𝔥 : Lie g) (τ : WittCoordinateLift g), SmallRangeSequence 𝔥 τ ∧ S = mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (analytic_sequence_of_auxiliary_hypotheses 𝔥 τ)) ∧
  (∀ S, dyadic_derivation_condition (trace_span_of_paired_scalars g M) S → ∀ γ : GermExpressionBound g, dyadic_derivation_condition (trace_span_of_paired_scalars g M) (arithmeticAction_1 γ.1 '' S)) ∧
  ∀ p ∈ exi_130 g, IsLeast {S | dyadic_derivation_condition (trace_span_of_paired_scalars g M) S ∧ p ∈ S} (witt_lift_neighborhood M p) ∧ dim (level_function_space M) (witt_lift_neighborhood M p) = sd p ∧
    ∀ N, bounded_witt_lifts M (witt_lift_neighborhood M p) N ↔ ∃ 𝔥 : Lie g, SmallRangeSequence 𝔥 p ∧ dyadic_quadratic_valuation_bound 𝔥 p = sd p ∧ subalgebra_compatibility (𝔥 : Set (upper_half_plane_relation g ℚ)) N
def PadicIsometricAction : Prop := ∀ g M 𝒯, Sig_100 g M 𝒯 → level_action_with_cyclotomic_multiplier g M →
  F.Spec (exi_130 g) (number_field_evaluation_estimate M) (dyadic_derivation_condition (trace_span_of_paired_scalars g M)) (witt_lift_neighborhood M) (bounded_witt_lifts M) (dou_100 M)
def polynomial_boundedness : Prop := ∀ (E Ω : Type) [Field E] [Field Ω] [Algebra E Ω] [CharZero E] (n : ℕ) (s : Fin n → Ω)
  (P : Fin n → MvPolynomial (Fin n) E), (∀ i, aeval s (P i) = 0) →
    (Matrix.of fun i j => aeval s (pderiv j (P i))).det ≠ 0 → ∀ i, IsAlgebraic E (s i)
def extension_elimination_condition : Prop := ∀ (κ κ' : Type) [Fintype κ] (r : ℕ) (s : ℂ → κ → ℂ) (f : ℂ → κ' → ℂ), DifferentiablePointGerm s → DifferentiablePointGerm f → complex_family_growth r s →
  (∀ n, (κ' ≃ Fin n) → complex_family_growth (r + n) fun t => Sum.elim (s t) (f t)) ∧
  ((∀ j, ∃ P : Polynomial (MvPolynomial κ ℂ), (∃ t ∈ Metric.ball (0 : ℂ) 1, P.map (eval (s t)) ≠ 0) ∧
    ∀ t ∈ Metric.ball (0 : ℂ) 1, (P.map (eval (s t))).eval (f t j) = 0) → complex_family_growth r f)
def complex_family_growth_of_derivative_test : Prop := ∀ (κ ι : Type) [Fintype κ] (m r : ℕ) (w : ℂ → κ → ℂ) (s : ℂ → Fin m → ℂ)
  (E : ι → MvPolynomial (κ ⊕ Fin m) ℂ) (U : Submodule ℂ (Fin m → ℂ)), DifferentiablePointGerm w → DifferentiablePointGerm s → complex_family_growth r w →
  (∀ i, ∀ t ∈ Metric.ball (0 : ℂ) 1, eval (Sum.elim (w t) (s t)) (E i) = 0) →
  (∀ y, (∀ i, deriv (fun e : ℂ => eval (Sum.elim (w 0) (s 0 + e • y)) (E i)) 0 = 0) → y ∈ U) →
    complex_family_growth (r + Module.finrank ℂ U) s
def adjoint_matrix_mul_vec_1 : Prop := ∀ g, ∀ τ₀ ∈ exi_130 g, (∀ s, hermitian_pairing_eq_twice_norm_sq τ₀ s * exists_bounded_conjugate_cocharacter τ₀ = hermitian_pairing_eq_twice_norm_sq τ₀ s ∧ exists_bounded_conjugate_cocharacter τ₀ * hermitian_pairing_eq_twice_norm_sq τ₀ s = -hermitian_pairing_eq_twice_norm_sq τ₀ s) ∧
  (∀ s ∈ scaled_ball_mean_le_integral τ₀, ∀ w, weighted_witt_matrix_condition w (translate_witt_lift τ₀ s) →
    derivation_to_triples τ₀ * (1 - hermitian_pairing_eq_twice_norm_sq τ₀ s) * cont_diff_at_complex_linear_apply w (exists_bounded_conjugate_cocharacter τ₀ + (2 : ℂ) • hermitian_pairing_eq_twice_norm_sq τ₀ s) * (1 + hermitian_pairing_eq_twice_norm_sq τ₀ s) * stacked_period_matrix τ₀ = 0) ∧
  ∀ (𝔥 : Lie g) N v, SmallRangeSequence 𝔥 τ₀ → HomogeneousMetricData 𝔥 N v → cont_diff_at_complex_linear_apply (v.map (Int.cast : ℤ → ℂ)) (exists_bounded_conjugate_cocharacter τ₀) = (N : ℂ) • exists_bounded_conjugate_cocharacter τ₀ ∧
    ∀ s : WittCoordinateLift g, s.IsSymm →
      derivation_to_triples τ₀ * (cont_diff_at_complex_linear_apply (v.map (Int.cast : ℤ → ℂ)) (hermitian_pairing_eq_twice_norm_sq τ₀ s) - (N : ℂ) • hermitian_pairing_eq_twice_norm_sq τ₀ s) * stacked_period_matrix τ₀ = 0 → s ∈ slice 𝔥 τ₀
def adjoint_mem_and_neg_eigenvalue : Prop := ∀ g (𝔥 𝔩 : Lie g) N (v : HomogeneousDerivationPolynomial g ℤ) (τ : ℂ → WittCoordinateLift g) (w : ℂ → HomogeneousDerivationPolynomial g ℂ), DifferentiablePointGerm (exists_uniform_residue_bound τ) → DifferentiablePointGerm (exists_uniform_residue_bound w) →
  complex_family_growth 1 (exists_uniform_residue_bound w) → w 0 = v.map (Int.cast : ℤ → ℂ) → HomogeneousMetricData 𝔥 N v → SmallRangeSequence 𝔥 (τ 0) → lie_subspace_compatible 𝔩 (τ 0) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 (τ 0) ∧ weighted_witt_matrix_condition (w t) (τ t)) →
    complex_family_growth (1 + Module.finrank ℂ ↥(slice 𝔩 (τ 0) ⊓ slice 𝔥 (τ 0))) (exists_uniform_residue_bound τ)
def adjoint_translation_formula : Prop := ∀ g M 𝒯, Sig_100 g M 𝒯 → lie_witness_of_nonvanishing_on_ball g M → ∀ (V : Set (WittCoordinateLift g)) (𝔥 : Lie g) N (v : HomogeneousDerivationPolynomial g ℤ) (τ : ℂ → WittCoordinateLift g)
  (w : ℂ → HomogeneousDerivationPolynomial g ℂ), Closed_1 (level_function_space M) V → PowerSeriesIntegralModel τ → DifferentiablePointGerm (exists_uniform_residue_bound w) → complex_family_growth 1 (exists_uniform_residue_bound w) →
  w 0 = v.map (Int.cast : ℤ → ℂ) → HomogeneousMetricData 𝔥 N v → SmallRangeSequence 𝔥 (τ 0) → dyadic_quadratic_valuation_bound 𝔥 (τ 0) = sd (τ 0) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ V ∧ weighted_witt_matrix_condition (w t) (τ t)) → F.theta_locus_at (exi_130 g) (number_field_evaluation_estimate M) (witt_lift_neighborhood M) V (τ 0)
def AdjointGeneratingTriple : Prop := ∀ g M 𝒯, Sig_100 g M 𝒯 → ∀ (γ : GermExpressionBound g) (V : Set (WittCoordinateLift g)) p, V ⊆ exi_130 g → p ∈ exi_130 g →
  F.theta_locus_at (exi_130 g) (number_field_evaluation_estimate M) (witt_lift_neighborhood M) (arithmeticAction_1 γ.1 '' V) (arithmeticAction_1 γ.1 p) → F.theta_locus_at (exi_130 g) (number_field_evaluation_estimate M) (witt_lift_neighborhood M) V p
def multivariate_polynomial_condition_29 : Prop := ∀ g M 𝒯 (c : ℝ), Sig_100 g M 𝒯 → lie_witness_of_nonvanishing_on_ball g M → 0 < c →
  (∀ τ ∈ exi_130 g, ∃ γ : GermExpressionBound g, Med_100 c (arithmeticAction_1 γ.1 τ)) → weighted_matrix_germ_condition g M c →
  F.DistinctProjectiveOrbit (exi_130 g) (number_field_evaluation_estimate M) (witt_lift_neighborhood M) (bounded_witt_lifts M)

def extension_polynomial_relation_hypothesis : Prop := ∀ g (y : power_series_order_ideal g → ℚ) (c : ℝ), 0 < c → ∃ C : ℝ, ∀ τ ∈ exi_130 g,
  (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef → ‖exists_rational_intertwiner_of_weight_vanishing τ y‖ ≤ C
def polynomial_degree_condition_73 : Prop := ∀ g M 𝒯, Sig_100 g M 𝒯 → ∃ e : ℕ, 0 < e ∧
  (∀ (Γ : Subgroup (GermExpressionBound g)) k f, Over Γ M → IsForm_1 Γ k f → InvariantPeriodFunction M (2 * e * k) fun τ => f τ ^ e) ∧
  ∀ k (P : MvPolynomial (FiniteRelationWitnesses g M) ℂ), P.IsHomogeneous k →
    IsForm_1 (trace_span_of_paired_scalars g M) (e * k) fun τ => eval (number_field_evaluation_estimate M τ) P ^ (2 * e)
def extension_multivariate_degree_condition : Prop := ∀ g M 𝒯, Sig_100 g M 𝒯 → ∀ b (u : WittCoordinateLift g → ℂ), InvariantPeriodFunction M b u →
  Closed_1 (level_function_space M) {τ ∈ exi_130 g | u τ = 0}
def uniform_polynomial_bound_2 : Prop := ∀ g (Γ Γ' : Subgroup (GermExpressionBound g)) k h, Γ'.FiniteIndex → IsForm_1 Γ' k h →
  ∃ f ∈ filtered_piece_le_homogeneous_image Γ, ∀ τ ∈ exi_130 g, f τ = 0 ↔ ∃ γ ∈ Γ, h (arithmeticAction_1 γ.1 τ) = 0
def filtered_matrix_differential_conditions : Prop := ∀ g M 𝒯, Sig_100 g M 𝒯 → ∀ Γ : Subgroup (GermExpressionBound g), Over Γ M →
  ∀ W, Closed_1 (filtered_piece_le_homogeneous_image Γ) W ↔ Closed_1 (level_function_space M) W ∧ mem_of_iterate_smul_relation Γ W = W
def polynomial_expansion_hypothesis : Prop := ∀ g M 𝒯, Sig_100 g M 𝒯 → ∀ Γ : Subgroup (GermExpressionBound g), Over Γ M →
  F.zilber_pink_height_bound_2 (exi_130 g) (level_function_space M) (dyadic_derivation_condition (trace_span_of_paired_scalars g M)) → witt_lift_matrix_differential_condition (level_function_space M) (trace_span_of_paired_scalars g M) →
    search_procedure_spec (filtered_piece_le_homogeneous_image Γ) Γ ∧ witt_lift_matrix_differential_condition (filtered_piece_le_homogeneous_image Γ) Γ ∧ matrix_differential_condition_5 (filtered_piece_le_homogeneous_image Γ) Γ

theorem ThresholdIndexedPath.eve_100 {P Q : ℕ → Prop} (h : ThresholdIndexedPath P) (h' : ThresholdIndexedPath Q) : ThresholdIndexedPath fun M => P M ∧ Q M :=
  let ⟨a, ha, h₁⟩ := h
  let ⟨b, hb, h₂⟩ := h'
  ⟨a * b, Nat.mul_pos ha hb, fun M hM hd =>
    ⟨h₁ M hM ((Dvd.intro b rfl).trans hd), h₂ M hM ((Dvd.intro_left a rfl).trans hd)⟩⟩

theorem polynomial_reduction_of_local_bounds (hR : valuation_reduction_principle) (hL : smoothness_condition) (hG : unlikely_intersection_height_bound_2) (hA : holds_for_admissible_forms) (hC : mem_subgroup_of_congruent_to_one) (hX : theta_relations_field_condition) (mod : uniform_valuative_condition) (polynomial_atlas_of_valuation : extension_polynomial_atlas_condition)
    (residue_approximation_of_discrete_norm : PadicIsometricAction) (integral_base_of_positive_level : multivariate_polynomial_condition_29) (projection_eq_of_bracket_eq_zero : F.finite_place_chordal_distance_properties) (differential_dehomogenization : F.zilber_pink_height_condition) (h_arg_13770 : polynomial_expansion_hypothesis) : matrix_differential_hypothesis_1 := by
  intro g Γ ⟨N, hN, hΓ⟩
  obtain ⟨c, hc, h_loc_10644⟩ := hR g
  obtain ⟨M₀, h₀, h⟩ := ((((hL g).eve_100 (hG g)).eve_100 (hA g)).eve_100 (hC g c hc)).eve_100 (hX g)
  obtain ⟨⟨⟨⟨⟨𝒯, l⟩, ga⟩, as⟩, co⟩, complex_of_rooted_direction_system⟩ := h (M₀ * N) (Nat.mul_pos h₀ hN) (Dvd.intro N rfl)
  have hs := residue_approximation_of_discrete_norm g _ 𝒯 l ga
  have hm := mod g _ 𝒯 l
  refine h_arg_13770 g _ 𝒯 l Γ (fun γ hγ => hΓ γ fun i j => dvd_trans ?_ (hγ i j)) (projection_eq_of_bracket_eq_zero _ _ _ _ _ _ _ _ _ hm hs).1
    (differential_dehomogenization _ _ _ _ _ _ _ _ _ hm hs ?_ (integral_base_of_positive_level g _ 𝒯 c l as hc h_loc_10644 co))
  · exact Int.natCast_dvd_natCast.2 (Dvd.intro_left M₀ rfl)
  · obtain ⟨c', k, hk⟩ := complex_of_rooted_direction_system
    refine ⟨c', k, fun d p hp hd => ?_⟩
    obtain ⟨𝔥, n, h1, h2, h3, h4⟩ := hk d p hp hd
    exact ⟨n, h4, (((polynomial_atlas_of_valuation g _ 𝒯 l).2.2 p hp).2.2 n).2 ⟨𝔥, h1, h2, h3⟩⟩

end SiegelGeometry

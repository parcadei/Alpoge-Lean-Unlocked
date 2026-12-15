import P.ValuationNeighborhoodCondition_M17130
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition
open Matrix Complex
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ProjectiveImageCriterion FilteredValuationUnit IsSaturated_1 finite_place_sum ClosedProjectiveEmbedding)
open SiegelGeometry.finite_place_chordal_distance_properties (Equ_100 GeneratedFunctionAlgebra arithmetic_point_condition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def theta_congruence_up_to_sign : Prop := ∀ g (l : ℕ), l.Prime → Odd l → ∀ τ ∈ exi_130 g, ∀ (s κ : ℂ) (O : ValuationSubring ℂ) (a b : upper_half_plane_relation g ℤ),
  O.valuation (2 * l : ℂ) = 1 → O.valuation κ = 1 → Num_100 O.valuation l (fun x => s * theta_coefficient_1 (2 * l) τ x) →
  theta_conjugation_relation 32 a → theta_conjugation_relation 32 b → congruent_at_prime (32 * l ^ 2) (aᵀ * J (Fin g) ℤ * a) (J (Fin g) ℤ) →
  congruent_at_prime (32 * l ^ 2) (bᵀ * J (Fin g) ℤ * b) (J (Fin g) ℤ) →
  (∀ x, O.valuation (s * theta_coefficient_1 (2 * l) τ (a *ᵥ x) - κ * (s * theta_coefficient_1 (2 * l) τ (b *ᵥ x))) < 1) →
  congruent_at_prime (32 * l) a b ∨ congruent_at_prime (32 * l) a (-b)
def galois_level_intertwining_congruence : Prop := ∀ g σ (τ : WittCoordinateLift g) u (𝔥 : Lie g) N₀ v, GaloisLevelCompatibility σ τ τ u → theta_conjugation_relation 4 (u 4) → root_coordinate_condition 𝔥 τ → HomogeneousMetricData 𝔥 N₀ v →
  ∀ N : ℕ, 0 < N → ∀ A B : upper_half_plane_relation g ℤ, congruent_at_prime N (u N * A) (B * u N) → congruent_at_prime N (u N * cont_diff_at_complex_linear_apply v A) (cont_diff_at_complex_linear_apply v B * u N)
def etale_coordinate_intertwining : Prop := ∀ g M m, Ari_100 g M → ∀ (I : PairedCoordinateIndices g M m) c₀ a τ τ' (S : Fin m → ℂ) X (𝔥 : Lie g) N₀ v (l : ℕ),
  EtaleSolution I c₀ τ τ' S → Is I X S (.inl a) → (∀ i, IsAlgebraic ℚ (S i)) → root_coordinate_condition 𝔥 τ → HomogeneousMetricData 𝔥 N₀ v → l.Prime → Odd l →
  ∃ v', ∀ (O : ValuationSubring ℂ) σ, O.valuation (M * l : ℂ) = 1 → (∀ i, S i ∈ O) → preserves_tagged_data O σ →
    (∀ c, σ (S (I.u c)) = S (I.u' c)) → intertwining_condition l v v' (S I.ζ) (S I.z) (bounded_doubled_coordinates l c₀ τ) (bounded_doubled_coordinates l c₀ τ') O (.inl a : SelfAdjointLieProjection g M)
def growth_ideal_transform_congruence : Prop := ∀ g M, Ari_100 g M → ∀ (c₀ : FiniteRelationWitnesses g M) (τ : WittCoordinateLift g) (k : Equ_100) (𝔥 : Lie g) N₀ v (l a₁ : ℕ)
  (O : ValuationSubring ℂ) (z π : ℂ), GeneratedFunctionAlgebra M k τ → number_field_evaluation_estimate M τ c₀ ≠ 0 → root_coordinate_condition 𝔥 τ → HomogeneousMetricData 𝔥 N₀ v → l.Prime → M + 2 * g < l →
  O.valuation (M * l : ℂ) = 1 → π ∈ k → π ≠ 0 → O.valuation π < 1 →
  (∀ x ∈ k, O.valuation x < 1 → O.valuation x ≤ O.valuation π) → O.valuation z = O.valuation π ^ a₁ → ¬ l ∣ a₁ →
  ∃ N s, ¬ (l : ℤ) ∣ s ∧ growth_ideal l v N ∧ ∀ a η D j, EvenHeightInequalities l z (bounded_doubled_coordinates l c₀ τ) O a η D j → integral_transform_congruence l N s a D j
def valuation_comparison_of_small_coordinate : Prop := ∀ g M m n, Ari_100 g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : PairedCoordinateIndices g M m) c₀ t τ τ' S X Z (T : Fin (n + 1) → L) ξ ev N
  (l : ℕ) (G : GeneralPosition_1 g L) v v' (w : ValuationSubring ℂ) (O : ValuationSubring L), ModularDivisibilityData I c₀ t τ τ' S X Z T ξ ev N →
  l.Prime → Odd l → G.AffineRelationSystem I c₀ l ξ → G.witt_lift_compatibility_1 c₀ l (val ev) τ τ' → S I.z ≠ 0 → w.valuation (2 * N : ℂ) = 1 → (∀ i, S i ∈ w) →
  intertwining_condition l v v' (S I.ζ) (S I.z) (bounded_doubled_coordinates l c₀ τ) (bounded_doubled_coordinates l c₀ τ') w t → scalar_extension_condition_1.Over (eval_int_mv_polynomial T) (MvPolynomial.X 0) O →
  O.valuation (ξ I.z) < 1 → eval_valuation_subring_compatibility T (G.K T ξ) ev w O → (t.isLeft → uni_109 (ξ I.ζ) G.U G.U' O) →
  int_102 l v v' (ξ I.ζ) (ξ I.z) G.U G.U' O t
def tripotent_valuation_extension_condition : Prop := ∀ m n (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) X Z (T : Fin (n + 1) → L) ξ ev N (i₀ : Fin m) (Q : MvPolynomial (Fin m) ℤ)
  (E : IntermediateField (matrix_submodule T) L) [FiniteDimensional (matrix_submodule T) E] (O : ValuationSubring L) (w : ValuationSubring ℂ)
  (ψ : L) (M₀ : ℕ), ProjectiveImageCriterion S X Z T ξ ev N → T 0 = ξ i₀ * MvPolynomial.aeval ξ Q → ξ i₀ ∈ E → ψ ∈ E → ψ ∈ mem_valuation_subring_of_over T →
  scalar_extension_condition_1.Over (eval_int_mv_polynomial T) (MvPolynomial.X 0) O → w.valuation (N : ℂ) = 1 → (∀ i, S i ∈ w) →
  (∀ σ : L ≃ₐ[matrix_submodule T] L, O.valuation (σ (ξ i₀)) < 1 → eval_valuation_subring_compatibility T E ev w (exi_101 O σ) →
    O.valuation (σ ψ) ≤ O.valuation (T 0) ^ M₀) → w.valuation (val ev ψ) ≤ w.valuation (S i₀) ^ M₀
def number_field_valuation_hypothesis_10 : Prop := ∀ (k : Equ_100) [NumberField k] (κ : Type) [Fintype κ] (y : κ → k) (z : k) (x : ℂ) (D M₀ : ℕ) (B : ℝ)
  (𝒬 : Finset ℕ), x ≠ 0 → IsAlgebraic ℚ x → 1 ≤ B →
  (∀ (O : ValuationSubring ℂ) (γ : O.ValueGroup), 1 ≤ γ → (∀ i, O.valuation (y i : ℂ) ≤ γ) → O.valuation x ≤ γ ^ D) →
  (∀ (σ : ℂ ≃+* ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖σ (y i)‖ ≤ ρ) → ‖σ x‖ ≤ B * ρ ^ D) →
  (∀ p ∈ 𝒬, p.Prime ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ w.valuation z < 1 ∧
    ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → O.valuation x ≤ O.valuation (z : ℂ) ^ M₀) →
  M₀ * ∑ p ∈ 𝒬, Real.log p ≤ Module.finrank ℚ k * Real.log B + D * Height.logHeight fun o : Option κ => o.elim 1 y
def prime_field_principle : Prop := ∀ m (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) X Z (T : σ → L) ξ ev N (ψ : L) (D : ℕ) (B : ℝ),
  ProjectiveImageCriterion S X Z T ξ ev N → 1 ≤ B → finite_place_sum T ψ D B → ((∀ i, IsAlgebraic ℚ (S i)) → IsAlgebraic ℚ (val ev ψ)) ∧
  (∀ (O : ValuationSubring ℂ) (γ : O.ValueGroup), 1 ≤ γ → (∀ i, O.valuation (S i) ≤ γ) →
    O.valuation (val ev ψ) ≤ γ ^ (X * D)) ∧
  ∀ (s : ℂ ≃+* ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖s (S i)‖ ≤ ρ) → ‖s (val ev ψ)‖ ≤ B * 2 ^ (X * D) * ρ ^ (X * D)
def valuation_extension_condition_17 : Prop := ∃ c : ℕ, ∀ Y ScaleDominates : ℕ, 2 ≤ Y → 0 < ScaleDominates → ScaleDominates ≤ 2 ^ Y → ∃ l : ℕ, l.Prime ∧ Y < l ∧ l ≤ Y ^ c ∧ ¬ l ∣ ScaleDominates
def scalar_extension_hypothesis : Prop := ∃ c : ℕ, ∀ (k : Type) [Field k] [NumberField k], Real.log |(NumberField.discr k : ℝ)| ≤
  (Module.finrank ℚ k : ℝ) ^ c * ∑ p ∈ (NumberField.discr k).natAbs.primeFactors, Real.log p
def number_field_valuation_property : Prop := ∀ (k : Equ_100) [NumberField k] (p : ℕ), p.Prime → (p : ℤ) ∣ NumberField.discr k →
  ∃ O σ, O.valuation (p : ℂ) < 1 ∧ preserves_tagged_data O σ ∧ ∃ a ∈ k, σ a ≠ a
def polynomial_arithmetic_valuation_condition : Prop := ∀ (k : Equ_100) [NumberField k] (O O' : ValuationSubring ℂ) σ,
  O.comap (algebraMap k ℂ) = O'.comap (algebraMap k ℂ) → preserves_tagged_data O σ →
  ∃ σ', preserves_tagged_data O' σ' ∧ ∀ a ∈ k, σ a ∈ k → σ' a = σ a
def eventual_linear_change_height_criterion : Prop := ∀ (k : Type) [Field k] [NumberField k] (x : k) (A : ℕ) (𝒬 : Finset ℕ), x ≠ 0 →
  (∀ p ∈ 𝒬, p.Prime ∧ ∃ (w : ValuationSubring k) (π : k), w.valuation (p : k) < 1 ∧ w.valuation π < 1 ∧
    w.valuation x ≤ w.valuation π ^ A) → A * ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight₁ x
def theta_field_condition : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] (κ : Type) [Fintype κ]
  (y : κ → k), (∀ φ : k →+* k', Height.logHeight (φ ∘ y) ≤ Module.finrank ℚ k' * Height.logHeight y) ∧
  (∀ i j, Height.logHeight₁ (y i / y j) ≤ Height.logHeight y) ∧
  (Height.logHeight fun o : Option κ => o.elim 1 y) ≤ ∑ i, Height.logHeight₁ (y i)

def number_field_valuation_condition_169 : Prop := intermediate_field_polynomial_condition_15 → matrix_growth_condition_1 → radius_degree_condition → bounded_intermediate_field_generators → valuative_field_condition_2 → stabilizer_index_and_conjugate_bounds → valuation_extension_neighborhood_hypothesis → valued_intermediate_field_condition_1 → neighborhood_valuation_extension_condition → height_bound_condition_3 → subfield_valuation_hypothesis → valuation_extension_neighborhood_principle → paired_orbit_test_and_nontriviality → group_image_intersection_density_bound → density_bound_on_disjoint_union →
  complex_tuple_arithmetic_condition → valuation_conditions_comap_iff → intermediate_valuation_hypothesis_4 → holds_for_admissible_forms.mutual_dependence_and_separation_1 → holds_for_admissible_forms.analytic_coordinate_action_laws → holds_for_admissible_forms.differential_extension_condition_2 → CanonicalHeights_1
def number_field_valuation_condition_20 : Prop := scalar_extension_condition_1.valuation_absolute_value_condition → scalar_extension_condition_1.uniform_valuation_power_relation_condition → scalar_extension_condition_1.binary_polynomial_valuation_condition → union_intersection_density_bound → CanonicalHeights_1 → bounded_intermediate_field_generators → height_bound_condition_3 → valuation_comparison_of_small_coordinate → tripotent_valuation_extension_condition → prime_field_principle → number_field_valuation_hypothesis_10 → valuation_extension_condition_17 → polynomial_method_condition
def theta_valuation_of_lie_and_matrix_hypotheses : Prop := polynomial_method_condition → etale_coordinate_intertwining → growth_ideal_transform_congruence → polynomial_arithmetic_valuation_condition → eventual_linear_change_height_criterion → theta_field_condition → adjoint_relation_of_local_coordinates → lie_trace_nondegeneracy → valuative_matrix_condition_2 → theta_bounded_subalgebra_condition
def weighted_degree_of_theta_and_valuation_data : Prop := local_valuation_bound_1 → unlikely_intersection_height_bound_2 → finite_place_chordal_distance_properties.is_admissible_theta_system → even_theta_relations_valuation_condition → scalar_extension_hypothesis → number_field_valuation_property → theta_bounded_subalgebra_condition → MatrixSubmoduleGeometry.binary_cubic_value_1 → lie_normalizer_reduction_2 → finite_place_chordal_distance_properties.weighted_degree_sequence_condition
end SiegelGeometry.weighted_degree_sequence_condition

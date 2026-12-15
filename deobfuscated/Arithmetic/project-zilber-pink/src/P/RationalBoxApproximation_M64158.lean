import P.NormalizedWeightCoordinates_M00909
import P.EventuallyAndOfFieldExtensions_M17692

set_option autoImplicit false
noncomputable section
namespace differential_continuity_condition
open Matrix Complex differential_continuity_condition.OrthogonalCoordinateConditions
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation GermExpressionBound Lie FiniteRelationWitnesses arithmeticAction_1 den is_compatible_complex_structure_1 exists_uniform_specialization_bounds exi_130 complex_of_rooted_direction_system toR number_field_evaluation_estimate exists_bounded_eliminant_of_invariant_family level_function_space trace_span_of_paired_scalars Sig_100 lie_subspace_compatible SmallRangeSequence analytic_sequence_of_auxiliary_hypotheses congruent_at_prime)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def graph_coordinates (δ : GermExpressionBound g) : upper_half_plane_relation g ℝ := δ.1.map (Int.cast : ℤ → ℝ)
structure BoundedHomogeneousGerm (X : Set (WittCoordinateLift g)) (M b : ℕ) (u : WittCoordinateLift g → ℂ) : Prop where
  integral_of_derivation_valuation_bounds : DifferentiablePointGerm X u
  inv : ∀ τ ∈ X, ∀ τ' ∈ X, ∀ s : ℂ, number_field_evaluation_estimate M τ' = s • number_field_evaluation_estimate M τ → u τ' = s ^ b * u τ
  bdd : ∃ C : ℝ, ∀ τ ∈ X, ‖u τ‖ ≤ C * ‖number_field_evaluation_estimate M τ‖ ^ b
structure RationalBoxApproximation (𝔥 : Lie g) {G : Type} [Group G] (a : G → WittCoordinateLift g → WittCoordinateLift g) (j : G → WittCoordinateLift g → ℂ) (w : ℕ) (G₀ : Subgroup G)
    (M : ℕ) (𝒯 : Finset (Finset (FiniteRelationWitnesses g M))) : Prop where
  exists_limit_polynomial_system : ApproximateRootTranslations 𝔥 a j w
  field_tower_polynomial_criterion : Sig_100 g M 𝒯
  exists_spanning_field_generators : G₀.Normal
  fin : G₀.FiniteIndex
  rep : ∀ γ ∈ G₀, ∃ δ, SubmoduleLimitModel 𝔥 a j w γ δ
  sep : ∀ δ ∈ trace_span_of_paired_scalars g M, ∀ τ ∈ exists_uniform_specialization_bounds 𝔥, arithmeticAction_1 δ.1 τ ∈ exists_uniform_specialization_bounds 𝔥 → ∃ γ ∈ G₀, ∀ σ ∈ exists_uniform_specialization_bounds 𝔥,
    a γ σ = arithmeticAction_1 δ.1 σ ∧ j γ σ ^ 2 = (den δ.1 σ).det ^ (2 * w)

def complex_tuple_arithmetic_condition : Prop := ∀ g, (∀ (δ : GermExpressionBound g) τ, siegel_transform_1 (graph_coordinates δ) τ = arithmeticAction_1 δ.1 τ ∧ witt_lift_upper_half_plane_transform (graph_coordinates δ) τ = den δ.1 τ) ∧
  (∀ δ : GermExpressionBound g, graph_coordinates δ ∈ symplecticGroup (Fin g) ℝ) ∧ (∀ τ : WittCoordinateLift g, siegel_transform_1 1 τ = τ) ∧
  ∀ u ∈ symplecticGroup (Fin g) ℝ, DifferentiablePointGerm (exi_130 g) (fun τ => (witt_lift_upper_half_plane_transform u τ).det) ∧ (∀ p q, DifferentiablePointGerm (exi_130 g) fun τ => siegel_transform_1 u τ p q) ∧
    ∀ τ ∈ exi_130 g, siegel_transform_1 u τ ∈ exi_130 g ∧ complex_of_rooted_direction_system (siegel_transform_1 u τ) = u * complex_of_rooted_direction_system τ * u⁻¹ ∧
      ‖(witt_lift_upper_half_plane_transform u τ).det‖ ^ 2 * ((siegel_transform_1 u τ).map im).det = (τ.map im).det ∧ ∀ v ∈ symplecticGroup (Fin g) ℝ,
        siegel_transform_1 (v * u) τ = siegel_transform_1 v (siegel_transform_1 u τ) ∧ witt_lift_upper_half_plane_transform (v * u) τ = witt_lift_upper_half_plane_transform v (siegel_transform_1 u τ) * witt_lift_upper_half_plane_transform u τ
def quantitative_matrix_descent_criterion : Prop := ∀ g (𝔥 : Lie g) τ₀, SmallRangeSequence 𝔥 τ₀ → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ δ : GermExpressionBound g, congruent_at_prime M₀ δ.1 1 →
  ∀ τ ∈ exists_uniform_specialization_bounds 𝔥, arithmeticAction_1 δ.1 τ ∈ exists_uniform_specialization_bounds 𝔥 → NormalizedWeightCoordinates 𝔥 (graph_coordinates δ)
def exists_graph_coordinates_intertwining : Prop := ∀ g (𝔥 : Lie g) τ₀, SmallRangeSequence 𝔥 τ₀ → ∀ u ∈ symplecticGroup (Fin g) ℝ, NormalizedWeightCoordinates 𝔥 u → ∃ N : ℕ, 0 < N ∧
  ∀ δ : GermExpressionBound g, congruent_at_prime N δ.1 1 → NormalizedWeightCoordinates 𝔥 (graph_coordinates δ) → ∃ δ' : GermExpressionBound g, u * graph_coordinates δ = graph_coordinates δ' * u
def matrix_norm_condition_4 : Prop := complex_tuple_arithmetic_condition → exists_graph_coordinates_intertwining → siegel_action_translation_condition
def is_regular_within_at : Prop := ∀ g M 𝒯, Sig_100 g M 𝒯 → ∀ (𝔩 : Lie g) τ₀, lie_subspace_compatible 𝔩 τ₀ → ∀ b u, BoundedHomogeneousGerm (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀) M b u →
  Closed_1 (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀) (level_function_space M) {τ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ | u τ = 0}
def matrix_norm_bound_1 : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → WittCoordinateLift g → WittCoordinateLift g) j w G₀ M 𝒯, RationalBoxApproximation 𝔥 a j w G₀ M 𝒯 →
  ∀ f ∈ filtered_piece_le_homogeneous_image 𝔥 a j w G₀, ∀ T ∈ 𝒯, ∃ e b : ℕ, 0 < e ∧ BoundedHomogeneousGerm (exists_uniform_specialization_bounds 𝔥) M b fun τ => exists_bounded_eliminant_of_invariant_family M T τ * f τ ^ e
def rational_box_matrix_norm_bound : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → WittCoordinateLift g → WittCoordinateLift g) j w G₀ M 𝒯, RationalBoxApproximation 𝔥 a j w G₀ M 𝒯 →
  ∃ Λ : Subgroup G, Λ.FiniteIndex ∧ (∀ γ ∈ Λ, ∃ δ ∈ trace_span_of_paired_scalars g M, ∀ τ ∈ exists_uniform_specialization_bounds 𝔥, a γ τ = arithmeticAction_1 δ.1 τ) ∧
    ∀ h ∈ level_function_space M, ∃ f ∈ filtered_piece_le_homogeneous_image 𝔥 a j w Λ, ∀ τ ∈ exists_uniform_specialization_bounds 𝔥, f τ = 0 ↔ h τ = 0
def matrix_descent_1 : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → WittCoordinateLift g → WittCoordinateLift g) j w, ApproximateRootTranslations 𝔥 a j w →
  ∀ (Λ : Subgroup G), ∀ f ∈ filtered_piece_le_homogeneous_image 𝔥 a j w Λ,
    (Λ.Normal → ∀ γ, ∃ f' ∈ filtered_piece_le_homogeneous_image 𝔥 a j w Λ, ∀ τ ∈ exists_uniform_specialization_bounds 𝔥, f' τ = 0 ↔ f (a γ τ) = 0) ∧
    (Λ.FiniteIndex → ∀ Γ, ∃ f' ∈ filtered_piece_le_homogeneous_image 𝔥 a j w Γ, ∀ τ ∈ exists_uniform_specialization_bounds 𝔥, f' τ = 0 ↔ ∃ γ ∈ Γ, f (a γ τ) = 0)
def intermediate_field_matrix_condition_8 : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → WittCoordinateLift g → WittCoordinateLift g) j w G₀ M 𝒯, RationalBoxApproximation 𝔥 a j w G₀ M 𝒯 →
  ∀ Γ, G₀ ≤ Γ → ∀ W, Closed_1 (exists_uniform_specialization_bounds 𝔥) (filtered_piece_le_homogeneous_image 𝔥 a j w Γ) W ↔ Closed_1 (exists_uniform_specialization_bounds 𝔥) (level_function_space M) W ∧ exists_nsmul_mem_lattice_span a Γ W = W
def matrix_norm_hypothesis : Prop := is_regular_within_at → matrix_norm_bound_1 → rational_box_matrix_norm_bound → matrix_descent_1 → intermediate_field_matrix_condition_8
def local_conjugate_weight_compatibility : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → WittCoordinateLift g → WittCoordinateLift g) j w, ApproximateRootTranslations 𝔥 a j w →
  ∀ γ, ∀ 𝔨 ≤ 𝔥, ∃ h_loc_10035 ≤ 𝔥, a γ '' exists_uniform_specialization_bounds 𝔨 = exists_uniform_specialization_bounds h_loc_10035
def analytic_map_differential_bound : Prop := ∀ (A : Type) (X S D : Set A) (𝓕 : Set (A → ℂ)) (is_subalgebra_orbit_image : Set A → Prop), SiegelGeometry.F.NoetherianHeightHypotheses X 𝓕 →
  SiegelGeometry.F.zilber_pink_height_bound_2 X 𝓕 is_subalgebra_orbit_image → is_subalgebra_orbit_image S → D ⊆ S → (∀ Z Z', Closed_1 X 𝓕 Z → Closed_1 X 𝓕 Z' → Z ⊆ S → Z ∩ D ⊆ Z' → Z ⊆ Z') →
  SiegelGeometry.F.NoetherianHeightHypotheses D 𝓕 ∧ (∀ W, matrix_domain_condition X 𝓕 W → W ⊆ S → matrix_domain_condition D 𝓕 (W ∩ D)) ∧ exists_convex_interpolation_data D 𝓕 D = exists_convex_interpolation_data X 𝓕 S ∧
    SiegelGeometry.F.zilber_pink_height_bound_2 D 𝓕 (fun Y => ∃ T, is_subalgebra_orbit_image T ∧ T ⊆ S ∧ Y = T ∩ D) ∧
    (witt_lift_matrix_differential_condition X 𝓕 is_subalgebra_orbit_image → witt_lift_matrix_differential_condition D 𝓕 fun Y => ∃ T, is_subalgebra_orbit_image T ∧ T ⊆ S ∧ Y = T ∩ D)
def theta_stabilizer_action_norm_bound : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → WittCoordinateLift g → WittCoordinateLift g) j w G₀ M 𝒯, RationalBoxApproximation 𝔥 a j w G₀ M 𝒯 →
  ∀ f ∈ filtered_piece_le_homogeneous_image 𝔥 a j w ⊤, ∀ τ₀ ∈ exists_uniform_specialization_bounds 𝔥, f τ₀ ≠ 0 → ∃ k f', IsForm_1 𝔥 a j w ⊤ k f' ∧ f' τ₀ ≠ 0 ∧
    (∀ τ ∈ exists_uniform_specialization_bounds 𝔥, f τ = 0 → f' τ = 0) ∧ ∃ C : ℝ, ∀ τ ∈ exists_uniform_specialization_bounds 𝔥, ‖f' τ‖ ^ 2 * (τ.map im).det ^ (w * k) ≤ C
def polynomial_filtration_condition_2 : Prop := quantitative_matrix_descent_criterion → rational_box_matrix_norm_bound → matrix_descent_1 → intermediate_field_matrix_condition_8 → local_conjugate_weight_compatibility → analytic_map_differential_bound → Quantitative_1

example {A : Type} (X : Set A) 𝓕 is_subalgebra_orbit_image : witt_lift_matrix_differential_condition X 𝓕 is_subalgebra_orbit_image = SiegelGeometry.F.witt_lift_matrix_differential_condition X 𝓕 is_subalgebra_orbit_image ∧
  matrix_differential_condition_5 X 𝓕 is_subalgebra_orbit_image = SiegelGeometry.F.matrix_differential_condition_5 X 𝓕 is_subalgebra_orbit_image := ⟨rfl, rfl⟩

end differential_continuity_condition

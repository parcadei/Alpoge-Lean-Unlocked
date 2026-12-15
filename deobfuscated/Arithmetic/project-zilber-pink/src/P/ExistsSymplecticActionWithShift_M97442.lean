import P.ThetaLevelHypotheses_M96345

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_index_list_1
open Matrix finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.IntegralValuations finite_scale_index.ValuationLinearAlgebra
open matrix_coordinate_polynomial (NondegenerateThetaFrame IsRationalIsomorphismWithDenominators valuation_orbit_relation period_comparison_family valuation_presentation_condition valuation_polynomial_estimate_7 prime_minpoly_condition_2 theta_transform_condition)
open integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv ContainsSpecialLinear_1 pairing_condition_of_abs_det_le trdeg_of_independent_coordinate_polynomials)

def exists_symplectic_action_with_shift : Prop := bounded_product_principle fun T m V p => ∀ 𝓗 δ s Φ x I τ (Δ : Subgroup T.G), IsRationalIsomorphismWithDenominators m.Γ 𝓗 (2 * p ^ T.n) → δ ∈ 𝓗 → Int_100 s δ Φ → s • δ • x = x →
  valuation_relation_condition m V x I τ → m.cartier_image_condition Alg_100 x → polynomial_ideal_point_set_condition m V Δ x → (∀ η ∈ Δ, ∃ η', preserves_product_and_polynomial m V (.zpowers η) ∧ preserves_product_and_polynomial m V (.zpowers η') ∧ η' * δ * η⁻¹ ∈ 𝓗 ∧
    NondegenerateThetaFrame m V p (η • x) (η' • x)) → monodromy_comparison_condition m V p s δ Φ x I τ ∧ ∀ w, DifferentialHeightData m V τ w → ∃ j, ∃ h ∈ m.A V ⊤, T.ideal_tuple_condition j h ∧ V.valuation (T.ev x h) = 1 ∧
      ∀ y, V.valuation (T.ev y h) = 1 → power_series_evaluation_condition m V w (m.Γ ⊓ exists_alg_equiv_of_fixed_values δ m.Γ) y → m.WittCoordinateLift V (s • δ • y) ∧ BoundedProductRing m V Φ (m.Γ ⊓ exists_alg_equiv_of_fixed_values δ m.Γ) y
def UniformBounds_1 : Prop := bounded_product_principle fun T m V p => ∀ 𝓗 δ s Φ x I τ, IsRationalIsomorphismWithDenominators m.Γ 𝓗 (2 * p ^ T.n) → δ ∈ 𝓗 → monodromy_comparison_condition m V p s δ Φ x I τ →
  ∃ (j : ℕ) (h : m.A V ⊤), T.ideal_tuple_condition j h.1 ∧ h ∉ m.map_aeval_eq_zero_of_ker_le V ⊤ ∧ ∀ y, m.WittCoordinateLift V y → V.valuation (T.ev y h.1) = 1 →
    ∃ γ ∈ m.Γ, NondegenerateThetaFrame m V p y ((δ * γ) • y) ∧ ∀ β ∈ 𝓗, NondegenerateThetaFrame m V p y (β • y) → β * (δ * γ)⁻¹ ∈ m.Γ
section
variable {T : CompatibleLevelOperators} (m : T.PadicComplexRealization) (V : ValuationSubring ℂ) (p : ℕ)
def BoundedSumFiltration (δ : T.G) (x y : T.X) : Prop := ∀ σ Ψ A, section_coordinate_condition V p σ → induced_specialization m σ Ψ A x → Ari_100 m A → m.SplitInvariantFrame V A → ∃ γ ∈ m.Γ ⊓ exists_alg_equiv_of_fixed_values δ m.Γ, ∀ y',
  T.orbit_approximation σ Ψ A (γ • y) y' → (∀ f ∈ m.B V A, V.valuation (σ (T.ev (γ • y) f) - T.ev (γ • y) f ^ p) < 1) →
    ∃ t : ℂˣ, m.ConjugatePeriodLattice V A (t • δ • γ • y) y'
end
def bounded_sum_filtration_of_lift_comparison : Prop := bounded_product_principle fun T m V p => ∀ 𝓗 δ s Φ x I τ s' Φ' y I' τ', IsRationalIsomorphismWithDenominators m.Γ 𝓗 (2 * p ^ T.n) → δ ∈ 𝓗 → monodromy_comparison_condition m V p s δ Φ x I τ →
  Int_100 s' δ Φ' → valuation_relation_condition m V y I' τ' → (∃ u : ZeroFreePolydisc T ℂ, ∃ t : ℂˣ, IsUnit u ∧ m.WittCoordinateLift V (t • δ • y) ∧
    ∀ i, WeightedIrreducibilityBounds V (u * τ' (Φ' (m.z i)) - τ' (m.z i) ^ p)) → BoundedSumFiltration m V p δ x y

def prime_valuation_bound : Prop := N.analytic_matrix_condition_17 → rational_box_arithmetic_condition → repeated_block_matrix → orbit_data_product_and_uniqueness → valuation_presentation_condition
def valuation_polynomial_lifting : Prop := field_tower_derivation_property fun D _ M T o m => ∀ c 𝔱, ContainsSpecialLinear_1 D c 𝔱 → holds_after_finite_extension fun p v => ∀ δ, SelfAdjointLieProjection v c 𝔱 (o.mat δ) →
  o.mat δ ∈ period_comparison_family D p M (o.mat δ) ∧ IsRationalIsomorphismWithDenominators m.Γ (o.mat ⁻¹' period_comparison_family D p M (o.mat δ)) (2 * p ^ T.n)
def prime_valuation_condition_1 : Prop := F.CanonicalHeights_1 → valuation_presentation_condition → valuation_polynomial_lifting
def theta_locus_cardinality_criterion : Prop := field_tower_derivation_property fun D C M _ o m => ∀ c 𝔱, ContainsSpecialLinear_1 D c 𝔱 → plane_map_condition C c 𝔱 → holds_after_finite_extension fun p v => ∀ δ η x (d : ℕ), SelfAdjointLieProjection v c 𝔱 (o.mat δ) →
  o.pr x = c → m.cartier_image_condition Alg_100 x → d.Coprime p → WeightedPullbackData D D d (o.mat η) → m.WittCoordinateLift v.V (η • x) → ∃ η', WeightedPullbackData D D d (o.mat η') ∧
    o.mat (η' * δ * η⁻¹) ∈ period_comparison_family D p M (o.mat δ) ∧ NondegenerateThetaFrame m v.V p (η • x) (η' • x)
def continuous_measure_condition_2 : Prop := fib_100.integer_exponent_data → galois_level_hom_compatibility → valuation_presentation_condition → valuation_polynomial_estimate_7 → parametrization_local_height_condition → parametrization_local_field_condition → repeated_block_matrix → theta_locus_cardinality_criterion
def stabilizer_index_and_conjugate_bounds : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) c 𝔱, ContainsSpecialLinear_1 D c 𝔱 → holds_after_finite_extension fun _ v => ∀ δ, SelfAdjointLieProjection v c 𝔱 δ →
  integral_matrix_polynomial_bound.Stab v C 1 {β | ∃ γ ∈ D.norm_kronecker_eq_mul 3, ∃ γ' ∈ D.norm_kronecker_eq_mul 3, β = pairing_condition_of_abs_det_le γ'.1 * (δ * pairing_condition_of_abs_det_le γ.1)}
def matrix_submodule_index_bound : Prop := F.CanonicalHeights_1 → fib_100.integer_exponent_data → galois_level_hom_compatibility → polynomial_family_property_1 → valuation_presentation_condition → parametrization_local_height_condition → parametrization_local_field_condition → repeated_block_matrix → orbit_data_product_and_uniqueness → stabilizer_index_and_conjugate_bounds
def theta_frame_iff_coordinate_relation : Prop := field_tower_derivation_property fun _ C M _ o m => M = 3 → ∀ p (v : PadicComplexValuation p) x x', p.Prime → m.WittCoordinateLift v.V x →
  (NondegenerateThetaFrame m v.V p x x' ↔ matrix_coordinate_polynomial.theta_ratio_frobenius_congruence v C (o.pr x) (o.pr x'))
def valuation_polynomial_hypothesis : Prop := universal_height_condition fun _ C c 𝔱 M T o m => M = 3 → holds_after_finite_extension fun p v => ∀ δ x y i, SelfAdjointLieProjection v c 𝔱 (o.mat δ) → o.pr x = c →
  T.ev x (m.z i) = 1 → m.WittCoordinateLift v.V y → BoundedSumFiltration m v.V p δ x y → integral_matrix_polynomial_bound.DifferentialGeneratingSystem v C (o.mat δ) (o.pr y)
def prime_specialization_condition : Prop := F.CanonicalHeights_1 → fib_100.integer_exponent_data → fib_100.polynomial_approximation_condition → unit_valuation_locus_realization → parametrization_local_height_condition → parametrization_local_field_condition → repeated_block_matrix → kernel_vector_polynomial_valuation_condition → valuative_polynomial_bound_1 → even_theta_relations_condition_1 → polynomial_valuation_condition_13 → valuation_polynomial_hypothesis
def valuation_chart_of_theta_level_hypotheses : Prop := exists_symplectic_action_with_shift → valuation_polynomial_lifting → theta_locus_cardinality_criterion → prime_minpoly_condition_2 → unit_valuation_locus_realization → kernel_vector_polynomial_valuation_condition → mv_polynomial_valuation_criterion → valuation_polynomial_of_uniformization
def theta_transform_of_level_hypotheses : Prop := admissible_weight.local_coordinate_bound_of_large_subset → ratio_data_of_finite_fiber_images → UniformBounds_1 → bounded_sum_filtration_of_lift_comparison → valuation_polynomial_lifting → stabilizer_index_and_conjugate_bounds → theta_frame_iff_coordinate_relation → valuation_polynomial_hypothesis → valuation_polynomial_of_uniformization → unit_valuation_locus_realization → parametrization_local_height_condition → repeated_block_matrix → kernel_vector_polynomial_valuation_condition → mv_polynomial_valuation_criterion → even_theta_relations_condition_1 → local_polynomial_valuation_condition → polynomial_valuation_condition_13 → theta_transform_condition

end finite_scale_index.analytic_index_list_1

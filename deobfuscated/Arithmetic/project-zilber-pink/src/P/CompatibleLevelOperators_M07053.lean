import P.IterateGrowthBounds_M05918

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis
open Matrix Complex
open W hiding affine_embedding_principle has_valuation_pullback_bounds matrix_extension_hypothesis hypersurface_valuation_condition even_theta_size_condition coordinate_field_generation polynomial_method_hypothesis AffineLieMorphism differential_integrality_condition_2 parametric_polynomial_prime_condition even_theta_independence valuation_frame_condition_3 valuation_extension_assumption even_theta_relations_compatible differential_valuation_condition_3 valuation_differentiability_condition differential_valuation_bound local_derivation_condition_3 signed_level_compact_cover_criterion
open analytic_on_complex_ball (has_normalized_inverse_data local_parameter differential_height_family_condition sum_100 exists_bounded_integer_kernel_generators)
open polynomial_differentiation_condition_1 hiding differential_integrality_property cocharacter_analytic_continuation differential_integrality_condition_2 even_theta_independence polynomial_filtration_condition_2 weighted_pullback_formula
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation ThresholdIndexedPath)

def AlgebraicCoordinateData {D : IsHypersurfacePresentation} {m : ℕ} (ρ : Fin D.n → transform_compatible m ℚ) (ψ : transform_compatible m ℚ) (z : transform_compatible m ℝ) (y : complex_coordinate_condition D.n ℝ) : Prop :=
  (bifiltration_and_deriv_compatibility_of_over ψ * NormedSpace.exp ((Real.pi / 2) • ((2 : ℝ) • ∑ k, y k • bifiltration_and_deriv_compatibility_of_over (ρ k) + z))).PosDef
def signed_level_modular_matrix_condition : Prop := ∀ D m ρ ψ a y z t e, ModularDivisibilityData (D := D) (m := m) ρ ψ a y z t e → AlgebraicCoordinateData ρ ψ z y
def differential_integrality_property : Prop := ∀ (D : IsHypersurfacePresentation) (α : transform_compatible D.n ℚ) (q : ℕ), valuative_differential_condition D → D.OrderedFamilyIso D α → q.Coprime 3 →
  IsIntegral ℤ (((q : ℚ) / 3) • (α - 1)) → bifiltration_and_deriv_compatibility_of_over α ∈ BoundedCentralizerWitness D
def uniform_transform_bound_3 : Prop := ∀ D, valuative_differential_condition D → ∃ (J : _) (m : ℕ) (A : transform_compatible m ℤ) (e f : _), PlaneCurveParametrizationData D J A e f
def differential_relation_condition_2 : Prop := Lie.matrix_extension_condition_4 → uniform_transform_bound_3
def paired_differential_integrality : Prop := uniform_transform_bound_3 → ideal_factorization_condition_1 → period_tuple_condition → differential_integrality_property ∧ polynomial_differentiation_condition_1.differential_integrality_property

section
variable (D : IsHypersurfacePresentation) (y₀ : complex_coordinate_condition D.n ℝ) (t : Fin 2 → transform_compatible D.n ℚ) (η : ℝ) (Γ : Subgroup (matrix_transformation_group D.n)) (B T k : ℕ)
abbrev IsQuasiperiodicLift := Fin 2 → transform_compatible D.n ℚ → complex_coordinate_condition D.n ℝ → ℂ
def box_parametrization_principle (P : Fin 2 → transform_compatible D.n ℚ → complex_coordinate_condition D.n ℝ → Prop) : Prop := ∀ i l, AffineLieMorphism D B (t i) l → ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), P i l y
def ProjectiveLatticeEmbedding (f : IsQuasiperiodicLift D) : Prop := box_parametrization_principle D t B (fun i l y => dist_le_of_observable_family_close D l (f i l) ∧ ∀ γ ∈ Γ,
  f i (pairing_condition_of_abs_det_le γ * l * pairing_condition_of_abs_det_le γ⁻¹) (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ k * f i l y) ∧
  ∀ l x, (∀ i, AffineLieMorphism D B (t i) (l i)) → paired_transform_approximation D y₀ t η T l x → f 0 (l 0) x = f 1 (l 1) x
def differential_bound (f : IsQuasiperiodicLift D) (C : ℝ) : Prop := box_parametrization_principle D t B fun i l y => isi_100 D k (f i l) y ≤ C
def polynomial_family_relation (v : complex_coordinate_condition D.n ℝ → ℂ) : Prop := FilteredRationalSection D Γ 1 k v ∧ ∃ y ∈ D.X, v y ≠ 0
def Inv_100 (β : ℝ) (F : IsQuasiperiodicLift D) : Prop := (∀ l x, (∀ i, AffineLieMorphism D B (t i) (l i)) → paired_transform_approximation D y₀ t η T l x → bounded_complex_family β fun i => F i (l i) x) ∧
  ∀ i l, AffineLieMorphism D B (t i) l → ∃ (m : ℕ) (φ : complex_coordinate_condition D.n ℝ → Fin m → ℂ), m ≤ β ∧ Span D (ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) (FilteredRationalSection D Γ l k) φ ∧
    ∀ y, aeval_eq_zero_iff_of_prime_relation l y = y → GermExpressionBound D T y → F i l y ≠ 0 ∧ (bounded_complex_family β fun o : Option (Fin m) => o.elim (F i l y) (φ y)) ∧
      ∀ γ ∈ Γ, bounded_complex_family β ![F i (pairing_condition_of_abs_det_le γ * l * pairing_condition_of_abs_det_le γ⁻¹) (arithmeticAction_1 γ y), D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ k * F i l y]
end
def affine_embedding_principle (P : ℕ → ∀ D : IsHypersurfacePresentation, ℕ → (Fin 2 → transform_compatible D.n ℚ) → Subgroup (matrix_transformation_group D.n) → ℕ → (ℕ → IsQuasiperiodicLift D → Prop) → Prop) : Prop :=
  ∀ η > 0, local_section_map_property fun c D X y₀ t => ∀ Γ Y B, Sig_100 D Γ Y → P c D (X + Y) t Γ B (ProjectiveLatticeEmbedding D y₀ t η Γ B (B ^ c))
def integral_derivative_condition : Prop := affine_embedding_principle fun c D X t Γ B T => ∀ k Z f, c ≤ k → (X + k + Z + 2) ^ c ≤ B → T k f → differential_bound D t B k f 1 → ∃ u, FilteredRationalSection D Γ 1 k u ∧
  (∀ y ∈ D.X, isi_100 D k u y ≤ c) ∧ box_parametrization_principle D t B fun i l y => WronskianValuationBounds D Z y → isi_100 D k (u - f i l) y ≤ 1 / 2
def integral_differential_condition_1 : Prop := monomial_parameter_count_condition → prime_power_residue_ring → finite_fiber_closure → polynomial_extension_criterion → differential_integrality_property → coordinate_field_generation → differential_valuation_condition_5 → saturated_subfield_valuation_obstruction → integral_derivative_condition
def differential_integrality_bound : Prop := affine_embedding_principle fun c D X t Γ B T => ∀ k k₀ (κ : ℕ) f u₀, c ≤ k₀ → (X + k + k₀ + κ + 2) ^ c ≤ B → T k f → differential_bound D t B k f 1 →
  FilteredRationalSection D Γ 1 k₀ u₀ → (∀ y ∈ D.X, isi_100 D k₀ u₀ y ≤ 1) → ∃ v, FilteredRationalSection D Γ 1 (k₀ + k) v ∧
    differential_bound D t B (k₀ + k) (fun i l => u₀ * f i l - v) (Real.exp (-κ))
def integral_differential_condition_5 : Prop := integral_derivative_condition → polynomial_method_hypothesis → differential_integrality_bound
def integral_derivative_condition_2 : Prop := local_section_map_property fun c D X _ t => ∀ B (Z k : ℕ) f, 0 < k → D.DifferentiablePointGerm f → box_parametrization_principle D t B fun _ l x => (∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), isi_100 D k f y ≤ 1) →
  WronskianValuationBounds D Z x → ∃ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), WronskianValuationBounds D ((X + 2) ^ c) y ∧ isi_100 D k f x ≤ (X + Z + 2) ^ (c * k) * isi_100 D k f y
def integral_derivative_bound : Prop := monomial_parameter_count_condition → polynomial_extension_criterion → polynomial_witness_bound → integral_derivative_condition_2
def polynomial_identity_condition_5 : Prop := local_section_map_property fun c D X _ t => ∀ B k₀, (X + 2) ^ c ≤ k₀ → ∃ u₀, polynomial_family_relation D (D.norm_kronecker_eq_mul 3) k₀ u₀ ∧ (∀ y ∈ D.X, isi_100 D k₀ u₀ y ≤ 1) ∧
  ∀ Γ Y k f (C : ℝ) i l, Sig_100 D Γ Y → AffineLieMorphism D B (t i) l → FilteredRationalSection D Γ l k f → (∃ C', ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), isi_100 D (k₀ + k) (u₀ * f) y ≤ C') ∧
    (0 < k → IsLUB (isi_100 D k f '' ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) C → ∃ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l),
      C ≤ (B + Y + k₀ + k + 2) ^ (c * (k₀ + k)) * isi_100 D (k₀ + k) (u₀ * f) y)
def polynomial_identity_of_degree_bound : Prop := zilber_pink_height_conjecture → finite_fiber_closure → scale_dominance_valuation_extension → intermediate_field_valuation_extension_property → wronskian_bounded_approximation → polynomial_method_hypothesis → integral_derivative_condition_2 → ArithmeticAnalyticParametrization → valuation_differential_condition_5 → polynomial_identity_condition_5
def differentiable_function_integral_estimate : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (U V : Submodule ℂ E) (N : ℕ), Module.rank ℂ V ≤ N →
  (∀ u ∈ U, ∃ v ∈ V, (N + 2) * ‖u - v‖ ≤ ‖u‖) → Module.rank ℂ U ≤ N
def differential_integrality_condition_1 : Prop := affine_embedding_principle fun c D X t Γ B T => ∀ k k₀ N (z : complex_coordinate_condition D.n ℝ → Fin N → ℂ) (f : Fin (N + 1) → IsQuasiperiodicLift D), 0 < k → (X + 2) ^ c ≤ k₀ →
  (X + k + k₀ + 2) ^ c ≤ B → Span D D.X (FilteredRationalSection D Γ 1 (k₀ + k)) z → (∀ j, T k (f j) ∧ differential_bound D t B k (f j) 1) →
    ∃ a : Fin (N + 1) → ℂ, a ≠ 0 ∧ box_parametrization_principle D t B fun i l y => ∑ j, a j * f j i l y = 0
def integral_differential_relation : Prop := continuous_differential_condition_4 → differential_integrality_bound → polynomial_identity_condition_5 → differentiable_function_integral_estimate → differential_integrality_condition_1
def absolute_value_condition_56 : Prop := ∀ e (Ω : Set (Fin e → ℂ)) f g, IsOpen Ω → IsPreconnected Ω → DifferentiableOn ℂ f Ω → DifferentiableOn ℂ g Ω →
  (∃ x ∈ Ω, g x ≠ (0 : ℂ)) → (∀ x ∈ Ω, ∃ C : ℝ, ∀ᶠ y in nhds x, ‖f y‖ ≤ C * ‖g y‖) →
    ∃ q, DifferentiableOn ℂ q Ω ∧ ∀ x ∈ Ω, f x = q x * g x
def cocharacter_analytic_continuation : Prop := affine_embedding_principle fun c D X t Γ B T => ∀ k f, (X + k + 2) ^ c ≤ B → T k f → ∃ u w v, FilteredRationalSection D Γ 1 k u ∧ w ≤ (X + k + 2) ^ c ∧
  polynomial_family_relation D Γ w v ∧ box_parametrization_principle D t B fun i l y => v y ≠ 0 → u y = f i l y
def integral_differential_condition_8 : Prop := differential_integrality_property → intermediate_field_valuation_extension_property → wronskian_bounded_approximation → linear_relations_analytic_matrix_condition → eventually_subset_of_iterate_locus_closure → continuous_differential_condition_4 → analytic_differential_criterion → polynomial_identity_condition_5 → differential_integrality_condition_1 → differential_span_height_comparison → absolute_value_condition_56 → cocharacter_analytic_continuation
def number_field_absolute_value_comparison : Prop := ∀ η > 0, local_section_map_property fun c D X y₀ t => ∀ Γ Y B k β F, Sig_100 D Γ Y → (X + Y + k + 2) ^ c ≤ B → 0 ≤ β →
  Inv_100 D y₀ t η Γ B (B ^ c) k β F → ∃ (r : ℕ) (z : complex_coordinate_condition D.n ℝ → Fin r → ℂ) (w : ℕ) (v : _), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧
    Span D D.X (FilteredRationalSection D Γ 1 k) z ∧ w ≤ (X + Y + k + 2) ^ c ∧ polynomial_family_relation D Γ w v ∧ ∀ l y, AffineLieMorphism D B (t 0) l → aeval_eq_zero_iff_of_prime_relation l y = y → GermExpressionBound D B y → v y ≠ 0 →
      bounded_complex_family ((B + β + 2) ^ c) fun o : Option (Fin r) => o.elim (F 0 l y) (z y)
def integral_differential_extension : Prop := differential_integrality_property → intermediate_field_valuation_extension_property → wronskian_bounded_approximation → analytic_differential_criterion → cocharacter_analytic_continuation → galois_label_integrality_condition → number_field_absolute_value_comparison
def integral_differential_criterion : Prop := SiegelGeometry.absolute_value_hypothesis → field_polynomial_compatibility_1 → polynomial_system_condition_28 → polynomial_analyticity_condition → signed_level_equivariance → theta_stabilizer_action_norm_bound → eventually_subset_of_iterate_locus_closure → continuous_differential_condition_4 → analytic_differential_criterion → number_field_absolute_value_comparison → siegel_family_number_field_valuation_condition → iterate_growth_polynomial_condition

structure CompatibleLevelOperators (D : IsHypersurfacePresentation) (t : Fin 2 → transform_compatible D.n ℚ) where
  H : Fin 2 → IsHypersurfacePresentation
  φ : ∀ i, Matrix (Fin D.n) (Fin (H i).n) ℚ
  c : Fin 2 → complex_coordinate_condition D.n ℝ
  y : ∀ i, complex_coordinate_condition (H i).n ℝ
  s : ∀ i, Fin 2 → transform_compatible (H i).n ℚ
  ok : ∀ i, RationalLieEmbedding D (t i) (H i) (φ i) (c i) ∧ CutOutInWeight_1 (H i) (y i) (s i) ∧ ∀ j, ∃ H' φ' c', RationalLieEmbedding (H i) (s i j) H' φ' c'
def integral_differential_condition_4 : Prop := ∀ D₀ y₀ t₀, ValuationPullbackBounds D₀ y₀ t₀ → ∃ W : CompatibleLevelOperators D₀ t₀, ∀ n, ∃ (c : ℕ) (q : ℚ) (η : ℝ), 0 < η ∧ ∀ D ι X t B, valuative_differential_condition D → D.n ≤ n →
  bounded_presentation_embedding D₀ D ι X X → determinant_product_equations D ι t₀ t → ∃ g ≤ c, ∃ (α : Fin 2 → transform_compatible D.n ℚ → transform_compatible D.n ℚ)
    (r : Fin 2 → transform_compatible D.n ℚ → Fin D.n → upper_half_plane_relation g ℚ) (τ : Fin 2 → transform_compatible D.n ℚ → complex_coordinate_condition D.n ℝ → WittCoordinateLift g),
    (∀ l T x, (∀ i, AffineLieMorphism D B (t i) (l i)) → paired_transform_approximation D (aeval_eq_zero_iff_of_prime_relation ι y₀) t η T l x →
      ∃ φ, level_period_relation ((X + B + T + 2) ^ c) (τ 0 (l 0) x) (τ 1 (l 1) x) φ) ∧ ∀ i l, AffineLieMorphism D B (t i) l → LieEndomorphismCompatibility D B (α i l) ∧
      l * α i l = α i l * t i ∧ IterateGrowthBounds D l (r i l) (τ i l) ((X + B + 2) ^ c) q ∧ (∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ T y, aeval_eq_zero_iff_of_prime_relation l y = y → WronskianValuationBounds D T y →
        ∃ φ, level_period_relation ((X + B + T + 2) ^ c) (τ i l y) (τ i (pairing_condition_of_abs_det_le γ * l * pairing_condition_of_abs_det_le γ⁻¹) (arithmeticAction_1 γ y)) φ) ∧ ∀ H φ ι' s B' j l',
        RationalLieEmbedding D l H φ (aeval_eq_zero_iff_of_prime_relation (α i l * ι) (W.c i)) → rational_matrix_bound_2 1 φ → φ * ι' = α i l * ι * W.φ i → bounded_presentation_embedding (W.H i) H ι' B' B' → determinant_product_equations H ι' (W.s i) s →
        AffineLieMorphism H B' (s j) l' → ∃ d ≤ (X + B + B' + 2) ^ c,
          FilteredValuationUnit D l (τ i l) D.norm_kronecker_eq_mul ((fun x => aeval_eq_zero_iff_of_prime_relation φ x + aeval_eq_zero_iff_of_prime_relation (α i l * ι) (W.c i)) '' ThetaLevelHypotheses H (bifiltration_and_deriv_compatibility_of_over l')) d
def integral_differential_condition_2 : Prop := ∀ g, ThresholdIndexedPath fun M => ∀ n q p b c₁, ∃ c : ℕ, ∀ (D : IsHypersurfacePresentation) l l' r r' τ τ' B B₀ 𝒥 h_arg_12912 γ φ y, D.n ≤ n → valuative_differential_condition D →
  |(scaled_mul_mem_filtration D.L ℤ).det| ≤ (B : ℕ) → IntegralDifferentialBasis D.L D.y₀ D.y₀ B₀ → IterateGrowthBounds (g := g) D l r τ B q → IterateGrowthBounds D l' r' τ' B q → γ ∈ D.norm_kronecker_eq_mul 3 → aeval_eq_zero_iff_of_prime_relation l y = y →
  aeval_eq_zero_iff_of_prime_relation l' (arithmeticAction_1 γ y) = arithmeticAction_1 γ y → GermExpressionBound D B y → level_period_relation B (τ y) (τ' (arithmeticAction_1 γ y)) φ → 𝒥 y ≠ 0 → h_arg_12912 (arithmeticAction_1 γ y) ≠ 0 → (∀ T ≥ (B + 2) ^ c₁,
    differential_growth_estimate D τ B₀ p b 𝒥 y T ((T + 2) ^ c₁) ∧ differential_growth_estimate D τ' B₀ p b h_arg_12912 (arithmeticAction_1 γ y) T ((T + 2) ^ c₁)) →
  bounded_complex_family ((B + 2) ^ c) (Sum.elim (valuation_bound_weighted_family D τ' M b h_arg_12912 (arithmeticAction_1 γ y)) (D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ p • valuation_bound_weighted_family D τ M b 𝒥 y))
def differential_integrality_bound_1 : Prop := adjoint_differential_measure_condition → polynomial_analyticity_condition → polynomial_system_condition_28 → square_corner_polynomial_hypothesis → integral_differential_condition_2
def derivative_integral_condition : Prop := ∀ q' : ℚ, uniform_analytic_principle fun c q D g l r τ B => ∀ l' (H : IsHypersurfacePresentation) φ z, ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l') ⊆ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l) → D.OrderedFamilyIso D l' → l' * l' = 1 →
  rational_matrix_bound_2 B l' → RationalLieEmbedding D l' H φ z → rational_matrix_bound_2 1 φ → φᵀ * scaled_mul_mem_filtration D.L ℚ * φ = q' • scaled_mul_mem_filtration H.L ℚ →
    IterateGrowthBounds (g := g) H 1 (fun k => ∑ i, φ i k • r i) (fun x => τ (aeval_eq_zero_iff_of_prime_relation φ x + z)) ((B + 2) ^ c) (q * q')
def integral_differentiability_condition_1 : Prop := ∀ n g, ∃ N > 0, ∀ (D : IsHypersurfacePresentation) l r τ B q (p b : ℕ) 𝒥 (C : ℝ), D.n ≤ n → valuative_differential_condition D → IterateGrowthBounds (g := g) D l r τ B q → D.DifferentiablePointGerm 𝒥 →
  (∃ H φ z, RationalLieEmbedding D l H φ z) → 0 < C → (∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), ‖𝒥 y‖ ^ 2 * sum_100 D y ^ p = C * ((τ y).map im).det ^ b) → EvenAutomorphicFunctionConditions D l τ (N * p) (N * b) (𝒥 ^ N)
def integral_differential_condition_3 : Prop := ∀ D₀ t₀ H₀ φ₀ c₀, valuative_differential_condition D₀ → D₀.OrderedFamilyIso D₀ t₀ → t₀ * t₀ = 1 → RationalLieEmbedding D₀ t₀ H₀ φ₀ c₀ → ∀ n, ∃ (c : ℕ) (q' : ℚ),
  ∀ D ι X t B α l, valuative_differential_condition D → D.n ≤ n → bounded_presentation_embedding D₀ D ι X X → determinant_product_equations D ι (fun _ => t₀) (fun _ => t) → LieEndomorphismCompatibility D B α → l * α = α * t → ∃ H φ ι',
    RationalLieEmbedding D l H φ (aeval_eq_zero_iff_of_prime_relation (α * ι) c₀) ∧ rational_matrix_bound_2 1 φ ∧ φ * ι' = α * ι * φ₀ ∧ bounded_presentation_embedding H₀ H ι' ((X + B + 2) ^ c) ((X + B + 2) ^ c) ∧
    φᵀ * scaled_mul_mem_filtration D.L ℚ * φ = q' • scaled_mul_mem_filtration H.L ℚ ∧ D.OrderedFamilyIso D l ∧ l * l = 1 ∧ rational_matrix_bound_2 ((X + B + 2) ^ c) l ∧
    (∀ Γ Y, Sig_100 D Γ Y → ∃ Γ', Sig_100 H Γ' ((X + Y + B + 2) ^ c) ∧ (∀ γ ∈ Γ, pairing_condition_of_abs_det_le γ * l = l * pairing_condition_of_abs_det_le γ → ∃ γ', pairing_condition_of_abs_det_le γ * φ = φ * pairing_condition_of_abs_det_le γ' ∧
      arithmeticAction_1 γ (aeval_eq_zero_iff_of_prime_relation (α * ι) c₀) = aeval_eq_zero_iff_of_prime_relation (α * ι) c₀) ∧ ∀ γ', γ' ∈ Γ' ↔ ∃ γ ∈ Γ, pairing_condition_of_abs_det_le γ * φ = φ * pairing_condition_of_abs_det_le γ' ∧ pairing_condition_of_abs_det_le γ * l = l * pairing_condition_of_abs_det_le γ) ∧
    ∀ y ∈ H.X, ∀ T, (GermExpressionBound H T y → GermExpressionBound D ((X + B + T + 2) ^ c) (aeval_eq_zero_iff_of_prime_relation φ y + aeval_eq_zero_iff_of_prime_relation (α * ι) c₀)) ∧
      (GermExpressionBound D T (aeval_eq_zero_iff_of_prime_relation φ y + aeval_eq_zero_iff_of_prime_relation (α * ι) c₀) → GermExpressionBound H ((X + B + T + 2) ^ c) y)
def integral_differential_hypothesis_1 : Prop := ∀ n (q' : ℚ), ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ ∀ (D H : IsHypersurfacePresentation) l φ z, D.n ≤ n → valuative_differential_condition D → D.OrderedFamilyIso D l → l * l = 1 →
  RationalLieEmbedding D l H φ z → φᵀ * scaled_mul_mem_filtration D.L ℚ * φ = q' • scaled_mul_mem_filtration H.L ℚ → (∀ f', H.DifferentiablePointGerm f' ↔ ∃ f, D.DifferentiablePointGerm f ∧ ∀ y ∈ H.X, f' y = f (aeval_eq_zero_iff_of_prime_relation φ y + z)) ∧
    ∃ j ∈ H.affine_pullback_mem, (fun y => (j y)⁻¹) ∈ H.affine_pullback_mem ∧ ∀ y ∈ H.X, ‖j y‖ ^ 2 * sum_100 H y ^ q = sum_100 D (aeval_eq_zero_iff_of_prime_relation φ y + z) ^ p ∧
      ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ γ', pairing_condition_of_abs_det_le γ * φ = φ * pairing_condition_of_abs_det_le γ' → pairing_condition_of_abs_det_le γ * l = l * pairing_condition_of_abs_det_le γ →
        j (arithmeticAction_1 γ' y) * D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) (aeval_eq_zero_iff_of_prime_relation φ y + z) ^ p = H.automorphy_factor_pow_ne_zero_and_continuous (local_parameter H γ') y ^ q * j y
def analytic_line_restriction_of_continuation : Prop := monomial_parameter_count_condition → zilber_pink_height_conjecture → prime_power_residue_ring → finite_fiber_closure → adjoint_differential_measure_condition → power_series_evaluation_valuation_condition → measure_differentiability_condition → intermediate_field_valuation_extension_property → wronskian_bounded_approximation → differential_integrality_property → integral_differential_condition_3 ∧ integral_differential_hypothesis_1
def differential_integrality_condition_2 : Prop := derivation_tower_condition ValuationPullbackBounds (fun τ : ℕ × ℝ => 0 < τ.1 ∧ 0 < τ.2) fun c τ D X y₀ t => ∀ M k B T, 0 < M → 3 ∣ M →
  ∃ F, Inv_100 D y₀ t τ.2 (D.norm_kronecker_eq_mul M) B T (τ.1 * k) ((X + M + k + B + T + 2) ^ c) F
def integral_derivative_property : Prop := SiegelGeometry.absolute_value_hypothesis → field_polynomial_compatibility_1 → differential_integrality_property → integral_differential_condition_4 → valuative_descent_condition → integral_differentiability_condition_1 → analytic_growth_hypothesis_1 → polynomial_system_condition_28 → polynomial_analyticity_condition → integral_differential_condition_2 → integral_differential_condition_3 → integral_differential_hypothesis_1 → derivative_integral_condition → intermediate_field_valuation_extension_condition_2 → iterate_growth_polynomial_condition → differential_integrality_condition_2
def even_theta_independence : Prop := derivation_tower_condition ValuationPullbackBounds (fun w₀ : ℕ => 0 < w₀) fun c w₀ D X _ t => ∀ M w B, 0 < M → 3 ∣ M → w₀ ∣ w →
  ∃ (r : ℕ) (z : complex_coordinate_condition D.n ℝ → Fin r → ℂ) (w' : ℕ) (v : _), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ Span D D.X (D.OrthogonalTripotentDecomposition M w) z ∧
    w' ≤ (X + M + w + 2) ^ c ∧ polynomial_family_relation D (D.norm_kronecker_eq_mul M) w' v ∧ ∀ l y, AffineLieMorphism D B (t 0) l → aeval_eq_zero_iff_of_prime_relation l y = y → GermExpressionBound D B y → v y ≠ 0 → z y ≠ 0 →
      bounded_complex_family ((X + M + w + B + 2) ^ c) (z y)
def even_theta_independence_of_integrality_comparison : Prop := differential_integrality_condition_2 → number_field_absolute_value_comparison → even_theta_independence
def analytic_differentiability_hypothesis_2 : Prop := local_section_map_property fun c D X y₀ _ => ∀ Γ Y k v, Sig_100 D Γ Y → polynomial_family_relation D Γ k v → ∃ α, LieEndomorphismCompatibility D ((X + Y + k + 2) ^ c) α ∧ v (aeval_eq_zero_iff_of_prime_relation α y₀) ≠ 0
def prime_power_window_integral_polynomial_condition : Prop := ∀ n, ∃ c : ℕ, ∀ (D D' : IsHypersurfacePresentation) p (N : ℕ), D.n ≤ n → valuative_differential_condition D → valuative_differential_condition D' → bounded_presentation_embedding D' D p N N → |(scaled_mul_mem_filtration D'.L ℤ).det| ≤ N →
  ∃ (q : ℕ) (j : complex_coordinate_condition D'.n ℝ → ℂ), 0 < q ∧ q ≤ (N + 2) ^ c ∧ D'.DifferentiablePointGerm j ∧ (∀ y ∈ D'.X, j y ≠ 0) ∧ (∀ M w f, D.OrthogonalTripotentDecomposition M w f →
    D'.OrthogonalTripotentDecomposition (M * q) (D.n / D'.n * w) fun y => j y ^ w * f (aeval_eq_zero_iff_of_prime_relation p y)) ∧ ∀ M w r (z : complex_coordinate_condition D.n ℝ → Fin r → ℂ) Δ M' k f, TaggedMatrixPreservation D M w z Δ →
      0 < M' → D'.OrthogonalTripotentDecomposition M' (D.n / D'.n * w * k) f → Int D'.X Set.univ k f fun y => j y ^ w • z (aeval_eq_zero_iff_of_prime_relation p y)
def polynomial_filtration_condition_2 : Prop := ∀ S, polynomial_differentiation_condition_1.valuation_extension_assumption → analytic_differential_criterion → even_theta_independence → theta_relation_condition_2 S → theta_valuation_condition S → polynomial_differentiation_condition_1.differential_valuation_condition_3 → analytic_continuation_hypothesis → valuation_subring_cover_condition → intermediate_field_valuation_condition_73 → analytic_map_differential_bound → polynomial_differentiation_condition_1.valuation_frame_condition_3 → analytic_differentiability_hypothesis_2 → prime_power_window_integral_polynomial_condition → polynomial_differentiation_condition_1.even_theta_size_condition S

end finite_scale_index.is_adjoint_weight_basis

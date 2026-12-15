import P.FinrankAdjoinLeCardOfGaloisLabels_M51324
import P.CompatibleLevelOperators_M07053
import P.GaloisRigidEquationsOfEmbeddingParamet_M48400

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.smooth_action_condition_1
open Matrix Complex MvPolynomial
open W hiding affine_embedding_principle has_valuation_pullback_bounds matrix_extension_hypothesis hypersurface_valuation_condition even_theta_size_condition coordinate_field_generation polynomial_method_hypothesis AffineLieMorphism differential_integrality_condition_2 parametric_polynomial_prime_condition even_theta_independence valuation_frame_condition_3 valuation_extension_assumption even_theta_relations_compatible differential_valuation_condition_3 valuation_differentiability_condition differential_valuation_bound local_derivation_condition_3 signed_level_compact_cover_criterion
open analytic_on_complex_ball (has_normalized_inverse_data local_parameter differential_height_family_condition sum_100 exists_bounded_integer_kernel_generators)
open polynomial_differentiation_condition_1 hiding differential_integrality_property cocharacter_analytic_continuation differential_integrality_condition_2 even_theta_independence polynomial_filtration_condition_2 weighted_pullback_formula
open is_adjoint_weight_basis (IsQuasiperiodicLift polynomial_family_relation)
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation power_series_order_ideal exi_130 complex_of_rooted_direction_system number_field_evaluation_estimate derivation_to_triples toR exists_derivation_over_algebraic_extension PlaceSpecialization ThresholdIndexedPath)

def period_lattice_pairing_1 : Prop := ∀ g, ThresholdIndexedPath fun M => ∀ τ ∈ exi_130 g, ∀ N : ℕ, 0 < N → ∃ T : Finset ℂ, T.card ≤ 8 * (M * N) ^ (4 * g + 2) ∧
  ∀ σ : ℂ ≃+* ℂ, (∀ z, z ^ (2 * (M * N) ^ 2) = 1 → σ z = z) → SiegelGeometry.HomogeneousEliminationData (number_field_evaluation_estimate M τ) (σ ∘ number_field_evaluation_estimate M τ) → ∀ i j,
    σ (number_field_evaluation_estimate (M * N) τ i / number_field_evaluation_estimate (M * N) τ j) ∈ T
def BoundedArithmeticTheta {A κ : Type} [Fintype κ] (X : Set A) (B : ℝ) (k : ℕ) (a : A → ℂ) (b : A → κ → ℂ) : Prop := W.BoundedArithmeticTheta X B k a b ∧
  ∀ y ∈ X, ∀ (l : ℂ) (β : ℝ), (∀ i, BoundedAlgebraicInteger β (l * b y i)) → BoundedAlgebraicInteger (B + k * β) (l ^ k * a y)
section
variable {A κ : Type} (X : Set A)
structure WeightedIrreducibilityBounds (wt : κ → ℕ) (z : A → κ → ℂ) (e Δ Q : ℕ) (B : ℝ) : Prop where
  minimal_relation_of_independent_eval : ∀ j j' P P', IsWeightedHomogeneous wt P j → IsWeightedHomogeneous wt P' j' → (∀ y ∈ X, eval (z y) (P * P') = 0) →
    (∀ y ∈ X, eval (z y) P = 0) ∨ ∀ y ∈ X, eval (z y) P' = 0
  deg : ∀ j n (P : Fin n → MvPolynomial κ ℂ), (∀ i, IsWeightedHomogeneous wt (P i) j) →
    LinearIndependent ℂ (fun i (y : X) => eval (z y) (P i)) → n ≤ Δ * (j + 1) ^ e
  homogeneous_system_of_integral_extension : ∃ S ⊆ X, (∀ y ∈ S, ∃ l : ℂ, l ≠ 0 ∧ ∀ i, BoundedAlgebraicInteger B (l ^ wt i * z y i)) ∧ ∀ j ≤ Q, ∀ P, IsWeightedHomogeneous wt P j →
    (∀ y ∈ S, eval (z y) P = 0) → ∀ y ∈ X, eval (z y) P = 0
end
def siegel_family_number_field_valuation_condition : Prop := ∀ e, ∃ c : ℕ, ∀ (A κ : Type) [Fintype κ] (X : Set A) (a : A → ℂ) (b : A → κ → ℂ) (k Δ : ℕ) (B : ℝ),
  0 < k → 0 ≤ B → WeightedIrreducibilityBounds X (fun o : Option κ => o.elim k fun _ => 1) (fun y o => o.elim (a y) (b y)) e Δ ((Δ + k + 2) ^ c) B →
  (∃ I : Fin (e + 1) → κ, compatible_level_coordinates X fun y => b y ∘ I) → Int X Set.univ k a b → ∃ d, d ≠ 0 ∧
    BoundedAlgebraicInteger ((Δ + k + Fintype.card κ + B + 2) ^ c) d ∧ BoundedArithmeticTheta X ((Δ + k + Fintype.card κ + B + 2) ^ c) k (fun y => d * a y) b
def polynomial_group_condition : Prop := ∀ g, SiegelGeometry.ThresholdIndexedPath fun M => ∃ c : ℕ, ∀ τ ∈ SiegelGeometry.exi_130 g, ∀ (B : ℝ) (N : ℕ), 0 ≤ B → 0 < N → bounded_complex_family B (SiegelGeometry.number_field_evaluation_estimate M τ) →
  bounded_complex_family ((B + N + 2) ^ c) (SiegelGeometry.number_field_evaluation_estimate (M * N) τ) ∧ ∀ α ∈ symplecticGroup (Fin g) ℚ, (∀ i j, (α i j).den ∣ N) →
    bounded_complex_family ((B + N + 2) ^ c) (Sum.elim (fun i => SiegelGeometry.number_field_evaluation_estimate M (SiegelGeometry.upper_half_plane_action α τ) i ^ 2)
      fun i => ((com_124 α).toBlocks₂₁ * τ + (com_124 α).toBlocks₂₂).det * SiegelGeometry.number_field_evaluation_estimate M τ i ^ 2)
def polynomial_system_condition_28 : Prop := ∀ g, SiegelGeometry.ThresholdIndexedPath fun M => ∃ c : ℕ, ∀ τ ∈ SiegelGeometry.exi_130 g, ∀ (N : ℕ) (U : Set (SiegelGeometry.upper_half_plane_relation g ℤ)),
  (∀ A ∈ U, (∀ A' ∈ U, A * A' = A' * A) ∧ SiegelGeometry.complex_of_rooted_direction_system τ * A.map Int.cast = A.map Int.cast * SiegelGeometry.complex_of_rooted_direction_system τ ∧
    -(J (Fin g) ℤ * Aᵀ * J (Fin g) ℤ * A).trace ≤ N) →
  SiegelGeometry.complex_of_rooted_direction_system τ ∈ Submodule.span ℝ ((fun A => A.map Int.cast) '' U) → bounded_complex_family ((N + 2) ^ c) (SiegelGeometry.number_field_evaluation_estimate M τ)
def square_corner_polynomial_hypothesis : Prop := ∀ g, ThresholdIndexedPath fun M => ∃ c : ℕ, ∀ τ ∈ exi_130 g, ∀ τ' ∈ exi_130 g, ∀ φ (N : ℕ) (B : ℝ) (Λ : WittCoordinateLift g), 0 ≤ B → level_period_relation N τ τ' φ →
  derivation_to_triples τ' * com_124 φ = Λ * derivation_to_triples τ → bounded_complex_family B (number_field_evaluation_estimate M τ) →
    bounded_complex_family ((B + N + 2) ^ c) (Sum.elim (fun i => number_field_evaluation_estimate M τ i ^ 2) fun i => Λ.det * number_field_evaluation_estimate M τ' i ^ 2)
def analytic_polynomial_condition_4 : Prop := ∀ m, ∃ c : ℕ, ∀ (Q A : transform_compatible m ℝ) (U : Set (transform_compatible m ℤ)) (B : ℕ), Q.PosDef → A ^ 3 = -A →
  A ∈ Submodule.span ℝ (SiegelGeometry.real_matrix_of_int '' U) → (∀ u ∈ U, (∀ i j, |u i j| ≤ B) ∧ (∀ u' ∈ U, u * u' = u' * u) ∧
    (SiegelGeometry.real_matrix_of_int u)ᵀ * Q = -(Q * SiegelGeometry.real_matrix_of_int u)) → ∃ d : ℕ, 0 < d ∧ d ≤ (B + 2) ^ c ∧ ∀ i j, BoundedAlgebraicInteger (c * Real.log (B + 2)) (d * (I * A i j)) ∧
      ∀ σ : ℂ ≃+* ℂ, (σ (I * A i j)).re = 0
section
variable {g : ℕ} (D : IsHypersurfacePresentation) (τ : complex_coordinate_condition D.n ℝ → WittCoordinateLift g)
def differential_growth_estimate (B₀ : DifferentialGeneratingSystem D.L D.y₀) (p b : ℕ) (𝒥 : complex_coordinate_condition D.n ℝ → ℂ) (y : complex_coordinate_condition D.n ℝ) (T : ℕ) (B : ℝ) : Prop := bounded_complex_family B (Sum.elim
  (fun S : {S : Matrix (Fin D.n) (Fin (differential_anticommutes_with_action D)) ℤ // ∀ j, quadratic_forms_eq_sum_embeddings D y (projective_line_zero_count (Sᵀ j)) ≤ T} => 𝒥 y * exists_integral_regular_representation D B₀ y S ^ p)
  fun S : {S : Matrix (power_series_order_ideal g) (Fin g) ℤ // ∀ j, |(fun i => (S i j : ℝ)) ⬝ᵥ (J (Fin g) ℝ * complex_of_rooted_direction_system (τ y)) *ᵥ fun i => (S i j : ℝ)| ≤ T} =>
    zero_free_polydisc_iff_ring_bifiltration (τ y) S ^ b)
variable (M p b : ℕ) (𝒥 : complex_coordinate_condition D.n ℝ → ℂ) (Γ : Subgroup (matrix_transformation_group D.n)) (B c : ℕ)
def EmbeddingParameters : Prop := ∀ γ ∈ Γ, ∀ T y, GermExpressionBound D T y →
  bounded_complex_family ((B + T + 2) ^ c) (Sum.elim (valuation_bound_weighted_family D τ M b 𝒥 (arithmeticAction_1 γ y)) (D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ p • valuation_bound_weighted_family D τ M b 𝒥 y))
def GaloisRigidEquations (l : transform_compatible D.n ℚ) (k : ℕ) : Prop := ∃ m ≤ (B + k + 2) ^ c, ∃ φ : complex_coordinate_condition D.n ℝ → Fin m → ℂ,
  Span D (ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) (FilteredRationalSection D Γ l (p * k)) φ ∧ ∀ T y, aeval_eq_zero_iff_of_prime_relation l y = y → GermExpressionBound D T y →
    bounded_complex_family ((B + T + k + 2) ^ c) (Sum.elim (fun i => valuation_bound_weighted_family D τ M b 𝒥 y i ^ k) (φ y))
end
def analytic_growth_hypothesis_1 : Prop := ∀ p b, uniform_analytic_principle fun c _ D _ l _ τ B => ∀ 𝒥 B₀, IntegralDifferentialBasis D.L D.y₀ D.y₀ B₀ → EvenAutomorphicFunctionConditions D l τ p b 𝒥 → ∃ s : ℂ, s ≠ 0 ∧
  ∀ T y, aeval_eq_zero_iff_of_prime_relation l y = y → GermExpressionBound D T y → ∀ T' ≥ (B + T + 2) ^ c, differential_growth_estimate D τ B₀ p b (fun x => s * 𝒥 x) y T' ((T' + 2) ^ c)
def kronecker_local_valuation_condition : Prop := ∀ e, ∃ c : ℕ, ∀ (A κ : Type) [Fintype κ] (X : Set A) (z : A → κ → ℂ) (Δ : ℕ) (B : ℝ), 0 ≤ B →
  WeightedIrreducibilityBounds X (fun _ => 1) z e Δ ((Δ + 2) ^ c) B → analytic_charts_on_homogeneous_zero_locus X z e → ∃ (δ m : ℕ) (𝒟 : Fin m → MvPolynomial κ ℂ), δ + m ≤ (Δ + 2) ^ c ∧
    (∀ y ∈ X, ∃ j, eval (z y) (𝒟 j) ≠ 0) ∧ ∀ j, (𝒟 j).IsHomogeneous δ ∧ (∀ μ, BoundedAlgebraicInteger ((Δ + Fintype.card κ + B + 2) ^ c) ((𝒟 j).coeff μ)) ∧
      ∀ k f i (P Q : MvPolynomial κ ℂ), Int X Set.univ k f z → P.IsHomogeneous (i + k) → Q.IsHomogeneous i → (∃ y ∈ X, eval (z y) Q ≠ 0) →
        (∀ y ∈ X, f y * eval (z y) Q = eval (z y) P) → ∃ R : MvPolynomial κ ℂ, R.IsHomogeneous (δ + k) ∧
          ∀ y ∈ X, eval (z y) Q ≠ 0 → f y * eval (z y) (𝒟 j) = eval (z y) R
def iterate_growth_polynomial_condition : Prop := ∀ g, ThresholdIndexedPath fun M => ∀ q p b c₁, 0 < b → analytic_polynomial_bound_3 g M b → local_section_map_property fun c D B _ t => ∀ r τ 𝒥 Γ k,
  IterateGrowthBounds (g := g) D 1 r τ B q → EvenAutomorphicFunctionConditions D 1 τ p b 𝒥 → Sig_100 D Γ B → EmbeddingParameters D τ M p b 𝒥 Γ B c₁ →
  (∀ i B' l, AffineLieMorphism D B' (t i) l → GaloisRigidEquations D τ M p b 𝒥 Γ (B + B') c₁ l k) → GaloisRigidEquations D τ M p b 𝒥 Γ B c 1 k
def galois_rigid_equations_of_embedding_parameters : Prop := ∀ g, SiegelGeometry.ThresholdIndexedPath fun M => ∀ D₀ n q p b c₁, valuative_differential_condition D₀ → ContainsSpecialLinear_1 D₀ → 0 < b → 0 < p → analytic_polynomial_bound_3 g M b → ∃ c : ℕ,
  ∀ D ι r τ B 𝒥 Γ d k, valuative_differential_condition D → D.n ≤ n → bounded_presentation_embedding D₀ D ι B B → IterateGrowthBounds (g := g) D 1 r τ B q → EvenAutomorphicFunctionConditions D 1 τ p b 𝒥 → Sig_100 D Γ B → d ≤ B →
    FilteredValuationUnit D 1 τ (fun _ => Γ) D.X d → EmbeddingParameters D τ M p b 𝒥 Γ B c₁ → GaloisRigidEquations D τ M p b 𝒥 Γ B c 1 k
section
variable (D : IsHypersurfacePresentation) (y₀ : complex_coordinate_condition D.n ℝ) (t : Fin 2 → transform_compatible D.n ℚ) (η : ℝ) (Γ : Subgroup (matrix_transformation_group D.n)) (B T k : ℕ)
def Inv_100 (β : ℝ) (F : IsQuasiperiodicLift D) : Prop := (∀ l x, (∀ i, AffineLieMorphism D B (t i) (l i)) → paired_transform_approximation D y₀ t η T l x → bounded_complex_family β fun i => F i (l i) x) ∧
  ∀ i l, AffineLieMorphism D B (t i) l → ∃ (m : ℕ) (φ : complex_coordinate_condition D.n ℝ → Fin m → ℂ), m ≤ β ∧ Span D (ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) (FilteredRationalSection D Γ l k) φ ∧
    ∀ y, aeval_eq_zero_iff_of_prime_relation l y = y → GermExpressionBound D T y → F i l y ≠ 0 ∧ (bounded_complex_family β fun o : Option (Fin m) => o.elim (F i l y) (φ y)) ∧
      ∀ γ ∈ Γ, bounded_complex_family β ![F i (pairing_condition_of_abs_det_le γ * l * pairing_condition_of_abs_det_le γ⁻¹) (arithmeticAction_1 γ y), D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ k * F i l y]
end
def number_field_absolute_value_comparison : Prop := ∀ η > 0, local_section_map_property fun c D X y₀ t => ∀ Γ Y B k β F, Sig_100 D Γ Y → (X + Y + k + 2) ^ c ≤ B → 0 ≤ β →
  Inv_100 D y₀ t η Γ B (B ^ c) k β F → ∃ (r : ℕ) (z : complex_coordinate_condition D.n ℝ → Fin r → ℂ) (w : ℕ) (v : _), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧
    Span D D.X (FilteredRationalSection D Γ 1 k) z ∧ w ≤ (X + Y + k + 2) ^ c ∧ polynomial_family_relation D Γ w v ∧ ∀ l y, AffineLieMorphism D B (t 0) l → aeval_eq_zero_iff_of_prime_relation l y = y → GermExpressionBound D B y → v y ≠ 0 →
      bounded_complex_family ((B + β + 2) ^ c) fun o : Option (Fin r) => o.elim (F 0 l y) (z y)
def integral_differential_condition_2 : Prop := ∀ g, ThresholdIndexedPath fun M => ∀ n q p b c₁, ∃ c : ℕ, ∀ (D : IsHypersurfacePresentation) l l' r r' τ τ' B B₀ 𝒥 h_arg_12912 γ φ y, D.n ≤ n → valuative_differential_condition D →
  |(scaled_mul_mem_filtration D.L ℤ).det| ≤ (B : ℕ) → IntegralDifferentialBasis D.L D.y₀ D.y₀ B₀ → IterateGrowthBounds (g := g) D l r τ B q → IterateGrowthBounds D l' r' τ' B q → γ ∈ D.norm_kronecker_eq_mul 3 → aeval_eq_zero_iff_of_prime_relation l y = y →
  aeval_eq_zero_iff_of_prime_relation l' (arithmeticAction_1 γ y) = arithmeticAction_1 γ y → GermExpressionBound D B y → level_period_relation B (τ y) (τ' (arithmeticAction_1 γ y)) φ → 𝒥 y ≠ 0 → h_arg_12912 (arithmeticAction_1 γ y) ≠ 0 → (∀ T ≥ (B + 2) ^ c₁,
    differential_growth_estimate D τ B₀ p b 𝒥 y T ((T + 2) ^ c₁) ∧ differential_growth_estimate D τ' B₀ p b h_arg_12912 (arithmeticAction_1 γ y) T ((T + 2) ^ c₁)) →
  bounded_complex_family ((B + 2) ^ c) (Sum.elim (valuation_bound_weighted_family D τ' M b h_arg_12912 (arithmeticAction_1 γ y)) (D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ p • valuation_bound_weighted_family D τ M b 𝒥 y))
def differential_integrality_condition_2 : Prop := derivation_tower_condition ValuationPullbackBounds (fun τ : ℕ × ℝ => 0 < τ.1 ∧ 0 < τ.2) fun c τ D X y₀ t => ∀ M k B T, 0 < M → 3 ∣ M →
  ∃ F, Inv_100 D y₀ t τ.2 (D.norm_kronecker_eq_mul M) B T (τ.1 * k) ((X + M + k + B + T + 2) ^ c) F
def even_theta_independence : Prop := derivation_tower_condition ValuationPullbackBounds (fun w₀ : ℕ => 0 < w₀) fun c w₀ D X _ t => ∀ M w B, 0 < M → 3 ∣ M → w₀ ∣ w →
  ∃ (r : ℕ) (z : complex_coordinate_condition D.n ℝ → Fin r → ℂ) (w' : ℕ) (v : _), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ Span D D.X (D.OrthogonalTripotentDecomposition M w) z ∧
    w' ≤ (X + M + w + 2) ^ c ∧ polynomial_family_relation D (D.norm_kronecker_eq_mul M) w' v ∧ ∀ l y, AffineLieMorphism D B (t 0) l → aeval_eq_zero_iff_of_prime_relation l y = y → GermExpressionBound D B y → v y ≠ 0 → z y ≠ 0 →
      bounded_complex_family ((X + M + w + B + 2) ^ c) (z y)

end finite_scale_index.smooth_action_condition_1

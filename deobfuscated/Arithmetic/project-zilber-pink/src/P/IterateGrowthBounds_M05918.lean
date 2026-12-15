import P.AdjointOrbitApproximation_M06423

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1
open Matrix Complex
open W hiding has_valuation_pullback_bounds matrix_extension_hypothesis hypersurface_valuation_condition even_theta_size_condition coordinate_field_generation polynomial_method_hypothesis AffineLieMorphism differential_integrality_condition_2 parametric_polynomial_prime_condition even_theta_independence valuation_frame_condition_3 valuation_extension_assumption even_theta_relations_compatible differential_valuation_condition_3 valuation_differentiability_condition differential_valuation_bound local_derivation_condition_3 signed_level_compact_cover_criterion
open analytic_on_complex_ball (has_normalized_inverse_data local_parameter differential_height_family_condition sum_100 exists_bounded_integer_kernel_generators)
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation power_series_order_ideal exi_130 complex_of_rooted_direction_system number_field_evaluation_estimate derivation_to_triples toR exists_derivation_over_algebraic_extension PlaceSpecialization ThresholdIndexedPath)
open MvPolynomial

section
variable {g : ℕ}
def eval_ratio_field_descent {R : Type} [CommRing R] (A : upper_half_plane_relation g R) : R := -(J (Fin g) R * Aᵀ * J (Fin g) R * A).trace
def auxiliary_matrix_minor {a b : Type} (N : ℕ) (A : Matrix a b ℚ) : Prop := ∃ q, 0 < q ∧ q ≤ N ∧ ∀ i j, (A i j).den ∣ q
def level_period_relation (N : ℕ) (τ τ' : WittCoordinateLift g) (φ : upper_half_plane_relation g ℚ) : Prop := φ.det ≠ 0 ∧ auxiliary_matrix_minor N φ ∧ eval_ratio_field_descent φ ≤ N ∧ toR φ * complex_of_rooted_direction_system τ = complex_of_rooted_direction_system τ' * toR φ
variable (D : IsHypersurfacePresentation) (l : transform_compatible D.n ℚ) (r : Fin D.n → upper_half_plane_relation g ℚ) (τ : complex_coordinate_condition D.n ℝ → WittCoordinateLift g)
def commute_or_bounded_common_multiple (x : complex_coordinate_condition D.n ℝ) : upper_half_plane_relation g ℝ := ∑ k, x k • toR (r k)
structure IterateGrowthBounds (B : ℕ) (q : ℚ) : Prop where
  inv : D.OrderedFamilyIso D l ∧ l * l = 1 ∧ rational_matrix_bound_2 B l ∧ (∀ k, auxiliary_matrix_minor B (r k)) ∧ 0 < q
  lie : ∀ x x', aeval_eq_zero_iff_of_prime_relation l x = x → aeval_eq_zero_iff_of_prime_relation l x' = x' → PlaceSpecialization (commute_or_bounded_common_multiple D r x) ∧
    commute_or_bounded_common_multiple D r x * commute_or_bounded_common_multiple D r x' - commute_or_bounded_common_multiple D r x' * commute_or_bounded_common_multiple D r x = commute_or_bounded_common_multiple D r (ad D.L ℝ x *ᵥ x')
  exists_common_valuation_denominator : ∃ (ζ : upper_half_plane_relation g ℝ) (Z : Set (upper_half_plane_relation g ℤ)), ζ ∈ Submodule.span ℝ (SiegelGeometry.real_matrix_of_int '' Z) ∧ (∀ A ∈ Z, eval_ratio_field_descent A ≤ B ∧ PlaceSpecialization A ∧
    (∀ A' ∈ Z, A * A' = A' * A) ∧ ∀ x, aeval_eq_zero_iff_of_prime_relation l x = x → SiegelGeometry.real_matrix_of_int A * commute_or_bounded_common_multiple D r x = commute_or_bounded_common_multiple D r x * SiegelGeometry.real_matrix_of_int A) ∧
      ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), τ y ∈ exi_130 g ∧ complex_of_rooted_direction_system (τ y) = (2 : ℝ) • commute_or_bounded_common_multiple D r y + ζ
  fraction_field_evaluation : ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), ∀ v, aeval_eq_zero_iff_of_prime_relation l v = v → (v ∈ D.pp y → (commute_or_bounded_common_multiple D r v ^ 2).trace = q * quadratic_forms_eq_sum_embeddings D y v) ∧
    (ad D.L ℝ y *ᵥ v = 0 → -(commute_or_bounded_common_multiple D r v ^ 2).trace ≤ B * quadratic_forms_eq_sum_embeddings D y v)
structure EvenAutomorphicFunctionConditions (p b : ℕ) (𝒥 : complex_coordinate_condition D.n ℝ → ℂ) : Prop where
  integral_of_derivation_valuation_bounds : D.DifferentiablePointGerm 𝒥 ∧ ∀ i j, ∃ f, D.DifferentiablePointGerm f ∧ ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), τ y i j = f y
  isi_100 : ∃ C > 0, ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), ‖𝒥 y‖ ^ 2 * sum_100 D y ^ p = C * ((τ y).map im).det ^ b
  eqv : ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ δ : SiegelGeometry.GermExpressionBound g, SiegelGeometry.congruent_at_prime 3 δ.1 1 → pairing_condition_of_abs_det_le γ * l = l * pairing_condition_of_abs_det_le γ → (∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), τ (arithmeticAction_1 γ y) = SiegelGeometry.arithmeticAction_1 δ.1 (τ y)) →
    ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), 𝒥 (arithmeticAction_1 γ y) * (SiegelGeometry.den δ.1 (τ y)).det ^ b = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ p * 𝒥 y
def exists_integral_regular_representation (B₀ : DifferentialGeneratingSystem D.L D.y₀) (y : complex_coordinate_condition D.n ℝ) (S : Matrix (Fin D.n) (Fin (differential_anticommutes_with_action D)) ℤ) : ℂ :=
  Matrix.det ((S.map (Int.cast : ℤ → ℂ))ᵀ * scaled_mul_mem_filtration D.L ℂ * RationalBoxApproximation.projection_inverse_identities D B₀ y :)
def zero_free_polydisc_iff_ring_bifiltration (σ : WittCoordinateLift g) (S : Matrix (power_series_order_ideal g) (Fin g) ℤ) : ℂ := Matrix.det (derivation_to_triples σ * S.map (Int.cast : ℤ → ℂ) :)
def differential_growth_estimate (B₀ : DifferentialGeneratingSystem D.L D.y₀) (p b : ℕ) (𝒥 : complex_coordinate_condition D.n ℝ → ℂ) (y : complex_coordinate_condition D.n ℝ) (T : ℕ) (B : ℝ) : Prop := bounded_complex_family B (Sum.elim
  (fun S : {S : Matrix (Fin D.n) (Fin (differential_anticommutes_with_action D)) ℤ // ∀ j, quadratic_forms_eq_sum_embeddings D y (projective_line_zero_count (Sᵀ j)) ≤ T} => 𝒥 y * exists_integral_regular_representation D B₀ y S ^ p)
  fun S : {S : Matrix (power_series_order_ideal g) (Fin g) ℤ // ∀ j, |(fun i => (S i j : ℝ)) ⬝ᵥ (J (Fin g) ℝ * complex_of_rooted_direction_system (τ y)) *ᵥ fun i => (S i j : ℝ)| ≤ T} =>
    zero_free_polydisc_iff_ring_bifiltration (τ y) S ^ b)
def FilteredValuationUnit (Γ : ℕ → Subgroup (matrix_transformation_group D.n)) (A : Set (complex_coordinate_condition D.n ℝ)) (d : ℕ) : Prop := 0 < d ∧ ∀ N, 0 < N → 3 ∣ N → ∀ x ∈ A, ∀ x' ∈ A,
  ∀ δ : SiegelGeometry.GermExpressionBound g, SiegelGeometry.congruent_at_prime (d * N) δ.1 1 → τ x' = SiegelGeometry.arithmeticAction_1 δ.1 (τ x) → ∃ γ ∈ Γ N, pairing_condition_of_abs_det_le γ * l = l * pairing_condition_of_abs_det_le γ ∧ arithmeticAction_1 γ '' A = A ∧
    arithmeticAction_1 γ x = x' ∧ ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), τ (arithmeticAction_1 γ y) = SiegelGeometry.arithmeticAction_1 δ.1 (τ y)
def valuation_bound_weighted_family (M b : ℕ) (𝒥 : complex_coordinate_condition D.n ℝ → ℂ) (y : complex_coordinate_condition D.n ℝ) (i : SiegelGeometry.FiniteRelationWitnesses g M) : ℂ := 𝒥 y * number_field_evaluation_estimate M (τ y) i ^ (2 * b)
end
def analytic_polynomial_bound_3 (g M b : ℕ) : Prop := ∀ (δ : SiegelGeometry.GermExpressionBound g) (s : ℂ), ∀ τ ∈ exi_130 g, δ ∈ SiegelGeometry.trace_span_of_paired_scalars g M → number_field_evaluation_estimate M (SiegelGeometry.arithmeticAction_1 δ.1 τ) = s • number_field_evaluation_estimate M τ →
  s ^ (2 * b) = (SiegelGeometry.den δ.1 τ).det ^ b
def uniform_analytic_principle (P : ℕ → ℚ → ∀ (D : IsHypersurfacePresentation) {g : ℕ}, transform_compatible D.n ℚ → (Fin D.n → upper_half_plane_relation g ℚ) → (complex_coordinate_condition D.n ℝ → WittCoordinateLift g) → ℕ → Prop) : Prop :=
  ∀ n g q, ∃ c : ℕ, ∀ (D : IsHypersurfacePresentation) l r τ B, D.n ≤ n → valuative_differential_condition D → |(scaled_mul_mem_filtration D.L ℤ).det| ≤ (B : ℕ) → IterateGrowthBounds (g := g) D l r τ B q → P c q D l r τ B

def field_polynomial_compatibility_1 : Prop := ∀ g, ThresholdIndexedPath fun M => (∃ b > 0, analytic_polynomial_bound_3 g M b) ∧ ∀ δ : SiegelGeometry.GermExpressionBound g, SiegelGeometry.congruent_at_prime (2 * M ^ 2) δ.1 1 → δ ∈ SiegelGeometry.trace_span_of_paired_scalars g M
def analytic_extension_hypothesis_3 : Prop := ∀ g, ThresholdIndexedPath fun M => ∃ c : ℕ, ∀ N : ℕ, 0 < N → ∀ α ∈ symplecticGroup (Fin g) ℚ, (∀ i j, (α i j).den ∣ N) →
  ∃ (A : Matrix (SiegelGeometry.FiniteRelationWitnesses g M) (SiegelGeometry.FiniteRelationWitnesses g (M * N ^ c)) ℂ) (d : ℂ), d ≠ 0 ∧ BoundedAlgebraicInteger ((N + 2) ^ c) d ∧ (∀ i j, BoundedAlgebraicInteger ((N + 2) ^ c) (A i j)) ∧
    ∀ τ ∈ exi_130 g, ∀ i, d * number_field_evaluation_estimate M (SiegelGeometry.upper_half_plane_action α τ) i ^ 2 =
      ((com_124 α).toBlocks₂₁ * τ + (com_124 α).toBlocks₂₂).det * (A *ᵥ number_field_evaluation_estimate (M * N ^ c) τ) i ^ 2
def analytic_growth_hypothesis_2 : Prop := ∀ g, ThresholdIndexedPath fun M => ∃ c : ℕ, ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧ BoundedAlgebraicInteger ((N + 2) ^ c) d ∧
  ∀ i, BoundedArithmeticTheta (exi_130 g) ((N + 2) ^ c) 1 (fun τ => d * number_field_evaluation_estimate (M * N) τ i) (number_field_evaluation_estimate M)
def analytic_polynomial_condition_118 : Prop := SiegelGeometry.absolute_value_hypothesis → analytic_extension_hypothesis_3 → analytic_growth_hypothesis_2 → polynomial_group_condition
def square_corner_polynomial_hypothesis : Prop := ∀ g, ThresholdIndexedPath fun M => ∃ c : ℕ, ∀ τ ∈ exi_130 g, ∀ τ' ∈ exi_130 g, ∀ φ (N : ℕ) (B : ℝ) (Λ : WittCoordinateLift g), 0 ≤ B → level_period_relation N τ τ' φ →
  derivation_to_triples τ' * com_124 φ = Λ * derivation_to_triples τ → bounded_complex_family B (number_field_evaluation_estimate M τ) →
    bounded_complex_family ((B + N + 2) ^ c) (Sum.elim (fun i => number_field_evaluation_estimate M τ i ^ 2) fun i => Λ.det * number_field_evaluation_estimate M τ' i ^ 2)
def polynomial_hypothesis_of_group_and_derivative : Prop := polynomial_group_condition → bounded_symmetric_polynomial_square_root → square_corner_polynomial_hypothesis
def substitution_intermediate_valuation_condition : Prop := ∀ m, ∃ c : ℕ, ∀ (ψ e : transform_compatible m ℚ) g B, ψᵀ = -ψ → ψ.det ≠ 0 → rational_matrix_bound_2 B ψ → rational_matrix_bound_2 B ψ⁻¹ → rational_matrix_bound_2 B e → e * e = e →
  eᵀ * ψ = ψ * e → e.rank = 2 * g → ∃ (σ : Matrix (power_series_order_ideal g) (Fin m) ℚ) (σ' : Matrix (Fin m) (power_series_order_ideal g) ℚ), σ * σ' = 1 ∧ σ' * σ = e ∧
    σ'ᵀ * ψ * σ' = J (Fin g) ℚ ∧ auxiliary_matrix_minor ((B + 2) ^ c) σ ∧ auxiliary_matrix_minor ((B + 2) ^ c) σ'
def analytic_polynomial_condition_4 : Prop := ∀ m, ∃ c : ℕ, ∀ (Q A : transform_compatible m ℝ) (U : Set (transform_compatible m ℤ)) (B : ℕ), Q.PosDef → A ^ 3 = -A →
  A ∈ Submodule.span ℝ (SiegelGeometry.real_matrix_of_int '' U) → (∀ u ∈ U, (∀ i j, |u i j| ≤ B) ∧ (∀ u' ∈ U, u * u' = u' * u) ∧
    (SiegelGeometry.real_matrix_of_int u)ᵀ * Q = -(Q * SiegelGeometry.real_matrix_of_int u)) → ∃ d : ℕ, 0 < d ∧ d ≤ (B + 2) ^ c ∧ ∀ i j, BoundedAlgebraicInteger (c * Real.log (B + 2)) (d * (I * A i j)) ∧
      ∀ σ : ℂ ≃+* ℂ, (σ (I * A i j)).re = 0

def polynomial_analyticity_condition : Prop := uniform_analytic_principle fun c _ D g l r τ B => (∀ i j, ∃ f, D.DifferentiablePointGerm f ∧ ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), τ y i j = f y) ∧
  Set.InjOn τ (ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) ∧ ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), (∀ x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), ∃ Λ : WittCoordinateLift g, Λ.det ≠ 0 ∧
    derivation_to_triples (τ x) * (1 + ∑ k, D.co y x k • com_124 (r k)) = Λ * derivation_to_triples (τ y)) ∧ ∀ Z, WronskianValuationBounds D Z y → (∃ δ : SiegelGeometry.GermExpressionBound g, ∀ i j,
      |complex_of_rooted_direction_system (SiegelGeometry.arithmeticAction_1 δ.1 (τ y)) i j| ≤ (B + Z + 2) ^ c) ∧ (GermExpressionBound D Z y → ∃ U : Set (upper_half_plane_relation g ℤ), complex_of_rooted_direction_system (τ y) ∈ Submodule.span ℝ (SiegelGeometry.real_matrix_of_int '' U) ∧
        ∀ A ∈ U, PlaceSpecialization A ∧ eval_ratio_field_descent A ≤ (B + Z + 2) ^ c ∧ ∀ A' ∈ U, A * A' = A' * A)
def analytic_polynomial_condition_128 : Prop := SiegelGeometry.valuation_reduction_principle → finite_fiber_closure → adjoint_differential_measure_condition → power_series_evaluation_valuation_condition → polynomial_analyticity_condition
def valuative_descent_condition : Prop := ∀ n g q, ∃ p b : ℕ, 0 < p ∧ 0 < b ∧ ∀ (D : IsHypersurfacePresentation) l r τ B, D.n ≤ n → valuative_differential_condition D → IterateGrowthBounds (g := g) D l r τ B q →
  ∃ 𝒥, D.DifferentiablePointGerm 𝒥 ∧ ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), ‖𝒥 y‖ ^ 2 * sum_100 D y ^ p = ((τ y).map im).det ^ b
def analytic_growth_hypothesis_1 : Prop := ∀ p b, uniform_analytic_principle fun c _ D _ l _ τ B => ∀ 𝒥 B₀, IntegralDifferentialBasis D.L D.y₀ D.y₀ B₀ → EvenAutomorphicFunctionConditions D l τ p b 𝒥 → ∃ s : ℂ, s ≠ 0 ∧
  ∀ T y, aeval_eq_zero_iff_of_prime_relation l y = y → GermExpressionBound D T y → ∀ T' ≥ (B + T + 2) ^ c, differential_growth_estimate D τ B₀ p b (fun x => s * 𝒥 x) y T' ((T' + 2) ^ c)
def analytic_polynomial_bound_16 : Prop := finite_fiber_closure → adjoint_differential_measure_condition → power_series_evaluation_valuation_condition → wronskian_bounded_approximation → differential_valuation_condition_5 → analytic_polynomial_condition_4 → polynomial_analyticity_condition → analytic_growth_hypothesis_1
def signed_level_equivariance : Prop := uniform_analytic_principle fun c _ D g l _ τ B => l = 1 → ∀ N : ℕ, 0 < N → ∃ Γ, Sig_100 D Γ ((B + N + 2) ^ c) ∧ ∀ γ ∈ Γ, ∃ δ : SiegelGeometry.GermExpressionBound g,
  SiegelGeometry.congruent_at_prime N δ.1 1 ∧ ∀ y ∈ D.X, τ (arithmeticAction_1 γ y) = SiegelGeometry.arithmeticAction_1 δ.1 (τ y)
def analytic_polynomial_bound_26 : Prop := finite_fiber_closure → adjoint_differential_measure_condition → wronskian_bounded_approximation → polynomial_analyticity_condition → signed_level_equivariance
def theta_stabilizer_action_norm_bound : Prop := ∀ g, ThresholdIndexedPath fun M => ∀ (D : IsHypersurfacePresentation) r τ B q p b 𝒥, valuative_differential_condition D → IterateGrowthBounds (g := g) D 1 r τ B q → EvenAutomorphicFunctionConditions D 1 τ p b 𝒥 →
  (∀ N : ℕ, 0 < N → ∀ P : MvPolynomial _ ℂ, P.IsHomogeneous (2 * b) → (fun y => 𝒥 y * eval (number_field_evaluation_estimate (M * N) (τ y)) P) ∈ D.affine_pullback_mem) ∧
    ∀ Γ Y k f, Sig_100 D Γ Y → FilteredRationalSection D Γ 1 (p * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖valuation_bound_weighted_family D τ M b 𝒥 y‖ ^ k
def even_theta_compatibility_of_general_position : Prop := SiegelGeometry.absolute_value_hypothesis → SiegelGeometry.valuation_reduction_principle → analytic_derivative_condition_22 → analytic_differential_hypothesis_5 → graded_vanishing_filtration_bound_2 → polynomial_analyticity_condition → theta_stabilizer_action_norm_bound

def analytic_charts_on_homogeneous_zero_locus {A κ : Type} [Fintype κ] (X : Set A) (z : A → κ → ℂ) (e : ℕ) : Prop := ∀ y ∈ X, ∃ Φ : (Fin (e + 1) → ℂ) → κ → ℂ,
  AnalyticAt ℂ Φ 0 ∧ Φ 0 = z y ∧ z y ≠ 0 ∧ Function.Injective (fderiv ℂ Φ 0) ∧ Filter.map Φ (nhds 0) = nhdsWithin (z y)
    {x | ∀ j (P : MvPolynomial κ ℂ), P.IsHomogeneous j → (∀ y ∈ X, eval (z y) P = 0) → eval x P = 0}
def kronecker_local_valuation_condition : Prop := ∀ e, ∃ c : ℕ, ∀ (A κ : Type) [Fintype κ] (X : Set A) (z : A → κ → ℂ) (Δ : ℕ) (B : ℝ), 0 ≤ B →
  WeightedIrreducibilityBounds X (fun _ => 1) z e Δ ((Δ + 2) ^ c) B → analytic_charts_on_homogeneous_zero_locus X z e → ∃ (δ m : ℕ) (𝒟 : Fin m → MvPolynomial κ ℂ), δ + m ≤ (Δ + 2) ^ c ∧
    (∀ y ∈ X, ∃ j, eval (z y) (𝒟 j) ≠ 0) ∧ ∀ j, (𝒟 j).IsHomogeneous δ ∧ (∀ μ, BoundedAlgebraicInteger ((Δ + Fintype.card κ + B + 2) ^ c) ((𝒟 j).coeff μ)) ∧
      ∀ k f i (P Q : MvPolynomial κ ℂ), Int X Set.univ k f z → P.IsHomogeneous (i + k) → Q.IsHomogeneous i → (∃ y ∈ X, eval (z y) Q ≠ 0) →
        (∀ y ∈ X, f y * eval (z y) Q = eval (z y) P) → ∃ R : MvPolynomial κ ℂ, R.IsHomogeneous (δ + k) ∧
          ∀ y ∈ X, eval (z y) Q ≠ 0 → f y * eval (z y) (𝒟 j) = eval (z y) R
def analytic_polynomial_extension_7 : Prop := galois_label_integrality_condition → siegel_family_number_field_valuation_condition → kronecker_local_valuation_condition
def finite_comparison_of_smooth_adjoin : Prop := ∀ g, ThresholdIndexedPath fun M => ∀ (D : IsHypersurfacePresentation) r τ B q p b 𝒥 Γ Y d, valuative_differential_condition D → IterateGrowthBounds (g := g) D 1 r τ B q → EvenAutomorphicFunctionConditions D 1 τ p b 𝒥 →
  analytic_polynomial_bound_3 g M b → Sig_100 D Γ Y → FilteredValuationUnit D 1 τ (fun _ => Γ) D.X d → let z := fun y => number_field_evaluation_estimate (M * (3 * d)) (τ y)
  analytic_charts_on_homogeneous_zero_locus D.X z (differential_anticommutes_with_action D) ∧ ∀ k f, FilteredRationalSection D Γ 1 (p * k) f → Int D.X Set.univ (2 * b * k) (fun y => f y / 𝒥 y ^ k) z ∧ ∃ (i : ℕ) (P Q : MvPolynomial _ ℂ),
    P.IsHomogeneous (i + 2 * b * k) ∧ Q.IsHomogeneous i ∧ (∃ y ∈ D.X, eval (z y) Q ≠ 0) ∧
      ∀ y ∈ D.X, f y / 𝒥 y ^ k * eval (z y) Q = eval (z y) P
def analytic_polynomial_vanishing_1 : Prop := SiegelGeometry.absolute_value_hypothesis → field_polynomial_compatibility_1 → SiegelGeometry.alg_of_size_of_invariant_siegel_quot → SiegelGeometry.mv_polynomial_elimination_property → polynomial_analyticity_condition → signed_level_equivariance → theta_stabilizer_action_norm_bound → eventually_subset_of_iterate_locus_closure → finite_comparison_of_smooth_adjoin
section
variable {g : ℕ} (D : IsHypersurfacePresentation) (τ : complex_coordinate_condition D.n ℝ → WittCoordinateLift g) (M p b : ℕ) (𝒥 : complex_coordinate_condition D.n ℝ → ℂ) (Γ : Subgroup (matrix_transformation_group D.n)) (B c : ℕ)
def EmbeddingParameters : Prop := ∀ γ ∈ Γ, ∀ T y, GermExpressionBound D T y →
  bounded_complex_family ((B + T + 2) ^ c) (Sum.elim (valuation_bound_weighted_family D τ M b 𝒥 (arithmeticAction_1 γ y)) (D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ p • valuation_bound_weighted_family D τ M b 𝒥 y))
def GaloisRigidEquations (l : transform_compatible D.n ℚ) (k : ℕ) : Prop := ∃ m ≤ (B + k + 2) ^ c, ∃ φ : complex_coordinate_condition D.n ℝ → Fin m → ℂ,
  Span D (ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) (FilteredRationalSection D Γ l (p * k)) φ ∧ ∀ T y, aeval_eq_zero_iff_of_prime_relation l y = y → GermExpressionBound D T y →
    bounded_complex_family ((B + T + k + 2) ^ c) (Sum.elim (fun i => valuation_bound_weighted_family D τ M b 𝒥 y i ^ k) (φ y))
end
def intermediate_field_valuation_extension_condition_2 : Prop := ∀ g, ThresholdIndexedPath fun M => ∀ D₀ n q p b c₁, valuative_differential_condition D₀ → ContainsSpecialLinear_1 D₀ → 0 < b → analytic_polynomial_bound_3 g M b → ∃ c : ℕ, ∀ D ι r τ B 𝒥 Γ d k,
  valuative_differential_condition D → D.n ≤ n → bounded_presentation_embedding D₀ D ι B B → IterateGrowthBounds (g := g) D 1 r τ B q → EvenAutomorphicFunctionConditions D 1 τ p b 𝒥 → Sig_100 D Γ B → d ≤ B →
  FilteredValuationUnit D 1 τ (fun _ => Γ) D.X d → EmbeddingParameters D τ M p b 𝒥 Γ B c₁ → GaloisRigidEquations D τ M p b 𝒥 Γ B c 1 k
def analytic_polynomial_reduction : Prop := SiegelGeometry.absolute_value_hypothesis → field_polynomial_compatibility_1 → polynomial_group_condition → polynomial_system_condition_28 → polynomial_analyticity_condition → signed_level_equivariance → theta_stabilizer_action_norm_bound → finite_comparison_of_smooth_adjoin → kronecker_local_valuation_condition → continuous_differential_condition_4 → valuation_regularity_condition → differential_valuation_condition_4 → galois_label_integrality_condition → intermediate_field_valuation_extension_condition_2
def iterate_growth_polynomial_condition : Prop := ∀ g, ThresholdIndexedPath fun M => ∀ q p b c₁, 0 < b → analytic_polynomial_bound_3 g M b → local_section_map_property fun c D B _ t => ∀ r τ 𝒥 Γ k,
  IterateGrowthBounds (g := g) D 1 r τ B q → EvenAutomorphicFunctionConditions D 1 τ p b 𝒥 → Sig_100 D Γ B → EmbeddingParameters D τ M p b 𝒥 Γ B c₁ →
  (∀ i B' l, AffineLieMorphism D B' (t i) l → GaloisRigidEquations D τ M p b 𝒥 Γ (B + B') c₁ l k) → GaloisRigidEquations D τ M p b 𝒥 Γ B c 1 k

end finite_scale_index.polynomial_differentiation_condition_1

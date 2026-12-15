import P.ExistsUniformResidueBound_M76108
import P.AlgebraicIndependentOfAdjoinEqTop_M39408
import P.DerivationFinsetProd_M31363

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.weighted_residue_bound
open Matrix Complex MeasureTheory Metric finite_scale_index finite_scale_index.polynomial_differentiation_condition_1
open W (isi_100 bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation WronskianValuationBounds ThetaLevelHypotheses BoundedCentralizerWitness theta_relation_ideal_1 valuative_differential_condition bounded_presentation_embedding determinant_product_equations matrix_sequence_congruence differential_anticommutes_with_action)
open analytic_on_complex_ball (sum_100)
open is_adjoint_weight_basis (Lift)

def X (k : ℕ) (R : ℝ) : ℝ := Real.exp^[k] R
def NilpotentPeriodMap (c : ℕ) (D : IsHypersurfacePresentation) : Prop := ∀ x ∈ D.X, ∀ y ∈ D.X, 0 < lie_representation_of_adjoint_generation D x y ∧ lie_representation_of_adjoint_generation D x y * (1 + deriv_div_sub_of_eigenvectors D y x / c) ≤ 1 ∧
  1 ≤ lie_representation_of_adjoint_generation D x y * (1 + deriv_div_sub_of_eigenvectors D y x) ^ c ∧ (∀ v, quadratic_forms_eq_sum_embeddings D x v ≤ (1 + √(deriv_div_sub_of_eigenvectors D y x)) ^ c * quadratic_forms_eq_sum_embeddings D y v) ∧
  (∀ T : ℝ, (∀ v, quadratic_forms_eq_sum_embeddings D x v ≤ T * quadratic_forms_eq_sum_embeddings D y v) → 0 ≤ T → deriv_div_sub_of_eigenvectors D y x ≤ c * (1 + T)) ∧
  ‖star (D.co y x) ⬝ᵥ (D.exists_exponential_summability y).map ofReal *ᵥ D.co y x‖ ≤ c * min 1 (deriv_div_sub_of_eigenvectors D y x) ∧ quadratic_forms_eq_sum_embeddings D y y ≤ c ∧
  ∀ v w, quadratic_forms_eq_sum_embeddings D y (ad D.L ℝ v *ᵥ w) ≤ quadratic_forms_eq_sum_embeddings D y v * quadratic_forms_eq_sum_embeddings D y w ∧ (v ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ w) ^ 2 ≤ quadratic_forms_eq_sum_embeddings D y v * quadratic_forms_eq_sum_embeddings D y w
def hypersurface_complexity_bound_1 (c : ℕ) (D : IsHypersurfacePresentation) : Prop := ∀ t y, PositiveTraceInvolution D t y → ∃ d ≤ differential_anticommutes_with_action D, (t = 1 → d = differential_anticommutes_with_action D) ∧ ∃ β χ, ScaledLaurentMonomialData c D t y (d := d) β χ
theorem count_eq_sum_card : finite_fiber_closure = homogeneous_point_criterion_1 NilpotentPeriodMap := rfl
theorem valuation_extension_eq_homogeneous_criterion : scale_dominance_valuation_extension = homogeneous_point_criterion_1 hypersurface_complexity_bound_1 := rfl
def UnitRatioConditions (R n : ℕ) : Prop := 8192 ≤ R ∧ n ≤ R ∧ ∃ c ≤ R, ∃ c' ≤ R, 0 < c ∧ ∀ D : IsHypersurfacePresentation, D.n ≤ n → NilpotentPeriodMap c D ∧ hypersurface_complexity_bound_1 c' D
def ideal_variable_locus : Prop := ∀ n R, 8192 * (n + 1) ^ 2 ≤ R → UnitRatioConditions R n
def polynomial_coefficient_condition_5 : Prop := ∀ (e : ℕ) (δ : ℝ) (Ψ : (Fin e → ℂ) → ℂ), (∀ x, ‖Ψ x‖ ≤ 1) → (∀ x ∈ ball 0 2, ∀ j, ∃ φ : ℂ → ℂ,
  DifferentiableOn ℂ φ (ball 0 2) ∧ ∀ s ∈ ball (0 : ℂ) 2, ‖Ψ (Function.update x j s) - φ s‖ ≤ δ) → 0 < δ →
    ∃ Φ, DifferentiableOn ℂ Φ (ball 0 1) ∧ ∀ x ∈ ball 0 1, ‖Ψ x - Φ x‖ ≤ 3 ^ (e + 1) * δ
def NumberFieldGenerationBounds {n : ℕ} (Q A : transform_compatible n ℝ) (r : ℝ) : Prop := ∀ v, (A *ᵥ v) ⬝ᵥ Q *ᵥ A *ᵥ v ≤ r ^ 2 * (v ⬝ᵥ Q *ᵥ v)
def absolute_value_bound_statement : Prop := ∀ n (Q : transform_compatible n ℝ) (K : Set (transform_compatible n ℝ)) (ρ ε : ℝ) (v : transform_compatible n ℝ → ℂ), Q.PosDef → IsPreconnected K → (∀ p ∈ K, NumberFieldGenerationBounds Q p 1) →
  0 < ρ → ρ ≤ 1 → (∀ p ∈ K, ∀ q ∈ K, NumberFieldGenerationBounds Q (p - q) ρ → ‖v p - v q‖ ≤ ε) → ∀ p ∈ K, ∀ q ∈ K, ‖v p - v q‖ ≤ (4 * (n + 1) / ρ) ^ (n ^ 2 + 1) * ε
def field_integral_degree_bound_condition : Prop := ∀ (D : IsHypersurfacePresentation) ν (R : ℕ), lie_word_measure_condition D ν → UnitRatioConditions R D.n → ∀ k : ℕ, X 2 R ≤ k →
  let w := fun g : Mie_100 D.n => sum_100 D (of g *ᵥ D.y₀) ^ k
  Integrable (fun g => √(w g)) ν ∧ 0 < ∫ g, w g ∂ν ∧ ∫ g, √(w g) ∂ν ≤ X 2 R * ∫ g, w g ∂ν ∧ ∀ ρ : ℝ, 1 ≤ ρ →
    ∫ g in {g | ρ ≤ k * deriv_div_sub_of_eigenvectors D D.y₀ (of g *ᵥ D.y₀)}, √(w g) ∂ν ≤ X 2 R / ρ * ∫ g, w g ∂ν
def fin_100 {n : ℕ} {K : Type} [CommRing K] (R : ℕ) (T : transform_compatible n K) : Prop :=
  ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ R ∧ (∀ i, |P.coeff i| ≤ R) ∧ Polynomial.aeval T P = 0
def com_125 : Prop := ∀ (D : IsHypersurfacePresentation) y (t : Fin 2 → transform_compatible D.n ℝ) (η : ℝ) (R c : ℕ), UnitRatioConditions R D.n → (∀ i, PositiveTraceInvolution D (t i) y) →
  (∀ v ∈ D.pp y, (∀ i, t i *ᵥ v = -v) → v = 0) → fin_100 R (1 + t 0 + (1 + t 1)) → 1 ≤ R * η → X 6 R ≤ c → is_adjoint_weight_basis.Std.right_index_finset c η D y t
def induction_bound_of_local_valuations : Prop := analytic_on_complex_ball.smooth_continuity_condition_2 → holds_after_finite_extension.differential_continuity_condition_36 → monomial_parameter_count_condition → zilber_pink_height_conjecture → prime_power_residue_ring → analytic_parameter_condition_1 → polynomial_coefficient_condition_5 → absolute_value_bound_statement → field_integral_degree_bound_condition → com_125
def differential_measure_condition_11 : Prop := ∀ n R (T : transform_compatible n ℚ), ContainsSpecialLinear_1 R → n ≤ R → (∀ i j, (T i j).den ≤ R ∧ |(T i j).num| ≤ R) → fin_100 (A 1 R) T
def valued_extension_condition_7 : Prop := ∀ D₀ D ι N Y R (s : transform_compatible _ ℚ) (T : transform_compatible _ ℚ), bounded_presentation_embedding D₀ D ι N Y → T * ι = ι * s → (∀ ω ∈ matrix_sequence_congruence D, ω * T = T * ω) → fin_100 R s →
  fin_100 R (bifiltration_and_deriv_compatibility_of_over T)

section
variable (b : ℝ) (D : IsHypersurfacePresentation) (y : complex_coordinate_condition D.n ℝ) (t P : transform_compatible D.n ℝ)
def polynomial_level_ideal : Prop := ∀ W : Submodule ℝ (complex_coordinate_condition D.n ℝ), W ≠ ⊥ → (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ x = 0) →
  ∃ v ∈ D.pp y, t *ᵥ v = v ∧ quadratic_forms_eq_sum_embeddings D y v ≤ 1 ∧ ∃ x ∈ W, quadratic_forms_eq_sum_embeddings D y x ≤ 1 ∧ ∀ z ∈ W, 1 ≤ b * quadratic_forms_eq_sum_embeddings D y (ad D.L ℝ v *ᵥ x - z)
def OrthogonalIdempotentDecomposition : Prop := P ≠ 0 ∧ P * P = P ∧ ∀ x, P * ad D.L ℝ x = ad D.L ℝ x * P
end
def EvenHeightInequalities (R : ℕ) (D : IsHypersurfacePresentation) : Prop := D.n ≤ R ∧ ∀ i j k, |ad D.L ℤ (Pi.single i 1) j k| ≤ R
def bounded_idempotent_decomposition_exists (F : ℕ → ℕ) : Prop := ∀ (D : IsHypersurfacePresentation) y t P R, ContainsSpecialLinear_1 R → EvenHeightInequalities R D → dependent_automorphy_entries ℝ R y → dependent_automorphy_entries ℝ R t → y ∈ D.X → OrthogonalIdempotentDecomposition D P →
  (∀ W : Submodule ℝ (complex_coordinate_condition D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ x = 0 ∧ ∀ v ∈ D.pp y, t *ᵥ v = v → ad D.L ℝ v *ᵥ x ∈ W) →
    W = ⊥) → ∃ P', OrthogonalIdempotentDecomposition D P' ∧ polynomial_level_ideal (F R) D y t P'
def subfield_generation_condition : Prop := ∀ D₀ D ι N Y b y (s : transform_compatible _ ℚ) (t : transform_compatible _ ℚ) P, valuative_differential_condition D₀ → valuative_differential_condition D → bounded_presentation_embedding D₀ D ι N Y → y ∈ D₀.X → t * ι = ι * s →
  (∀ ω ∈ matrix_sequence_congruence D₀, ω * s = s * ω) → (∀ ω ∈ matrix_sequence_congruence D, ω * t = t * ω) → OrthogonalIdempotentDecomposition D₀ P → polynomial_level_ideal b D₀ y (bifiltration_and_deriv_compatibility_of_over s) P →
    ∃ P', OrthogonalIdempotentDecomposition D P' ∧ polynomial_level_ideal b D (aeval_eq_zero_iff_of_prime_relation ι y) (bifiltration_and_deriv_compatibility_of_over t) P'
def quadratic_form_product_lower_bound : Prop := ∀ n j (Q S : transform_compatible n ℝ) (B : Matrix (Fin n) (Fin j) ℝ) (T δ : ℝ) (u : complex_coordinate_condition j ℝ), Q.PosDef → (Q * S).PosDef → B.rank = j →
  0 < T → (T • Q - Q * S).PosSemidef → (B *ᵥ u) ⬝ᵥ Q *ᵥ B *ᵥ u ≤ 1 → 0 ≤ δ →
  (∀ z, T ^ 2 * δ ≤ (S *ᵥ B *ᵥ u - B *ᵥ z) ⬝ᵥ Q *ᵥ (S *ᵥ B *ᵥ u - B *ᵥ z)) → (1 + δ) * g_of_lefschetz_and_symmetric_operators Q B ^ 2 ≤ g_of_lefschetz_and_symmetric_operators (Q * S) B * g_of_lefschetz_and_symmetric_operators (Q * S⁻¹) B
def iterate_continuity_condition : Prop := ∀ (D : IsHypersurfacePresentation) (t P : transform_compatible D.n ℝ) (R c : ℕ) d β χ, UnitRatioConditions R D.n → PositiveTraceInvolution D t D.y₀ → OrthogonalIdempotentDecomposition D P → polynomial_level_ideal R D D.y₀ t P → c ≤ R → d ≤ R →
  ScaledLaurentMonomialData c D t D.y₀ (d := d) β χ → ∃ r s η : ℝ, 0 < r ∧ r < 1 ∧ 1 ≤ X 2 R * s ∧ s ≤ 1 ∧ 1 ≤ X 2 R * η ∧ η ≤ 1 ∧ ∀ ζ : ℂ, ‖ζ‖ = r →
    ∀ j (B : Matrix (Fin D.n) (Fin j) ℝ), B.rank = j → Bᵀ * scaled_mul_mem_filtration D.L ℝ * B = 0 → (∃ A : transform_compatible j ℝ, P * B = B * A) → P * B ≠ 0 →
      0 < d ∧ ∑ p : Fin d × Fin 4, g_of_lefschetz_and_symmetric_operators (D.exists_exponential_summability (χ (Pi.single p.1 (I ^ p.2.1 * ζ)))) B ^ (-s : ℝ) ≤
        (1 - η) * (4 * d) * g_of_lefschetz_and_symmetric_operators (D.exists_exponential_summability D.y₀) B ^ (-s : ℝ)
def analytic_continuity_of_continuation_and_residues : Prop := adjoint_span_continuation_condition → quadratic_form_product_lower_bound → iterate_continuity_condition
def preserves_invariant_tensors (c : ℝ) (n : ℕ) : Prop := 1 ≤ c ∧ ∀ Q : transform_compatible n ℝ, Q.PosDef → ∃ (P : matrix_transformation_group n) (χ : Fin n → ℝ), Monotone χ ∧
  SiegelGeometry.DifferentialHeightData c⁻¹ ((SiegelGeometry.real_matrix_of_int P.1)ᵀ * Q * SiegelGeometry.real_matrix_of_int P.1) χ ∧ ∀ j (h : j ≤ n), ∏ i, χ (Fin.castLE h i) ≤ c * scaled_observable_preserves_invariant_tensors Q j ∧
    scaled_observable_preserves_invariant_tensors Q j ≤ c * ∏ i, χ (Fin.castLE h i) ∧ ∀ (T : ℝ) (Q' : transform_compatible n ℝ), Q'.PosDef → (T • Q - Q').PosSemidef → scaled_observable_preserves_invariant_tensors Q' j ≤ T ^ j * scaled_observable_preserves_invariant_tensors Q j ∧
      ((T • Q' - Q).PosSemidef → (∀ i i' : Fin n, i.1 < j → j ≤ i'.1 → c * T ^ (2 * n) * χ i ≤ χ i') →
        scaled_observable_preserves_invariant_tensors Q' j = g_of_lefschetz_and_symmetric_operators Q' ((SiegelGeometry.real_matrix_of_int P.1).submatrix id (Fin.castLE h)))
def FiniteReductionBounds (c : ℕ) (D : IsHypersurfacePresentation) (Y : ℕ) : Prop := IsField (Algebra.adjoin ℚ (matrix_sequence_congruence D)) ∧ ∃ S : Set (transform_compatible D.n ℤ),
  (Submodule.span ℚ (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le '' S) : Set (transform_compatible D.n ℚ)) = matrix_sequence_congruence D ∧ ∀ ω ∈ S, ∀ y ∈ D.X, ∀ v,
    quadratic_forms_eq_sum_embeddings D y (ω.map Int.cast *ᵥ v) ≤ (Y + 2) ^ c * quadratic_forms_eq_sum_embeddings D y v
theorem reduced_period_matrix_bounds_eq : ReducedPeriodMatrixBounds = ∀ n, ∃ c, preserves_invariant_tensors c n := rfl
theorem submodule_condition_eq_valuation_principle : measure_differentiability_condition = valuation_derivation_principle FiniteReductionBounds := rfl
def polynomial_witness_bound : Prop := ∀ (D : IsHypersurfacePresentation) y (l P : transform_compatible D.n ℝ) (R c c' Y Z k : ℕ) (m : ℝ) f, UnitRatioConditions R D.n → m ≤ R → preserves_invariant_tensors m D.n → c' ≤ R → FiniteReductionBounds c' D Y →
  valuative_differential_condition D → |(scaled_mul_mem_filtration D.L ℤ).det| ≤ Y → PositiveTraceInvolution D l y → OrthogonalIdempotentDecomposition D P → polynomial_level_ideal R D y l P → X 4 R ≤ c → 0 < k → D.DifferentiablePointGerm f →
  (∀ x ∈ ThetaLevelHypotheses D l, isi_100 D k f x ≤ 1) → ∀ x ∈ ThetaLevelHypotheses D l, WronskianValuationBounds D Z x →
    ∃ x' ∈ ThetaLevelHypotheses D l, WronskianValuationBounds D ((Y + 2) ^ c) x' ∧ isi_100 D k f x ≤ (Y + Z + 2) ^ (c * k) * isi_100 D k f x'
def measure_regularity_condition_2 : Prop := monomial_parameter_count_condition → zilber_pink_height_conjecture → prime_power_residue_ring → ReducedPeriodMatrixBounds → iterate_continuity_condition → polynomial_witness_bound
def differential_measure_condition_1 : Prop := ∀ (D : IsHypersurfacePresentation) b y t l P α, N.ProductFieldAutomorphism D α → l * α = α * t → OrthogonalIdempotentDecomposition D P → polynomial_level_ideal b D y t P →
  OrthogonalIdempotentDecomposition D (α * P * α⁻¹) ∧ polynomial_level_ideal b D (α *ᵥ y) l (α * P * α⁻¹)
def eventually_exists_paired_representation_at_point : Prop := ∀ (D : IsHypersurfacePresentation) y (g g' : transform_compatible D.n ℝ), y ∈ D.X → N.ProductFieldAutomorphism D g → gᵀ * D.exists_exponential_summability y = D.exists_exponential_summability y * g' → g * g' = g' * g →
  (∀ v, v ≠ 0 → 0 < v ⬝ᵥ D.exists_exponential_summability y *ᵥ g *ᵥ v) → g ∈ BoundedCentralizerWitness D
def differential_measure_bound_by_function (F : ℕ → ℕ) : Prop := ∀ (D : IsHypersurfacePresentation) m (ρ : Fin D.n → transform_compatible m ℚ) ψ a y z t e R, ContainsSpecialLinear_1 R → EvenHeightInequalities R D → m ≤ R → dependent_automorphy_entries ℝ R y →
  dependent_automorphy_entries ℝ R (fun i => bifiltration_and_deriv_compatibility_of_over (ρ i), bifiltration_and_deriv_compatibility_of_over ψ, bifiltration_and_deriv_compatibility_of_over a, fun i => bifiltration_and_deriv_compatibility_of_over (t i), fun i => bifiltration_and_deriv_compatibility_of_over (e i)) → ModularDivisibilityData ρ ψ a y z t e →
  ∃ p ∈ Algebra.adjoin ℝ {bifiltration_and_deriv_compatibility_of_over a}, p ≠ 0 ∧ p * p = p ∧ ∀ (g : Fin 2 → _) (A : Fin 2 → transform_compatible m ℝ), (∀ i, g i ∈ BoundedCentralizerWitness D ∧
    Lift ρ ψ a (g i) (A i) ∧ ∀ u, F R * quadratic_forms_eq_sum_embeddings D y ((g i * bifiltration_and_deriv_compatibility_of_over (t i) * (g i)⁻¹ - bifiltration_and_deriv_compatibility_of_over (t i)) *ᵥ u) ≤ quadratic_forms_eq_sum_embeddings D y u) →
    (A 0 * bifiltration_and_deriv_compatibility_of_over (e 0) * (A 0)⁻¹ * p).rank ≤ (A 1 * bifiltration_and_deriv_compatibility_of_over (e 1) * (A 1)⁻¹ * (A 0 * bifiltration_and_deriv_compatibility_of_over (e 0) * (A 0)⁻¹ * p)).rank + 2

end PolynomialMethods.weighted_residue_bound

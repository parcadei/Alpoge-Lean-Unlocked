import P.NormSqMulPowLeSumOfSquares_M43018
import P.ExistsBoundedAnnihilatorOfAeval_M35780
import P.WeightedIrreducibilityBounds_M97843
import P.InvolutionPreservingRepresentation_M54188
import P.PowerSeriesMapOfDerivations_M77652
import P.ExistsNonzeroMinorAndLargerVanish_M82421
import P.FieldRangeLeOfRatiosGenerate_M36557

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.ArithmeticLinearRelations
open finite_scale_index NumberFieldPolynomials_5 Matrix
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition)
def choose_dependent_triple {X : Prop} {α β : Type} {γ : β → Type} {P : α → ∀ b, γ b → Prop} (_ : X → ∃ a b c, P a b c) := P
variable (S : DerivationEmbeddingInvariance) (D : IsHypersurfacePresentation) (n b : ℕ)

def matrix_prime_hypothesis : Prop := ∀ n R, ContainsSpecialLinear_1 R → n ≤ R → ∃ c ≤ A 9 R, finite_prime_data_2 n c
def prime_matrix_lift_condition : Prop := ∀ n, norm_sq_mul_pow_le_sum_of_squares (fun h : indexed_polynomial_row.uniform_modulus_separating_integer_span => h n) (n.factorial * (n + 1) ^ (n + 1)).factorial
def ad_complexity_at_twice_dimension_sq : Prop := ∀ D : IsHypersurfacePresentation, norm_sq_mul_pow_le_sum_of_squares (fun h => indexed_polynomial_row.MatrixPolynomialSpectrum.exists_bounded_ad_complexity_open h D) (2 * D.n ^ 2)
def prime_matrix_condition_4 : Prop := ∀ (D : IsHypersurfacePresentation) (r₀ : ℕ) [Fact r₀.Prime], ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ y, MatrixReduction.WeightedIrreducibilityBounds D r₀ y → MatrixReduction.WeightedIrreducibilityBounds D r₀ (arithmeticAction_1 γ y)
def prime_matrix_lifting_condition : Prop := ∃ t : complex_coordinate_condition D.n ℤ, (∀ i, |t i| ≤ b) ∧ norm_sq_mul_pow_le_sum_of_squares (fun h : fib_100.graded_fraction_polynomial_condition => h D) t
def matrix_action_reconstruction_condition : Prop := ∃ (c : ℝ) (PP : Finset (matrix_transformation_group D.n)), norm_bound_high_imaginary (fun h : finite_scale_index.valuation_reduction_principle => h D) c PP ∧ PP.card ≤ b ∧ ∀ P ∈ PP,
  norm_sq_mul_pow_le_sum_of_squares (fun h : finite_scale_index.unlikely_intersection_height_bound ∧ 0 < c => h.1 D P c h.2) b ∧ ∀ P' ∈ PP, norm_sq_mul_pow_le_sum_of_squares (fun h : fib_100.series_evaluation_algebra ∧ 0 < c => h.1 D P P' c h.2) b
def prime_matrix_condition_25 : Prop := ∀ U y N v, D.lie_subspace_compatible U y → D.HomogeneousMetricData U N v → ∀ i j, |(v i j : ℝ)| ≤ N * multivariate_polynomial_condition_29.exi_101 b y
def cone_reduction_condition (c : holds_after_finite_extension.HomogeneousConePresentation D) : Prop := ∃ Φ T, norm_bound_high_imaginary (fun h : norm_bound_high_imaginary (fun _ : True => indexed_polynomial_row.GeometricallyPrimeLinearPresentation.translated_threshold_lie_estimate c) Φ T => h) (b : ℝ)⁻¹ b
variable (F : ℕ → ℕ)
def prime_matrix_data := multivariate_polynomial_condition_29.valuation_derivation_principle F fun D _ b => prime_matrix_lifting_condition D b
def paired_rep_number_field_matrix_condition := multivariate_polynomial_condition_29.valuation_derivation_principle F fun D _ => matrix_action_reconstruction_condition D
def bounded_commuting_projection := multivariate_polynomial_condition_29.valuation_derivation_principle F fun D _ => prime_matrix_condition_25 D
def prime_matrix_condition_38 := multivariate_polynomial_condition_29.valuation_derivation_principle F fun D R b => ∀ c : holds_after_finite_extension.HomogeneousConePresentation D, multivariate_polynomial_condition_29.ScaledLaurentMonomialData D R c → cone_reduction_condition D b c
def prime_matrix_hypothesis : Prop := ∀ D R, HeightGrowthBounds D R → ∃ (ι : Type) (_ : Fintype ι) (E : ι → IsHypersurfacePresentation) (α : ∀ j, indexed_polynomial_row.ThetaOrbitSeparation D (E j)) (β : ∀ j, indexed_polynomial_row.ThetaOrbitSeparation (E j) D),
  Fintype.card ι ≤ F R ∧ (∀ j, D.Hom (E j) (α j) ∧ prime_finset_condition_6.has_valuation_pullback_bounds (F R) (E j) ∧ IteratedIdealBounds (F R) (α j) ∧ IteratedIdealBounds (F R) (β j) ∧ ∃ U₀, prime_finset_condition_6.hypersurface_root_condition (F R) (E j) U₀ ∧
    ∀ a, α j *ᵥ a ∈ U₀) ∧ ∀ U y, finite_scale_index.E.embedded_point_condition D U y → Minimal (fun V => D.ultrafilter_bounded V y ∧ V ≠ ⊥) U → ∀ a ∈ U, ∑ j, β j *ᵥ α j *ᵥ a = a

def prime_matrix_transform := multivariate_polynomial_condition_29.valuation_derivation_principle F fun D _ b => ∃ y k, (S.C D).GeneratedFunctionAlgebra k y ∧ (S.C D).arithmetic_point_condition k y b ∧ Module.finrank ℚ k ≤ b
def prime_matrix_family := multivariate_polynomial_condition_29.valuation_derivation_principle F fun D _ b => ∃ c ≤ b, norm_sq_mul_pow_le_sum_of_squares (fun h : indexed_polynomial_row.absolute_value_height_condition S => h D) c
def complex_coordinate_family_condition_2 {r : ℕ} (z : complex_coordinate_condition D.n ℝ → Fin r → ℂ) : Prop := ∀ w Δ, W.TaggedMatrixPreservation D 3 w z Δ → W.integral_matrix_candidates D 3 w ((S.C D).θ 3) z →
  ∃ (ρ : ℂ) (d : ℕ), ∃ k ≤ b, ρ ≠ 0 ∧ 0 < d ∧ 0 < k ∧ W.LieFactorIsomorphism D.X b d k w (fun x => ρ • z x) ((S.C D).θ 3)
def prime_distribution_condition_12 : Prop := ∃ c ≤ b, ∃ r z, choose_dependent_triple (fun h : polynomial_differentiation_condition_1.even_theta_size_condition S ∧ polynomial_differentiation_condition_1.has_valuation_pullback_bounds D => h.1 D h.2 n) c r z ∧ complex_coordinate_family_condition_2 S D b (z D 3)
def prime_sum_condition_3 : Prop := ∃ c ≤ b, ∃ r z, choose_dependent_triple (fun h : polynomial_differential_condition_15.even_theta_size_condition S ∧ polynomial_differentiation_condition_1.has_valuation_pullback_bounds D => h.1 D h.2 n) c r z ∧ complex_coordinate_family_condition_2 S D b (z D 3)

variable {D}
def prime_transform_condition (c p E : ℕ) (t : complex_coordinate_condition D.n ℤ) (γ : ℕ → transform_compatible D.n ℤ) (w : ℕ → matrix_transformation_group D.n) (𝔱 : RootCorootAxioms D.n) : Prop := c < p ∧
  ∀ (N : ℕ) (g : transform_compatible D.n ℚ), multivariate_polynomial_analytic_hypothesis.Ari_100 p N → c.factorial ∣ N → D.Hom D g → g *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t → polynomial_ideal_point_set_condition N g → (∃ A, pairing_condition_of_abs_det_le (γ (N ^ 2)) * g = g * pairing_condition_of_abs_det_le A) →
    Set.encard {Λ : Set (transform_compatible D.n ℚ) | ∃ (s : transform_compatible D.n ℚ) (d : ℕ), D.Hom D s ∧ (∀ a ∈ 𝔱, s *ᵥ a = a) ∧ d.Coprime N ∧ polynomial_ideal_point_set_condition d s ∧
      Λ = {B | ∃ (d' : ℕ) (A : transform_compatible D.n ℤ), d'.Coprime N ∧ (d' : ℚ) • B = s * pairing_condition_of_abs_det_le (w (N ^ 2))⁻¹.1 * g * pairing_condition_of_abs_det_le A}} ≤ E
def root_sequence_compatibility (p : ℕ) (U : RootCorootAxioms D.n) (t : complex_coordinate_condition D.n ℤ) (y x : complex_coordinate_condition D.n ℝ) (w : ℕ → matrix_transformation_group D.n) (𝔱 : RootCorootAxioms D.n) : Prop :=
  x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y ∧ 𝔱 ≤ U ∧ (∀ M, multivariate_polynomial_analytic_hypothesis.Ari_100 p M → (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, pairing_condition_of_abs_det_le (w M).1 *ᵥ a ∈ U) ∧ True
def Sub (c p E : ℕ) (U : RootCorootAxioms D.n) (t : complex_coordinate_condition D.n ℤ) (y x : complex_coordinate_condition D.n ℝ) (γ : ℕ → transform_compatible D.n ℤ) (w : ℕ → matrix_transformation_group D.n) (𝔱 : RootCorootAxioms D.n) : Prop :=
  prime_transform_condition c p E t γ w 𝔱 ∧ root_sequence_compatibility p U t y x w 𝔱
end PolynomialMethods.ArithmeticLinearRelations

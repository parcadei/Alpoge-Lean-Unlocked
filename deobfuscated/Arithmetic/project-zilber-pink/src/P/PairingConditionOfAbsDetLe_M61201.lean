import P.WeightedIrreducibilityBounds_M76459
import P.IntegralLieBracketBasis_M19799
import P.DifferentialHeightData_M93254

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1
open Matrix Complex MvPolynomial
open W hiding has_valuation_pullback_bounds matrix_extension_hypothesis hypersurface_valuation_condition even_theta_size_condition coordinate_field_generation polynomial_method_hypothesis AffineLieMorphism differential_integrality_condition_2 parametric_polynomial_prime_condition even_theta_independence valuation_frame_condition_3 valuation_extension_assumption even_theta_relations_compatible differential_valuation_condition_3 valuation_differentiability_condition differential_valuation_bound local_derivation_condition_3 signed_level_compact_cover_criterion
open analytic_on_complex_ball (has_normalized_inverse_data local_parameter)

def com_124 {a b : Type} (A : Matrix a b ℚ) : Matrix a b ℂ := A.map (Rat.cast : ℚ → ℂ)
def pairing_condition_of_abs_det_le {n : ℕ} (γ : matrix_transformation_group n) : transform_compatible n ℚ := γ.1.map (Int.cast : ℤ → ℚ)
section
variable (D : IsHypersurfacePresentation)
def quadratic_forms_eq_sum_embeddings (y v : complex_coordinate_condition D.n ℝ) : ℝ := v ⬝ᵥ D.exists_exponential_summability y *ᵥ v
def ContainsSpecialLinear_1 : Prop := ∃ ω ∈ matrix_sequence_congruence D, ∀ q : ℚ, ω ≠ q • 1
def valuation_differential_condition_1 : Prop := ∃ J ∈ D.X, ∃ (E : _) (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (P : Lie.ComplexVectorPairData D.L J E A ⊤),
  Lie.complex_matrix_function_condition E ∧ P.Full_1 ∧ Aᵀ = A ∧ 2 ≤ r
structure CutOutInWeight_1 (y : complex_coordinate_condition D.n ℝ) (t : Fin 2 → transform_compatible D.n ℚ) : Prop where
  exists_limit_polynomial_system : valuative_differential_condition D ∧ ContainsSpecialLinear_1 D ∧ valuation_differential_condition_1 D ∧ y ∈ D.X
  inv : ∀ i, D.OrderedFamilyIso D (t i) ∧ t i * t i = 1 ∧ (∀ ω ∈ matrix_sequence_congruence D, ω * t i = t i * ω) ∧ aeval_eq_zero_iff_of_prime_relation (t i) y = y
  tr : ∀ v ∈ D.pp y, (∀ i, aeval_eq_zero_iff_of_prime_relation (t i) v = -v) → v = 0
  nd : ∀ i, ∃ P ∈ Submodule.span ℝ (bifiltration_and_deriv_compatibility_of_over '' matrix_sequence_congruence D), P ≠ 0 ∧ P * P = P ∧ ∀ W : Submodule ℝ (complex_coordinate_condition D.n ℝ),
    (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ x = 0 ∧ ∀ v ∈ D.pp y, aeval_eq_zero_iff_of_prime_relation (t i) v = v → ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥
structure RationalLieEmbedding (t : transform_compatible D.n ℚ) (H : IsHypersurfacePresentation) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) (c : complex_coordinate_condition D.n ℝ) : Prop where
  hom : valuative_differential_condition H ∧ φ.rank = H.n ∧ ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ ∧ ad D.L ℝ c *ᵥ cartier_operator_of_perfect_field (φ *ᵥ x) = 0
  prime_degree_bounds_map_cast_int_matrix : (fun x => aeval_eq_zero_iff_of_prime_relation φ x + c) '' H.X = ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over t)
  exists_common_valuation_denominator : (∀ ω ∈ matrix_sequence_congruence D, ∃ ω' ∈ matrix_sequence_congruence H, ω * φ = φ * ω') ∧ ∀ ω' ∈ matrix_sequence_congruence H, ∃ ω ∈ matrix_sequence_congruence D, ω * φ = φ * ω'
  scaled_mul_mem_filtration : ∃ q : ℚ, 0 < q ∧ φᵀ * scaled_mul_mem_filtration D.L ℚ * φ = q • scaled_mul_mem_filtration H.L ℚ
variable {D} {m k : ℕ} (ρ : Fin D.n → transform_compatible m ℚ) (ψ a : transform_compatible m ℚ)
def eval_comp_const (x : complex_coordinate_condition D.n ℂ) : transform_compatible m ℂ := ∑ i, x i • com_124 (ρ i)
def com_120 (φ : Matrix (Fin D.n) (Fin k) ℚ) : Set (transform_compatible m ℂ) :=
  {c | c * com_124 a = com_124 a * c ∧ ∀ x, c * eval_comp_const ρ (com_124 φ *ᵥ x) = eval_comp_const ρ (com_124 φ *ᵥ x) * c}
structure EquivariantThetaMap (y : complex_coordinate_condition D.n ℝ) (φ : Matrix (Fin D.n) (Fin k) ℚ) (e : transform_compatible m ℚ) : Prop where
  clear_denominators_of_polynomial_relation : e * e = e ∧ eᵀ * ψ = ψ * e ∧ com_124 e ∈ com_120 ρ a φ ∧ ∀ x, eval_comp_const ρ (com_124 φ *ᵥ x) * com_124 e = 0 → x = 0
  iso : ∀ c ∈ com_120 ρ a φ, com_124 e * c * com_124 e * eval_comp_const ρ (block_mem_lie_algebra_iff y) = eval_comp_const ρ (block_mem_lie_algebra_iff y) * (com_124 e * c * com_124 e)
  ext : ∃ Ψ : transform_compatible m (MvPolynomial (Fin m × Fin m) ℚ), ∀ g G : transform_compatible m ℂ, G = Ψ.map (aeval fun i => g i.1 i.2) →
    gᵀ * com_124 ψ * g = com_124 ψ → g * (1 - com_124 e) = 1 - com_124 e → (∀ c ∈ com_120 ρ a φ, com_124 e * c * com_124 e * g = g * (com_124 e * c * com_124 e)) →
    (∀ p ∈ Algebra.adjoin ℂ {com_124 a}, p * p = p → (1 - p + p * g).det = 1) →
    (∀ ζ ∈ Submonoid.closure (spectrum ℂ g), IsOfFinOrder ζ → ζ = 1) → (g = 1 → G = 1) ∧ G * com_124 e = g * com_124 e ∧
      Gᵀ * com_124 ψ * G = com_124 ψ ∧ (∀ c ∈ com_120 ρ a φ, c * G = G * c) ∧ (∀ x, ∃ x', G * eval_comp_const ρ x = eval_comp_const ρ x' * G) ∧
      ∀ x, ∃ x', G * eval_comp_const ρ (com_124 φ *ᵥ x) = eval_comp_const ρ (com_124 φ *ᵥ x') * G
structure ModularDivisibilityData (y : complex_coordinate_condition D.n ℝ) (z : transform_compatible m ℝ) (t : Fin 2 → transform_compatible D.n ℚ) (e : Fin 2 → transform_compatible m ℚ) : Prop where
  cut : CutOutInWeight_1 D y t
  pair : Pair D m ρ ψ a z t e ∧ a ≠ 0
  congruent_up_to_unit_transfer : ∀ c : transform_compatible m ℚ, c * a = a * c → (∀ i, c * ρ i = ρ i * c) → c ∈ Algebra.adjoin ℚ {a}
  exists_common_valuation_denominator : ∀ i (c : transform_compatible m ℚ), c * a = a * c → (∀ x, t i *ᵥ x = x → c * ∑ k, x k • ρ k = (∑ k, x k • ρ k) * c) → c * e i = e i * c
  gen : ∃ p ∈ Algebra.adjoin ℝ {bifiltration_and_deriv_compatibility_of_over a}, p ≠ 0 ∧ p * p = p ∧ ∀ (h : Fin 2 → transform_compatible D.n ℝ) (A : Fin 2 → transform_compatible m ℝ),
    (∀ i, h i ∈ BoundedCentralizerWitness D ∧ h i * bifiltration_and_deriv_compatibility_of_over (t i) = bifiltration_and_deriv_compatibility_of_over (t i) * h i ∧ IsUnit (A i) ∧ A i * bifiltration_and_deriv_compatibility_of_over a = bifiltration_and_deriv_compatibility_of_over a * A i ∧
      ∀ j, A i * bifiltration_and_deriv_compatibility_of_over (ρ j) = (∑ l, h i l j • bifiltration_and_deriv_compatibility_of_over (ρ l)) * A i) →
    (bifiltration_and_deriv_compatibility_of_over (e 0) * p).rank ≤ (bifiltration_and_deriv_compatibility_of_over (e 1) * (A 1)⁻¹ * A 0 * bifiltration_and_deriv_compatibility_of_over (e 0) * p).rank + 2
  sub : ∀ i, ∃ H φ c y' t', RationalLieEmbedding D (t i) H φ c ∧ CutOutInWeight_1 H y' t' ∧ ∀ j, ∃ H' φ' c' e', RationalLieEmbedding H (t' j) H' φ' c' ∧ e' * e i = e' ∧
    (∀ b ∈ com_120 ρ a φ, b * com_124 e' = com_124 e' * b) ∧ EquivariantThetaMap ρ ψ a (aeval_eq_zero_iff_of_prime_relation φ y' + c) (φ * φ') e'
end
def ValuationPullbackBounds (D : IsHypersurfacePresentation) (y : complex_coordinate_condition D.n ℝ) (t : Fin 2 → transform_compatible D.n ℚ) : Prop := ∃ m ρ ψ a z e, ModularDivisibilityData (m := m) ρ ψ a y z t e
def has_valuation_pullback_bounds (D : IsHypersurfacePresentation) : Prop := ∃ y t, ValuationPullbackBounds D y t
def matrix_extension_hypothesis : Prop := ∀ D, valuative_differential_condition D → ContainsSpecialLinear_1 D → valuation_differential_condition_1 D → has_valuation_pullback_bounds D

section
variable (D : IsHypersurfacePresentation)
def Sig_100 (Γ : Subgroup (matrix_transformation_group D.n)) (Y : ℕ) : Prop := Γ ≤ D.norm_kronecker_eq_mul 3 ∧ 0 < Γ.relIndex (D.norm_kronecker_eq_mul 3) ∧ Γ.relIndex (D.norm_kronecker_eq_mul 3) ≤ Y
def dist_le_of_observable_family_close (l : transform_compatible D.n ℚ) (f : complex_coordinate_condition D.n ℝ → ℂ) : Prop := D.DifferentiablePointGerm f ∧ ∃ (C : ℝ) (j : ℕ), ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), ‖f y‖ ≤ C * (1 + ‖y‖) ^ j
def FilteredRationalSection (Γ : Subgroup (matrix_transformation_group D.n)) (l : transform_compatible D.n ℚ) (k : ℕ) (f : complex_coordinate_condition D.n ℝ → ℂ) : Prop := dist_le_of_observable_family_close D l f ∧
  ∀ γ ∈ Γ, pairing_condition_of_abs_det_le γ * l = l * pairing_condition_of_abs_det_le γ → ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), f (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ k * f y
def LieEndomorphismCompatibility (B : ℕ) (α : transform_compatible D.n ℚ) : Prop := D.OrderedFamilyIso D α ∧ bifiltration_and_deriv_compatibility_of_over α ∈ BoundedCentralizerWitness D ∧ rational_matrix_bound_2 B α
def AffineLieMorphism (B : ℕ) (t l : transform_compatible D.n ℚ) : Prop := ∃ α, LieEndomorphismCompatibility D B α ∧ l * α = α * t
def paired_transform_approximation (y : complex_coordinate_condition D.n ℝ) (t : Fin 2 → transform_compatible D.n ℚ) (η : ℝ) (B : ℕ) (l : Fin 2 → transform_compatible D.n ℚ) (x : complex_coordinate_condition D.n ℝ) : Prop := GermExpressionBound D B x ∧
  (∀ i, aeval_eq_zero_iff_of_prime_relation (l i) x = x) ∧ ∃ h ∈ BoundedCentralizerWitness D, ∀ i v, quadratic_forms_eq_sum_embeddings D (h *ᵥ y) ((bifiltration_and_deriv_compatibility_of_over (l i) * h - h * bifiltration_and_deriv_compatibility_of_over (t i)) *ᵥ v) ≤ η * quadratic_forms_eq_sum_embeddings D y v
def Span {r : ℕ} (A : Set (complex_coordinate_condition D.n ℝ)) (P : (complex_coordinate_condition D.n ℝ → ℂ) → Prop) (z : complex_coordinate_condition D.n ℝ → Fin r → ℂ) : Prop :=
  (∀ i, P (z · i)) ∧ ∀ f, P f → ∃ b, ∀ y ∈ A, f y = b ⬝ᵥ z y
end
def derivation_tower_condition (R : ∀ D : IsHypersurfacePresentation, complex_coordinate_condition D.n ℝ → (Fin 2 → transform_compatible D.n ℚ) → Prop) {T : Type} (Q : T → Prop)
    (P : ℕ → T → ∀ D : IsHypersurfacePresentation, ℕ → complex_coordinate_condition D.n ℝ → (Fin 2 → transform_compatible D.n ℚ) → Prop) : Prop := ∀ D₀ y₀ t₀, R D₀ y₀ t₀ → ∀ n, ∃ c τ, Q τ ∧
  ∀ D ι X t, valuative_differential_condition D → D.n ≤ n → bounded_presentation_embedding D₀ D ι X X → determinant_product_equations D ι t₀ t → P c τ D X (aeval_eq_zero_iff_of_prime_relation ι y₀) t
abbrev local_section_map_property (P : ℕ → ∀ D : IsHypersurfacePresentation, ℕ → complex_coordinate_condition D.n ℝ → (Fin 2 → transform_compatible D.n ℚ) → Prop) : Prop :=
  derivation_tower_condition CutOutInWeight_1 (fun _ : Unit => True) fun c _ => P c
def valuation_derivation_principle (P : ℕ → IsHypersurfacePresentation → ℕ → Prop) : Prop := ∀ n, ∃ c : ℕ, ∀ (D : IsHypersurfacePresentation) (X : ℕ), D.n ≤ n → valuative_differential_condition D → |(scaled_mul_mem_filtration D.L ℤ).det| ≤ X → P c D X

def differential_integrality_property : Prop := ∀ (D : IsHypersurfacePresentation) (α : transform_compatible D.n ℚ) (q : ℕ), valuative_differential_condition D → valuation_differential_condition_1 D ∨ (∃ D₀ ι X, valuative_differential_condition D₀ ∧ valuation_differential_condition_1 D₀ ∧ bounded_presentation_embedding D₀ D ι X X) →
  D.OrderedFamilyIso D α → q.Coprime 3 → (∀ i j, ((α - 1) i j / 3).den ∣ q) → bifiltration_and_deriv_compatibility_of_over α ∈ BoundedCentralizerWitness D
def hypersurface_valuation_condition : Prop := local_section_map_property fun c D X y₀ _ => ∀ Z y, WronskianValuationBounds D Z y → ∃ α, LieEndomorphismCompatibility D ((X + Z + 2) ^ c) α ∧ SubspaceDivisorData D 1 (aeval_eq_zero_iff_of_prime_relation α y₀) y
def coordinate_field_generation : Prop := local_section_map_property fun c D X y₀ _ => ∀ Z, ∀ h ∈ BoundedCentralizerWitness D, WronskianValuationBounds D Z (h *ᵥ y₀) → ∃ α, LieEndomorphismCompatibility D ((X + Z + 2) ^ c) α ∧
  ∀ v, Z * quadratic_forms_eq_sum_embeddings D (h *ᵥ y₀) ((bifiltration_and_deriv_compatibility_of_over α - h) *ᵥ v) ≤ quadratic_forms_eq_sum_embeddings D y₀ v
def differential_valuation_condition_5 : Prop := valuation_derivation_principle fun c D X => ∀ (B : ℕ) (l : Fin 2 → transform_compatible D.n ℚ) x, 0 < B → (∀ i, D.OrderedFamilyIso D (l i) ∧ rational_matrix_bound_2 B (l i) ∧
  aeval_eq_zero_iff_of_prime_relation (l i) x = x) → WronskianValuationBounds D B x → ∃ x', GermExpressionBound D ((X + B + 2) ^ c) x' ∧ SubspaceDivisorData D (1 / B) x' x ∧ ∀ i, aeval_eq_zero_iff_of_prime_relation (l i) x' = x'
def intermediate_field_valuation_extension_property : Prop := valuation_derivation_principle fun c D X => ∀ Γ Y B, Sig_100 D Γ Y → ∃ s : Finset (transform_compatible D.n ℚ × complex_coordinate_condition D.n ℝ), s.card ≤ (X + Y + B + 2) ^ c ∧
  ∀ l x, D.OrderedFamilyIso D l → rational_matrix_bound_2 B l → aeval_eq_zero_iff_of_prime_relation l x = x → WronskianValuationBounds D B x → ∃ γ ∈ Γ, ∃ p ∈ s, p.1 * pairing_condition_of_abs_det_le γ = pairing_condition_of_abs_det_le γ * l ∧ aeval_eq_zero_iff_of_prime_relation p.1 p.2 = p.2 ∧
    SubspaceDivisorData D (1 / B) p.2 (arithmeticAction_1 γ x)
def root_coroot_span : Prop := ∀ n, ∃ c₀ : ℕ, ∀ C : ℕ, valuation_derivation_principle fun c D X => D.n ≤ n → ∃ 𝒯 : Finset ℕ, 𝒯.card ≤ c₀ ∧ ∀ y ∈ D.X, ∃ T ∈ 𝒯, X + 2 ≤ T ∧
  T ≤ (X + 2) ^ c ∧ ∃ y₁, WronskianValuationBounds D T y₁ ∧ ∃ (s : ℕ) (τ : Fin s → ℝ) (κ : Fin s → complex_coordinate_condition D.n ℝ) (h : complex_coordinate_condition D.n ℝ),
    Lie.OrthogonalTripotentDecomposition D.L y₁ h τ κ ∧ y = NormedSpace.exp (ad D.L ℝ h) *ᵥ y₁ ∧ (∀ j, C * Real.log T ≤ τ j) ∧
    (∀ t, analytic_on_complex_ball.differential_height_family_condition D (bifiltration_and_deriv_compatibility_of_over t) → rational_matrix_bound_2 T t → aeval_eq_zero_iff_of_prime_relation t y = y → aeval_eq_zero_iff_of_prime_relation t h = h) ∧ ∀ μ : ℝ, ∃ S : Set (complex_coordinate_condition D.n ℤ),
      (∀ v ∈ S, quadratic_forms_eq_sum_embeddings D y₁ (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero v)) ≤ T) ∧ ⨆ ν ≥ μ, Module.End.eigenspace (ad D.L ℝ (∑ j, κ j)).mulVecLin ν =
        Submodule.span ℝ ((fun v => cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero v)) '' S)
def polynomial_method_hypothesis : Prop := valuation_derivation_principle fun c D X => ∀ Γ Y l (B k κ : ℕ) f, Sig_100 D Γ Y → D.OrderedFamilyIso D l → l * l = 1 → rational_matrix_bound_2 B l → 0 < k → FilteredRationalSection D Γ l k f →
  (∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), isi_100 D k f y ≤ 1) → ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), ¬ WronskianValuationBounds D ((X + Y + B + k + κ + 2) ^ c) y → isi_100 D k f y ≤ Real.exp (-κ)
def ArithmeticAnalyticParametrization : Prop := valuation_derivation_principle fun c D X => ∀ (Z k : ℕ) y (b : ℂ) (ℓ : complex_coordinate_condition D.n ℂ →L[ℂ] ℂ), WronskianValuationBounds D Z y → (X + Z + 2) ^ c ≤ k → ‖b‖ ≤ 1 →
  (∀ v, ‖ℓ v‖ ^ 2 ≤ ‖star v ⬝ᵥ (D.exists_exponential_summability y).map ofReal *ᵥ v‖) → ∃ f, D.OrthogonalTripotentDecomposition 3 k f ∧ (∀ x ∈ D.X, isi_100 D k f x ≤ c) ∧
    ∀ x, SubspaceDivisorData D (1 / k) x y → ‖f x * D.automorphy_factor_pow_ne_zero_and_continuous (analytic_on_complex_ball.exists_bounded_integer_kernel_generators D y) x ^ k / √(analytic_on_complex_ball.sum_100 D y ^ k) - b - ℓ (D.co y x)‖ ≤ 1 / k ^ 3
def linear_relations_analytic_matrix_condition : Prop := valuation_derivation_principle fun c D X => ∀ M, 0 < M → 3 ∣ M → ∃ w r, 0 < w ∧ w ≤ (X + M + 2) ^ c ∧ ∃ z : complex_coordinate_condition D.n ℝ → Fin r → ℂ,
  (∀ i, D.OrthogonalTripotentDecomposition M w (z · i)) ∧ ∀ k f, D.OrthogonalTripotentDecomposition M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k
def dedekind_ideal_property : Prop := valuation_derivation_principle fun c D _ => ∀ M w (s : complex_coordinate_condition D.n ℝ → Fin (differential_anticommutes_with_action D + 1) → ℂ), 0 < M → 3 ∣ M → 0 < w → (∀ i, D.OrthogonalTripotentDecomposition M w (s · i)) →
  (∀ k f, D.OrthogonalTripotentDecomposition M (w * k) f → Int D.X Set.univ k f s) → ∀ k, c * w ≤ k → ∀ y ∈ D.X, ∀ g, D.DifferentiablePointGerm g → ∃ f, D.OrthogonalTripotentDecomposition M k f ∧ has_normalized_inverse_data D k f ∧
    f y = g y ∧ (∀ v, D.pm D.y₀ *ᵥ v = v → deriv_eval_eq_sum_linear_coeff_mul_deriv D v f y = deriv_eval_eq_sum_linear_coeff_mul_deriv D v g y) ∧
    ∀ x ∈ D.X, SiegelGeometry.HomogeneousEliminationData (s x) (s y) → f x = 0 ∨ ∃ γ ∈ D.norm_kronecker_eq_mul M, x = arithmeticAction_1 γ y
def valuation_regularity_condition : Prop := ∀ D Γ Y k k' f g φ, valuative_differential_condition D → ContainsSpecialLinear_1 D → Sig_100 D Γ Y → FilteredRationalSection D Γ 1 (k + k') f → FilteredRationalSection D Γ 1 k' g → (∃ y ∈ D.X, g y ≠ 0) →
  D.DifferentiablePointGerm φ → (∀ y ∈ D.X, f y = φ y * g y) → FilteredRationalSection D Γ 1 k φ
def continuous_differential_condition_4 : Prop := ∀ D₀, valuative_differential_condition D₀ → ∀ n, ∃ c : ℕ, ∀ D ι X Γ Y k j (f : Fin j → complex_coordinate_condition D.n ℝ → ℂ), valuative_differential_condition D → D.n ≤ n → bounded_presentation_embedding D₀ D ι X X →
  Sig_100 D Γ Y → (∀ i, FilteredRationalSection D Γ 1 k (f i)) → LinearIndependent ℂ (fun i (y : D.X) => f i y) → j ≤ (X + 2) ^ c * Y * (k + 1) ^ differential_anticommutes_with_action D
def valuation_extension_assumption : Prop := ∀ w₀, 0 < w₀ → local_section_map_property fun c D X _ _ => ∀ M, 0 < M → 3 ∣ M → ∃ w, w₀ ∣ w ∧ ∀ r (z : complex_coordinate_condition D.n ℝ → Fin r → ℂ),
  LinearIndependent ℂ (fun i (y : D.X) => z y i) → Span D D.X (D.OrthogonalTripotentDecomposition M w) z → TaggedMatrixPreservation D M w z ((X + M + 2) ^ c)
def valuation_differential_condition_5 : Prop := ∀ e, ∃ c : ℕ, ∀ (f g : (Fin e → ℂ) → ℂ) (p q : Fin e → ℂ), DifferentiableOn ℂ f (Metric.ball 0 5) →
  DifferentiableOn ℂ g (Metric.ball 0 5) → (∀ x ∈ Metric.ball 0 5, ‖f x‖ ≤ 1 ∧ ‖g x‖ ≤ 1) → ‖p‖ ≤ 1 → ‖q‖ ≤ 1 →
    ∃ x, ‖x‖ ≤ 1 ∧ ‖f p * g q‖ ^ c ≤ ‖f x * g x‖
def differential_span_height_comparison : Prop := ∀ e > 0, ∃ c : ℕ, ∀ (L : Type) [Field L] (j : MvPolynomial (Fin (e + 1)) ℂ →+* L) (u ψ : L) (δ k₀ ρ m K : ℕ)
  (I : Submodule ℂ (MvPolynomial (Fin (e + 1)) ℂ)), Function.Injective j → u ≠ 0 → E.DifferentialHeightData j k₀ u → (∀ x : Fin (δ + 1) → L,
    ∃ b : Fin (δ + 1) → MvPolynomial (Fin (e + 1)) ℂ, b ≠ 0 ∧ ∑ i, j (b i) * x i = 0) → I ≤ homogeneousSubmodule _ ℂ K →
  (K + e).choose e * K ≤ Module.finrank ℂ I * K + ρ * K ^ e → (δ + k₀ + ρ + 2) ^ c ≤ m → m ≤ K →
  (∀ P ∈ I, j.IsIntegralElem (j P * u * ψ ^ m)) → j.IsIntegralElem ψ
def analytic_differential_criterion : Prop := local_section_map_property fun c D X _ t => ∀ Γ Y k B f, Sig_100 D Γ Y → (X + Y + k + 2) ^ c ≤ B → FilteredRationalSection D Γ 1 k f →
  (∀ l y, AffineLieMorphism D B (t 0) l → aeval_eq_zero_iff_of_prime_relation l y = y → GermExpressionBound D B y → f y = 0) → ∀ y ∈ D.X, f y = 0
def differential_valuation_condition_4 : Prop := valuation_derivation_principle fun c D X => ∀ Γ Y k f, Sig_100 D Γ Y → FilteredRationalSection D Γ 1 k f → (∀ y, GermExpressionBound D ((X + Y + k + 2) ^ c) y → f y = 0) →
  ∀ y ∈ D.X, f y = 0
def cocharacter_analytic_continuation : Prop := ∀ η > 0, local_section_map_property fun c D X y₀ t => ∀ Γ Y k B (f : Fin 2 → transform_compatible D.n ℚ → complex_coordinate_condition D.n ℝ → ℂ), Sig_100 D Γ Y →
  (X + Y + k + 2) ^ c ≤ B → (∀ i l, AffineLieMorphism D B (t i) l → dist_le_of_observable_family_close D l (f i l) ∧ ∀ γ ∈ Γ, ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l),
    f i (pairing_condition_of_abs_det_le γ * l * pairing_condition_of_abs_det_le γ⁻¹) (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ k * f i l y) →
  (∀ l x, (∀ i, AffineLieMorphism D B (t i) (l i)) → paired_transform_approximation D y₀ t η (B ^ c) l x → f 0 (l 0) x = f 1 (l 1) x) →
    ∃ u, FilteredRationalSection D Γ 1 k u ∧ ∀ i l, AffineLieMorphism D B (t i) l → Set.EqOn u (f i l) (ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l))
def polynomial_group_condition : Prop := ∀ g, SiegelGeometry.ThresholdIndexedPath fun M => ∃ c : ℕ, ∀ τ ∈ SiegelGeometry.exi_130 g, ∀ (B : ℝ) (N : ℕ), 0 ≤ B → 0 < N → bounded_complex_family B (SiegelGeometry.number_field_evaluation_estimate M τ) →
  bounded_complex_family ((B + N + 2) ^ c) (SiegelGeometry.number_field_evaluation_estimate (M * N) τ) ∧ ∀ α ∈ symplecticGroup (Fin g) ℚ, (∀ i j, (α i j).den ∣ N) →
    bounded_complex_family ((B + N + 2) ^ c) (Sum.elim (fun i => SiegelGeometry.number_field_evaluation_estimate M (SiegelGeometry.upper_half_plane_action α τ) i ^ 2)
      fun i => ((com_124 α).toBlocks₂₁ * τ + (com_124 α).toBlocks₂₂).det * SiegelGeometry.number_field_evaluation_estimate M τ i ^ 2)
def polynomial_system_condition_28 : Prop := ∀ g, SiegelGeometry.ThresholdIndexedPath fun M => ∃ c : ℕ, ∀ τ ∈ SiegelGeometry.exi_130 g, ∀ (N : ℕ) (U : Set (SiegelGeometry.upper_half_plane_relation g ℤ)),
  (∀ A ∈ U, (∀ A' ∈ U, A * A' = A' * A) ∧ SiegelGeometry.complex_of_rooted_direction_system τ * A.map Int.cast = A.map Int.cast * SiegelGeometry.complex_of_rooted_direction_system τ ∧
    -(J (Fin g) ℤ * Aᵀ * J (Fin g) ℤ * A).trace ≤ N) →
  SiegelGeometry.complex_of_rooted_direction_system τ ∈ Submodule.span ℝ ((fun A => A.map Int.cast) '' U) → bounded_complex_family ((N + 2) ^ c) (SiegelGeometry.number_field_evaluation_estimate M τ)
def bounded_symmetric_polynomial_square_root : Prop := ∀ m, ∃ c r : ℕ, 0 < r ∧ ∀ (β : transform_compatible m ℤ) (N : ℕ), (∀ x ∈ spectrum ℂ (β.map (Int.cast : ℤ → ℂ)), x.im = 0 ∧
  0 < x.re ∧ x.re ≤ N) → ∃ (T : transform_compatible r (Polynomial ℤ)) (q : ℕ), 0 < q ∧ q ≤ (N + 2) ^ c ∧ Tᵀ = T ∧
    (∀ i j, (T i j).natDegree ≤ c ∧ ∀ s, |(T i j).coeff s| ≤ (N + 2) ^ c) ∧
    (T * T).map (Polynomial.aeval β) = diagonal fun _ => q ^ 2 • β
def weighted_pullback_formula : Prop := ∀ D₀ t₀ H₀ φ₀ c₀, valuative_differential_condition D₀ → valuation_differential_condition_1 D₀ → D₀.OrderedFamilyIso D₀ t₀ → t₀ * t₀ = 1 →
  RationalLieEmbedding D₀ t₀ H₀ φ₀ c₀ → ∀ n, ∃ c p q : ℕ, 0 < p ∧ 0 < q ∧ ∀ D ι X t Γ Y B α l, valuative_differential_condition D →
  D.n ≤ n → bounded_presentation_embedding D₀ D ι X X → determinant_product_equations D ι (fun _ => t₀) (fun _ => t) → Sig_100 D Γ Y → LieEndomorphismCompatibility D B α → l * α = α * t → ∃ H φ ι' Γ', ∃ j : complex_coordinate_condition H.n ℝ → ℂ,
    RationalLieEmbedding D l H φ (aeval_eq_zero_iff_of_prime_relation (α * ι) c₀) ∧ rational_matrix_bound_2 1 φ ∧ φ * ι' = α * ι * φ₀ ∧ bounded_presentation_embedding H₀ H ι' ((X + B + 2) ^ c) ((X + B + 2) ^ c) ∧
    Sig_100 H Γ' ((X + Y + B + 2) ^ c) ∧ (∀ γ', γ' ∈ Γ' ↔ ∃ γ ∈ Γ, pairing_condition_of_abs_det_le γ * φ = φ * pairing_condition_of_abs_det_le γ' ∧ pairing_condition_of_abs_det_le γ * l = l * pairing_condition_of_abs_det_le γ) ∧
    (∀ y ∈ H.X, j y ≠ 0 ∧ ∀ B', (GermExpressionBound H B' y → GermExpressionBound D ((X + B + B' + 2) ^ c) (aeval_eq_zero_iff_of_prime_relation φ y + aeval_eq_zero_iff_of_prime_relation (α * ι) c₀)) ∧
      (GermExpressionBound D B' (aeval_eq_zero_iff_of_prime_relation φ y + aeval_eq_zero_iff_of_prime_relation (α * ι) c₀) → GermExpressionBound H ((X + B + B' + 2) ^ c) y)) ∧ ∀ k f', FilteredRationalSection H Γ' 1 (q * k) f' ↔
        H.DifferentiablePointGerm f' ∧ ∃ f, FilteredRationalSection D Γ l (p * k) f ∧ ∀ y ∈ H.X, f' y = j y ^ k * f (aeval_eq_zero_iff_of_prime_relation φ y + aeval_eq_zero_iff_of_prime_relation (α * ι) c₀)
def differential_integrality_condition_2 : Prop := derivation_tower_condition ValuationPullbackBounds (fun τ : ℕ × ℝ => 0 < τ.1 ∧ 0 < τ.2) fun c τ D X y₀ t => ∃ fr : Fin 2 → transform_compatible D.n ℚ → complex_coordinate_condition D.n ℝ → ℂ,
  (∀ B l x, (∀ i, AffineLieMorphism D B (t i) (l i)) → paired_transform_approximation D y₀ t τ.2 B l x → bounded_complex_family ((X + B + 2) ^ c) fun i => fr i (l i) x) ∧
  ∀ i B l, AffineLieMorphism D B (t i) l → (∀ y, aeval_eq_zero_iff_of_prime_relation l y = y → GermExpressionBound D B y → fr i l y ≠ 0 ∧ ∀ γ ∈ D.norm_kronecker_eq_mul 3, bounded_complex_family ((X + B + 2) ^ c)
      ![fr i (pairing_condition_of_abs_det_le γ * l * pairing_condition_of_abs_det_le γ⁻¹) (arithmeticAction_1 γ y), D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ τ.1 * fr i l y]) ∧
    ∀ M k, 0 < M → 3 ∣ M → ∃ r ≤ (X + B + M + k + 2) ^ c, ∃ φ : complex_coordinate_condition D.n ℝ → Fin r → ℂ,
      Span D (ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) (FilteredRationalSection D (D.norm_kronecker_eq_mul M) l (τ.1 * k)) φ ∧ ∀ B', ∀ y, aeval_eq_zero_iff_of_prime_relation l y = y → GermExpressionBound D B' y →
        bounded_complex_family ((X + B + B' + M + k + 2) ^ c) fun o : Option (Fin r) => o.elim (fr i l y ^ k) (φ y)
def even_theta_independence : Prop := derivation_tower_condition ValuationPullbackBounds (fun w₀ : ℕ => 0 < w₀) fun c w₀ D X _ t => ∀ M w B, 0 < M → 3 ∣ M → w₀ ∣ w →
  ∃ (r : ℕ) (z : complex_coordinate_condition D.n ℝ → Fin r → ℂ), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ Span D D.X (D.OrthogonalTripotentDecomposition M w) z ∧
    ∀ l y, AffineLieMorphism D B (t 0) l → aeval_eq_zero_iff_of_prime_relation l y = y → GermExpressionBound D B y → z y ≠ 0 → bounded_complex_family ((X + M + w + B + 2) ^ c) (z y)
def theta_relation_condition_2 (S : DerivationEmbeddingInvariance) : Prop := ∀ (D : IsHypersurfacePresentation) M w r (z : complex_coordinate_condition D.n ℝ → Fin r → ℂ) Δ A B, ContainsSpecialLinear_1 D → TaggedMatrixPreservation D M w z Δ →
  Span D D.X (D.OrthogonalTripotentDecomposition M w) z → coordinate_set_bound_1 D M (2 * w) A → (∀ y ∈ A, D.sd y = 0 ∧ bounded_complex_family B (z y)) → integral_matrix_candidates D M w ((S.C D).θ M) z
def differential_valuation_condition_3 : Prop := ∀ (A κ κ' : Type) [Fintype κ] [Fintype κ'] (X : Set A) (B B' : ℝ) (k k' : ℕ) a (b : A → κ → ℂ)
  (c : A → κ' → ℂ), 0 < k' → BoundedArithmeticTheta X B k a b → ((∀ i, BoundedArithmeticTheta X B' k' (b · i) c) → BoundedArithmeticTheta X (B + k * B') (k * k') a c) ∧
    BoundedArithmeticTheta X (k' * B) k (fun y => a y ^ k') (fun y i => b y i ^ k') ∧ BoundedArithmeticTheta X (k' * B) (k * k') (fun y => a y ^ k') b ∧
    (∀ d, BoundedAlgebraicInteger B' d → BoundedArithmeticTheta X (B + B') k (fun y => d * a y) b) ∧
    ∀ ρ : A → ℂ, BoundedArithmeticTheta X B k (fun y => ρ y ^ k * a y) fun y => ρ y • b y
def weight_submonoid : Prop := ∀ (A K L : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field K] [CharZero K] [Field L]
  [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L] [IsGalois K L]
  (π : A) (σ : Type) [DecidableEq σ] (m : ℕ) (T : (σ →₀ ℕ) → L →+ L), Irreducible π → T 0 = AddMonoidHom.id L →
  (∀ ν, ν.degree ≤ m → (∀ f g, T ν (f * g) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal ν, T p.1 f * T p.2 g) ∧
    ∀ a, IsIntegral A (T ν (algebraMap A L a))) → ∀ f ν, ν.degree ≤ m → IsIntegral A f →
    IsIntegral A ((Module.finrank K L * algebraMap A L π) ^ (2 * ν.degree - 1) * T ν f)
def valuation_frame_condition_3 : Prop := ∀ n, ∃ c : ℕ, ∀ (D D' : IsHypersurfacePresentation) (X : ℕ), D.n ≤ n → valuative_differential_condition D → valuative_differential_condition D' → |(scaled_mul_mem_filtration D'.L ℤ).det| ≤ X →
  ∃ (𝓓 : Finset (Σ E : IsHypersurfacePresentation, Matrix (Fin E.n) (Fin D'.n) ℚ)) (q e : ℕ), 𝓓.card ≤ n ∧ 0 < q ∧ q ≤ (X + 2) ^ c ∧ 0 < e ∧ e ≤ n ∧
    (∀ α N, bounded_presentation_embedding D' D α N X → (∀ i k, (α i k).den ∣ N) → ∃ p ∈ 𝓓, ∃ η, p.1.OrderedFamilyIso D η ∧ α = η * p.2 ∧ ∀ i k, (η i k).den ∣ q * N) ∧
    ∀ p ∈ 𝓓, valuative_differential_condition p.1 ∧ p.1.n = D.n ∧ bounded_presentation_embedding D' p.1 p.2 1 ((X + 2) ^ c) ∧ (∀ t' t B l' y, determinant_product_equations p.1 p.2 t' t → AffineLieMorphism D' B (t' 0) l' →
      aeval_eq_zero_iff_of_prime_relation l' y = y → GermExpressionBound D' B y → ∃ l, AffineLieMorphism p.1 ((X + B + 2) ^ c) (t 0) l ∧ aeval_eq_zero_iff_of_prime_relation l (aeval_eq_zero_iff_of_prime_relation p.2 y) = aeval_eq_zero_iff_of_prime_relation p.2 y ∧
        GermExpressionBound p.1 ((X + B + 2) ^ c) (aeval_eq_zero_iff_of_prime_relation p.2 y)) ∧ ∃ j, D'.DifferentiablePointGerm j ∧ ∀ M w r (z : _ → Fin r → ℂ) Δ, TaggedMatrixPreservation p.1 M w z Δ →
        (∀ i, D'.OrthogonalTripotentDecomposition M (e * w) fun y => j y ^ w * z (aeval_eq_zero_iff_of_prime_relation p.2 y) i) ∧ ∀ M' k f, 0 < M' → D'.OrthogonalTripotentDecomposition M' (e * w * k) f →
          Int D'.X Set.univ k f fun y => j y ^ w • z (aeval_eq_zero_iff_of_prime_relation p.2 y)
def even_theta_size_condition (S : DerivationEmbeddingInvariance) : Prop := ∀ D₀, has_valuation_pullback_bounds D₀ → ∀ n, ∃ (c : ℕ) (r : IsHypersurfacePresentation → ℕ → ℕ)
  (z : ∀ D M, complex_coordinate_condition D.n ℝ → Fin (r D M) → ℂ), ∀ D ι X M, valuative_differential_condition D → D.n ≤ n → bounded_presentation_embedding D₀ D ι X X → 0 < M → 3 ∣ M → M ≤ X →
  (∃ w, TaggedMatrixPreservation D M w (z D M) ((X + 2) ^ c) ∧ integral_matrix_candidates D M w ((S.C D).θ M) (z D M)) ∧
  (∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, AnalyticLocalSection D (z D M) Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇) ∧
  ∀ D' ι' M', valuative_differential_condition D' → bounded_presentation_embedding D₀ D' ι' X X → 0 < M' → 3 ∣ M' → M' ≤ X → ∃ w w' : ℕ, 0 < w ∧ 0 < w' ∧ w + w' ≤ (X + 2) ^ c ∧
    ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧ BoundedAlgebraicInteger ((X + Real.log N + 2) ^ c) d ∧ ∀ α, bounded_presentation_embedding D' D α N X → (∀ i k, (α i k).den ∣ N) →
      ∃ j, D'.DifferentiablePointGerm j ∧ LieFactorIsomorphism D'.X ((X + Real.log N + 2) ^ c) d w w' (fun y => j y • z D M (aeval_eq_zero_iff_of_prime_relation α y)) (z D' M')
def paired_differential_integrality : Prop := growth_subalgebra.standard_weighted_lie_basis_of_spectral_condition → growth_subalgebra.siegel_family_number_field_valuation_condition → growth_subalgebra.eventual_linear_change_height_criterion → growth_subalgebra.zilber_pink_height_bound_13 → growth_subalgebra.integral_form_condition → growth_subalgebra.valuation_growth_condition_2 → differential_integrality_property
def differential_valuation_condition_6 : Prop := E.analytic_matrix_condition_17 → growth_subalgebra.standard_weighted_lie_basis_of_spectral_condition → growth_subalgebra.siegel_family_number_field_valuation_condition → growth_subalgebra.scalar_extension_condition_1 → growth_subalgebra.complex_transform_relation → growth_subalgebra.valuation_polynomial_reduction_1 → differential_integrality_property → intermediate_field_valuation_extension_property → hypersurface_valuation_condition
def interfield_polynomial_condition : Prop := E.analytic_matrix_condition_17 → growth_subalgebra.standard_weighted_lie_basis_of_spectral_condition → growth_subalgebra.valuation_polynomial_reduction_1 → differential_integrality_property → hypersurface_valuation_condition → coordinate_field_generation
def differential_valuation_hypothesis : Prop := root_coroot_span → polynomial_method_hypothesis
def differential_valuation_criterion : Prop := root_coroot_span → intermediate_field_valuation_extension_property → linear_relations_analytic_matrix_condition
def differential_valuation_property_1 : Prop := growth_subalgebra.witt_coordinate_lift_condition → valuation_regularity_condition
def differential_polynomial_condition_26 : Prop := root_coroot_span → linear_relations_analytic_matrix_condition → dedekind_ideal_property → polynomial_method_hypothesis → polynomial_witness_bound → ArithmeticAnalyticParametrization → intermediate_field_valuation_extension_property → E.integral_differential_tensor_lattice → continuous_differential_condition_4
def differential_valuation_bound_3 : Prop := root_coroot_span → linear_relations_analytic_matrix_condition → dedekind_ideal_property → valuation_regularity_condition → continuous_differential_condition_4 → valuation_extension_assumption
def valuation_derivation_condition_1 : Prop := root_coroot_span → differential_valuation_condition_5 → intermediate_field_valuation_extension_property → polynomial_method_hypothesis → analytic_lipschitz_on_inner_domain → ArithmeticAnalyticParametrization → differential_valuation_condition_4 ∧ (coordinate_field_generation → analytic_differential_criterion)
def integral_differential_condition_8 : Prop := differential_integrality_property → coordinate_field_generation → differential_valuation_condition_5 → intermediate_field_valuation_extension_property → saturated_subfield_valuation_obstruction → analytic_lipschitz_on_inner_domain → root_coroot_span → polynomial_method_hypothesis → polynomial_witness_bound → ArithmeticAnalyticParametrization → continuous_differential_condition_4 → valuation_extension_assumption → valuation_differential_condition_5 → differential_span_height_comparison → cocharacter_analytic_continuation
def valuation_derivation_hypothesis : Prop := differential_integrality_property → intermediate_field_valuation_extension_property → root_coroot_span → weighted_pullback_formula
def integral_derivative_property : Prop := differential_integrality_property → polynomial_group_condition → polynomial_system_condition_28 → bounded_symmetric_polynomial_square_root → weighted_pullback_formula → differential_valuation_condition_5 → intermediate_field_valuation_extension_property → root_coroot_span → continuous_differential_condition_4 → valuation_regularity_condition → differential_valuation_condition_4 → analytic_differential_criterion → cocharacter_analytic_continuation → galois_label_integrality_condition → siegel_family_number_field_valuation_condition → differential_integrality_condition_2
def even_theta_independence_of_integrality_comparison : Prop := differential_integrality_property → intermediate_field_valuation_extension_property → root_coroot_span → analytic_differential_criterion → cocharacter_analytic_continuation → differential_integrality_condition_2 → galois_label_integrality_condition → even_theta_independence
def valuation_derivation_criterion : Prop := unlikely_intersection_height_bound_3 → special_locus_height_condition → valuation_regularity_condition → ∀ S, theta_relation_condition_2 S
def valuation_derivation_bound_1 : Prop := weight_submonoid → exists_common_zero_with_prescribed_values
def polynomial_filtration_condition_2 : Prop := ∀ S, valuation_extension_assumption → analytic_differential_criterion → even_theta_independence → theta_relation_condition_2 S → theta_valuation_condition S → differential_valuation_condition_3 → analytic_continuation_hypothesis → valuation_subring_cover_condition → intermediate_field_valuation_condition_73 → analytic_map_differential_bound → valuation_frame_condition_3 → even_theta_size_condition S

end finite_scale_index.polynomial_differentiation_condition_1

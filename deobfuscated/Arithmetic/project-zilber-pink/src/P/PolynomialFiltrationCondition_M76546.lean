import P.SeparatingFormFamily_M23661
import P.NumberFieldCoordinateConditions_M89191
import P.FiniteReductionBounds_M39514

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.ArithmeticPolynomials_9
open finite_scale_index finite_scale_index.IsHypersurfacePresentation MvPolynomial IntegralExtensionTheory
open SiegelGeometry (HomogeneousEliminationData)
open PolynomialMatrix_4 (is_relative_polynomial_zero_locus)

section
variable (D : IsHypersurfacePresentation) {r : ℕ} (θ' : Fin r → DifferentialGeneratingSystem D.L D.y₀ → ℂ)
def matrix_transform_compatible (K : Set ℂ) (U : Set (complex_coordinate_condition D.n ℝ)) : Prop := ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) → ∀ y ∈ U, ∃ y' ∈ U,
  (σ ∘ ·) '' con_100 D.L D.y₀ θ' {y} = con_100 D.L D.y₀ θ' {y'}
def polynomial_approximation_bound (M : ℕ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop := ∀ Λ, D.norm_kronecker_eq_mul M ≤ Λ → Λ ≤ D.norm_kronecker_eq_mul 1 → ∀ U (w d e : ℕ) (K : IntermediateField ℚ ℂ),
  0 < e → complex_intermediate_field_bound d K → CutOutInWeight_1 D.L D.y₀ Λ w U → matrix_transform_compatible D θ' K U → subgroup_growth_condition D.L D.y₀ Λ θ' K (C w e * (d : ℝ) ^ (1 / (e : ℝ))) ((C w 1 * d : ℝ) ^ κ) U
end
def scalar_extension_hypothesis : Prop := ∀ (B κ : Type) (X : Set B) (θ : B → κ → ℂ) (K : Subfield ℂ) δ V, Countable K → is_relative_polynomial_zero_locus X θ Set.univ δ V →
  (∀ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) → ∀ y ∈ V, ∃ y' ∈ V, HomogeneousEliminationData (σ ∘ θ y) (θ y')) → is_relative_polynomial_zero_locus X θ K δ V
def complexity_derivative_condition : Prop := indexed_box_principle fun D M κ _ θ => ∀ r θ' Θ k l a (ξ : ℂ) b C infinite_place_bounds_1, HomogeneousConePresentation D (r := r) θ θ' Θ k l a → 16 ≤ b → Fintype.card κ ≤ b → r ≤ b →
  k ≤ b → is_dependent_over_set b ξ → (∀ m i, (a m).coeff i ∈ IntermediateField.adjoin ℚ {ξ}) →
  (∀ σ : ℂ ≃+* ℂ, σ ξ = ξ → ∀ y ∈ D.X, ∃ y' ∈ D.X, HomogeneousEliminationData (σ ∘ θ y) (θ y')) → analytic_hypersurface_estimate D M θ ξ C infinite_place_bounds_1 →
    polynomial_approximation_bound D θ' M (fun w e => exists_ring_maps_with_nilpotent_images 3 b * (C w (b * e) + C w 1 + 1) ^ b) infinite_place_bounds_1
def smoothness_condition : Prop := ∀ (D : IsHypersurfacePresentation) M s r θ' ζ b₀ b C C' κ, 0 < M → 3 ∣ M → ProjectiveImageCriterion D.L D.y₀ (r := r) θ' M s ζ → uniform_size_condition D 1 b₀ →
  (s * M ^ D.n ^ 2).factorial + 2 ^ s * s + (D.n * b₀ + D.n + 1) ^ (s + 1) ≤ b → 0 < κ → polynomial_approximation_bound D θ' M C κ →
  (∀ δ e, b ^ 2 * C (b ^ 3 * δ) e ≤ C' δ e) → uniform_complex_degree_bound D.L D.y₀ θ' M s ζ C' κ
def uniform_polynomial_approximation : Prop := ∀ (D : IsHypersurfacePresentation) (κ : Type) [Fintype κ] r θ θ' Θ k l a b S, HomogeneousConePresentation D (κ := κ) (r := r) θ θ' Θ k l a → ContainsSpecialLinear_1 b → Fintype.card κ ≤ b →
  r ≤ b → l ≤ b → (∀ m, ZeroFreePolydisc b (a m)) → bounded_automorphy_condition b (· ∈ PeriodGrowthBounds D.X θ) → Q.FiniteReductionBounds b D.X θ S → has_bounded_height_1 D.L D.y₀ θ' (A 60 b) S
def general_type_finite_sup_condition : Prop := ∀ (D : IsHypersurfacePresentation) M Γ, 0 < M → is_arithmetic_subgroup D.L D.y₀ Γ → ∀ S V W, domain_pair_condition D.L D.y₀ Γ V W →
  IsLeast {S | dyadic_derivation_condition D.L D.y₀ Γ S ∧ W ⊆ S} S → ValuationExtensionWithFrame D.L D.y₀ Γ W (V ∩ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) S)
def intermediate_field_matrix_condition_2 : Prop := ∀ n (L : IntegralLieBracket n), ∀ J ∈ homogeneous_system_of_integral_extension L, ∀ J' ∈ prime_quotient_substitution_relations L J, ∀ M R r (θ : Fin r → DifferentialGeneratingSystem L J → ℂ) ζ, ProjectiveImageCriterion L J θ M R ζ →
  ∃ θ' : Fin r → DifferentialGeneratingSystem L J' → ℂ, ProjectiveImageCriterion L J' θ' M R ζ ∧ ∀ C k c, uniform_complex_degree_bound L J' θ' M R ζ C k ∧ level_degree_bound L J' θ' M c →
    uniform_complex_degree_bound L J θ M R ζ C k ∧ level_degree_bound L J θ M c
def polynomial_filtration_condition_2 : Prop := F.field_matrix_condition → algebraic_parameter_theta_condition → integral_form_condition → number_field_absolute_value_condition_17 → intermediate_field_matrix_condition_2 → complexity_derivative_condition → smoothness_condition → uniform_polynomial_approximation → general_type_finite_sup_condition → ∀ F, EffectiveMatrixTransfer F → valuation_reduction_principle F → Q.valuation_restriction_neighborhood_condition F → FiltrationBreakpoints

end PolynomialMethods.ArithmeticPolynomials_9

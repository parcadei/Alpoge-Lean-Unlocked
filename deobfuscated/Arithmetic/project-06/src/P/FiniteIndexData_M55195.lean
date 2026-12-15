import P.WeightedNormMulLe_M44174
import P.ArithmeticBoundsOfPrimeData_M49831
import P.SectionDivisibilityRelations_M77135
import P.EvalWeightedHomogeneousScale_M41776
import P.ProjectiveImageCriterion_M60333
import P.LogarithmicFieldHeight_M88203
import P.LogarithmicBoundCondition_M92321

noncomputable section
namespace w_arith.AllDegreesForm_1.height_bound_with_error
open MvPolynomial NumberField Module Height w_arith.V translated_modular_norm
open AbcStatement_1 (ht)
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)
open w_arith.V.ArithmeticReduction (AdmissiblePolynomialFamily framed_exponent_bounds_1)
open w_arith.V.has_negligible_height (Fra_100 eval_weighted_homogeneous_scale polynomial_congruence_mod_ideal ideal_elimination_condition Dominates_1)

def number_field_bound (B : ℕ) (F : Type) [Field F] [NumberField F] : ℝ := (1 + Real.log (finrank ℚ F)) ^ B + log_discriminant F

def invariant_family_growth {γ σ ν ζ φ : Type} (𝒜 : SeparatingFormFamily γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (e : ℕ) (δ C : ℝ) : Prop :=
  ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F]
    (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
    number_field_bound B F ≤ ρ * J → graded_configuration_bound I c → (∀ g, ht (c g) ≤ ρ * J) → (∀ l, ht (t l) ≤ C * J) →
    ht ϑ ≤ C * J → eval_nested_mv_polynomial c t 𝒜.D ≠ 0 → eval_polynomial_mv_polynomial c t ϑ 𝒜.W = 0 → (∀ f, eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) ≠ 0) →
    (∀ (w : FinitePlace F) i, w (eval_polynomial_mv_polynomial c t ϑ (𝒜.z (b w) i) / eval_nested_mv_polynomial c t 𝒜.D) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (eval_polynomial_mv_polynomial c t ϑ (𝒜.z (a v) i) / eval_nested_mv_polynomial c t 𝒜.D) ≤ 1) →
    δ * finrank ℚ F * J ≤ place_selection_height (fun f => eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D) a b →
    bounded_field_coordinates e (r * J) fun l => t (.inl l)

def nat_predicate_condition (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : SeparatingFormFamily γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e : ℕ), q 𝒜.W.natDegree → 0 < n → 𝒜.IsIntegralPlanePresentation I → 𝒜.lift_compatibility I n k e →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, invariant_family_growth 𝒜 I e δ C

def placewise_absolute_value_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ) (A : ℕ), 0 < A →
  (Function.support n).Finite → (∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) →
  ∃ (u : 𝓞 F) (S : Finset (FinitePlace F)), u ≠ 0 ∧ lie_hom_of_commutator u ≤ 3 * (∑ᶠ w, n w) / finrank ℚ F + 2 * logarithmic_field_height F ∧
    (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
    (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
    ∑ w ∈ S, -Real.log (w (u : F)) ≤ 2 * (∑ᶠ w, n w) / A

def intermediate_field_bound_8 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : InfinitePlace F → ℝ), (∀ w, 0 ≤ n w) →
  ∃ u : F, ht u ≤ (∑ w : InfinitePlace F, w.mult * n w) / finrank ℚ F + 4 * logarithmic_field_height F ∧
    ∀ w : InfinitePlace F, n w + 1 ≤ -Real.log (w u) ∧ -Real.log (w u) ≤ n w + 3

def archimedean_bound_4 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ProjectiveImageCriterion γ s Φ B) (l D c W A : ℕ), 0 < A →
  ∀ (F : Type) [Field F] [NumberField F] (v : Φ → F) (a : InfinitePlace F → B) (b : FinitePlace F → B),
    (∀ g, v g * v (𝓜.inv g) = 1) →
    ∃ (u : Bool → Fˣ) (a' : InfinitePlace F → AdmissiblePolynomialFamily Φ B s) (b' : FinitePlace F → AdmissiblePolynomialFamily Φ B s),
      (∀ j, ht (u j : F) ≤ 3 * ∑ f, ht (v f) + 4 * logarithmic_field_height F) ∧
      (∀ w, (a' w).BoundedAdjointLattice l c W A ∧ ∀ i, w ((a' w).tower_1 𝓜 v u i) ≤ 1) ∧
      (∀ w, (b' w).BoundedAdjointLattice l c W A ∧ ∀ i, w ((b' w).tower_1 𝓜 v u i) ≤ 1) ∧
      l * adelic_height (fun β => (v (𝓜.normalized_coordinate_ratio β))⁻¹) (fun β i => v (𝓜.fr β i)) a b - (D + c + s) * ∑ f, logHeight₁ (v f) -
        W * (3 * (∑ f, logHeight₁ (v f)) / A + 3 * finrank ℚ F) ≤
        place_selection_height (fun κ : AdmissiblePolynomialFamily Φ B s => κ.local_exponent_sum_sub_correction 𝓜 l D v u) a' b'

def prime_data_arithmetic_polynomial_condition : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ProjectiveImageCriterion γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    projective_ideal_condition 𝓜 I → projective_ideal_condition_1 𝓜 I → ∀ n k : ℕ, 0 < n → ∀ C : ℝ, ∃ e : ℕ,
    ∀ (𝒞 : Set (AdmissiblePolynomialFamily Φ B s)) (l D p₀ : ℕ) (C' : ℝ), 𝒞.Finite → framed_exponent_bounds_1 𝓜 I 𝒞 l D n k p₀ →
    ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B' : ℕ, ∀ (F : Type) [Field F] [NumberField F]
      (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
      (a : InfinitePlace F → AdmissiblePolynomialFamily Φ B s) (b : FinitePlace F → AdmissiblePolynomialFamily Φ B s),
      number_field_bound B' F ≤ ρ * J → graded_configuration_bound I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
      (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) → eval_nested_mv_polynomial c t 𝓜.dl ≠ 0 → eval_polynomial_mv_polynomial c t ϑ 𝓜.W = 0 →
      (∀ f, eval_nested_mv_polynomial c t 𝓜.dl * v f = eval_polynomial_mv_polynomial c t ϑ (𝓜.el f)) →
      (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).tower_1 𝓜 v u i) ≤ 1) → (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).tower_1 𝓜 v u i) ≤ 1) →
      finrank ℚ F * J ≤ place_selection_height (fun κ : AdmissiblePolynomialFamily Φ B s => κ.local_exponent_sum_sub_correction 𝓜 l D v u) a b → bounded_field_coordinates e (r * J) t

def admissible_number_field_degrees : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ProjectiveImageCriterion γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    0 < s → projective_ideal_condition 𝓜 I → projective_ideal_condition_1 𝓜 I →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ, ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B' : ℕ, ∀ (F : Type) [Field F] [NumberField F]
      (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F), number_field_bound B' F ≤ ρ * J →
      graded_configuration_bound I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) →
      eval_nested_mv_polynomial c t 𝓜.dl ≠ 0 → eval_polynomial_mv_polynomial c t ϑ 𝓜.W = 0 → (∀ f, eval_nested_mv_polynomial c t 𝓜.dl * v f = eval_polynomial_mv_polynomial c t ϑ (𝓜.el f)) →
      ∀ a b, δ * finrank ℚ F * J ≤ adelic_height (fun β => (v (𝓜.normalized_coordinate_ratio β))⁻¹) (fun β i => v (𝓜.fr β i)) a b →
        bounded_field_coordinates e (r * J) t

def FiniteIndexData : Prop := ∀ (X : FieldWithFinitelyGeneratedSubfield), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β i, ξ β i ≠ 0) → (∀ β, der_108 X.D (ξ β) ≠ 0) →
    ∃ S G : Finset X.K, (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ (∀ i, X.T i ∈ G) ∧ ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ,
      ∀ c > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B' : ℕ, ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint X.K F) (J : ℝ),
        (∀ g ∈ G, g ∈ z.A) → number_field_bound B' F ≤ ρ * J → (∀ y ∈ S, ht (z.val y) ≤ ρ * J) →
        (∀ g ∈ G, ht (z.val g) ≤ C * J) → ∀ a b,
        δ * finrank ℚ F * J ≤ adelic_height (fun β => z.val (der_108 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
        bounded_field_coordinates e (c * J) fun i => z.val (X.T i)

section Descent
variable {P : AbcStatement_1.Pair} (𝒰 : Fra_100 P)
def coset_condition_genus (ε ρ : ℝ) (B : ℕ) {F : Type} [Field F] [NumberField F] (z : FieldValuedPoint P.K F) : Prop :=
  number_field_bound B F ≤ ρ * eval_weighted_homogeneous_scale P z ∧ ∃ a b, ε * logHeight (fun i => z.val (P.x i)) <
    adelic_height (fun β => z.val (P.der_117 (𝒰.u β))) (fun β i => z.val (𝒰.u β i)) a b
def standard_monomial_relation_1 (ε : ℝ) {γ : Type} (I : Ideal (MvPolynomial (γ ⊕ 𝒰.sta_100) ℤ)) (h : MvPolynomial (γ ⊕ 𝒰.sta_100) ℤ) : Prop :=
  ∃ G : Finset P.K, ∃ ρ > (0 : ℝ), ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint P.K F) (c : γ → F),
    (∀ g ∈ G, g ∈ z.A) → (∀ j, ht (c j) ≤ ρ * eval_weighted_homogeneous_scale P z) → polynomial_congruence_mod_ideal I h c (fun i => z.val (𝒰.gen i)) →
    ¬ coset_condition_genus 𝒰 ε ρ B z
def absolute_value_distribution_condition (ε : ℝ) (s : ℕ) : Prop :=
  ∀ (γ : Type) [Fintype γ] (I : Ideal (MvPolynomial (γ ⊕ 𝒰.sta_100) ℤ)) (h : MvPolynomial (γ ⊕ 𝒰.sta_100) ℤ),
    ideal_elimination_condition I h s → standard_monomial_relation_1 𝒰 ε I h
end Descent

def admissible_degree_set : Prop := ∀ (P : AbcStatement_1.Pair) (𝒰 : Fra_100 P), ∀ ε > (0 : ℝ), ∀ (γ : Type) [Fintype γ]
  (X : FieldWithFinitelyGeneratedSubfield) (c : γ → X.K) (ι : P.K →+* X.K) (T₀ : Fin X.s → P.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) → X.T = ι ∘ T₀ →
  IntermediateField.adjoin ℚ (Set.range (Sum.elim c (ι ∘ 𝒰.gen))) = ⊤ →
    ∃ (G₀ : Finset P.K) (G : Finset X.K) (e : ℕ), ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B : ℕ,
      ∀ (F : Type) [Field F] [NumberField F] (z₀ : FieldValuedPoint P.K F) (z : FieldValuedPoint X.K F),
        (∀ g ∈ G₀, g ∈ z₀.A) → (∀ g ∈ G, g ∈ z.A) → (∀ i, z.val (ι (𝒰.gen i)) = z₀.val (𝒰.gen i)) →
        (∀ j, ht (z.val (c j)) ≤ ρ * eval_weighted_homogeneous_scale P z₀) → coset_condition_genus 𝒰 ε ρ B z₀ →
          bounded_field_coordinates e (η * eval_weighted_homogeneous_scale P z₀) fun i => z.val (X.T i)
def absolute_value_degree_condition : Prop := ∀ (P : AbcStatement_1.Pair) (𝒰 : Fra_100 P), ∀ ε > (0 : ℝ), ∀ s : ℕ,
  absolute_value_distribution_condition 𝒰 ε s → ∀ (γ : Type) [Fintype γ] (I : Ideal (MvPolynomial (γ ⊕ 𝒰.sta_100) ℤ))
    (h : MvPolynomial (γ ⊕ 𝒰.sta_100) ℤ), I.IsPrime → Dominates_1 I 𝒰.gen → h ∉ I → ideal_elimination_condition I h (s + 1) →
      ∃ h' ∉ I, standard_monomial_relation_1 𝒰 ε I h'
def uniform_degree_set_bound : Prop := ∀ (P : AbcStatement_1.Pair) (𝒰 : Fra_100 P), ∀ ε > (0 : ℝ), ∀ s : ℕ, absolute_value_distribution_condition 𝒰 ε s
def admissible_error_bound : Prop := ∀ (P : AbcStatement_1.Pair) (B : Type) [Fintype B] (u : B → Fin P.n → P.K),
  (∀ β i, u β i ≠ 0) → (∀ β, P.der_117 (u β) ≠ 0) → ∀ ε > (0 : ℝ),
    ∃ (G : Finset P.K) (B' : ℕ), ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint P.K F), (∀ g ∈ G, g ∈ z.A) →
      (∀ q : ℚ, (q : P.K) ∈ z.A) → ∀ a b,
        adelic_height (fun β => z.val (P.der_117 (u β))) (fun β i => z.val (u β i)) a b ≤
          ε * logHeight (fun i => z.val (P.x i)) + finrank ℚ F * recursive_complexity_bound B' F

def number_field_extension_condition_5 : Prop := ∀ (F : Type) [Field F] [NumberField F], number_field_bound 1 F = logarithmic_field_height F ∧
  ∀ B : ℕ, 1 ≤ number_field_bound B F ∧ recursive_complexity_bound B F = B * number_field_bound B F ∧ ∀ B', B ≤ B' → number_field_bound B F ≤ number_field_bound B' F
def separated_basis_arithmetic_scheme_condition : Prop := SeparatingFormFamily.root_derivative_power_sum_in_coefficients → SeparatingFormFamily.polynomial_identity_condition → SeparatingFormFamily.exists_filtered_singular_etale_chart → nat_predicate_condition (· = 1) →
  nat_predicate_condition fun _ => True
def absolute_value_reduction : Prop := fractional_ideal_approximation_at_infinity → placewise_absolute_value_bound
def log_bound_of_ideal_estimate : Prop := integral_basis_linear_independence_condition → intermediate_field_bound_8
def archimedean_bound_of_absolute_value_conditions : Prop := ArithmeticReduction.etale_chart_absolute_value_condition → ArithmeticReduction.finite_place_eq_norm_zpow_of_ne_zero → ArithmeticReduction.absolute_value_condition_44 → placewise_absolute_value_bound → intermediate_field_bound_8 →
  archimedean_bound_4
def arithmetic_polynomial_of_local_congruence : Prop := number_field_extension_condition_5 → local_taylor_congruence.exists_filtered_scaled_etale_chart → ArithmeticReduction.nested_polynomial_ratio_representation → ArithmeticReduction.etale_chart_absolute_value_condition →
  (nat_predicate_condition fun _ => True) → prime_data_arithmetic_polynomial_condition
def intermediate_field_hypothesis : Prop := number_field_extension_condition_5 → ArithmeticReduction.framed_exponent_bounds_of_projective_ideal → prime_data_arithmetic_polynomial_condition → ArithmeticReduction.number_field_absolute_value_condition_76 → archimedean_bound_4 → admissible_number_field_degrees
def specialization_condition_2 : Prop := number_field_extension_condition_5 → ParametricPolynomialPresentation.exponent_growth_condition → admissible_number_field_degrees → FiniteIndexData
def admissible_degree_set_of_finite_index : Prop := number_field_extension_condition_5 → has_negligible_height.adjoin_specialization_height_bound → has_negligible_height.log_height_coord_le_of_first_eq_one → has_negligible_height.weighted_eval_absolute_value_condition →
  InjectiveCommutingContraction → FiniteIndexData → admissible_degree_set
def absolute_value_degree_of_admissible_degrees : Prop := number_field_extension_condition_5 → has_negligible_height.field_valued_point_of_relations → has_negligible_height.algebraicity_under_specialization_off_zero →
  has_negligible_height.absolute_height_hypothesis → has_negligible_height.field_presentation_exists → admissible_degree_set → absolute_value_degree_condition
def uniform_degree_bound_of_absolute_value_degree : Prop := number_field_extension_condition_5 → absolute_value_degree_condition → uniform_degree_set_bound
def linear_admissible_error_bound : Prop := number_field_extension_condition_5 → has_negligible_height.adjoin_specialization_height_bound → has_negligible_height.log_height_coord_le_of_first_eq_one → has_negligible_height.height_approximation_condition_1 → uniform_degree_set_bound →
  admissible_error_bound
def real_log_bound_of_vojta_and_ratio_bounds : Prop := dedekind_factorial_bound_context_condition → AffineRatioCover.invariant_family_of_regular_differentials → AffineRatioCover.projective_image_arithmetic_polynomial_condition → AffineRatioCover.number_field_polynomial_bound_10 →
  AffineRatioCover.arithmetic_mv_polynomial_condition_1 → admissible_error_bound → real_log_bound_condition_1
def field_tower_condition_3 : Prop := complexity_le_factorial_discriminant_bound → real_log_bound_condition_1 → logarithmic_bound_condition_3

end w_arith.AllDegreesForm_1.height_bound_with_error

module
public import P.ExistsAlgClosedValuationExtension_M83298

@[expose] public section

noncomputable section
namespace w_arith.V.weighted_order_bound.MatrixImplicationChain
open Module AbcStatement_1 Filter w_arith.V.weighted_order_bound.directional_derivative_nonneg_criterion w_arith.V.weighted_order_bound.is_surjective_mod_prime

section
variable {K : Type} [Field K] [CharZero K]
def exists_eventual_affine_exponent {m : ℕ} (u : Fin m → Derivation ℚ K K) : Module.End ℚ K := (List.ofFn fun j => (u j : K →ₗ[ℚ] K)).prod
def differential_operator_span {r : ℕ} (v : Fin r → Derivation ℚ K K) (m : ℕ) : Submodule K (K →ₗ[ℚ] K) :=
  Submodule.span K {φ | ∃ j < m, ∃ a : Fin j → Fin r, φ = exists_eventual_affine_exponent (v ∘ a)}
def exists_joint_modular_model {n k : ℕ} (t : Fin n → K) (a : Fin n → Fin k) : K := ∏ j, t j ^ (a j : ℕ)
def derivations_and_finite_family_condition {r : ℕ} {τ : Type} [Fintype τ] (v : Fin r → Derivation ℚ K K) (x : τ → K) : Prop :=
  ∀ c : τ → K, (∀ l a, v a (c l) = 0) → ∑ l, c l * x l = 0 → c = 0
end

def polynomial_family_condition : Prop := ∀ (𝒮 : SmoothHomogeneousPresentation) (X : MonicPolynomialSystem 𝒮) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.rational_derivation_family_condition v → ∃ v' : Fin r → Derivation ℚ X.K X.K, X.SeparatedBasisData v' ∧
    Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v) ∧ ∀ a b, ⁅v' a, v' b⁆ = 0

def derivation_bound_of_eq_span : Prop := ∀ (𝒮 : SmoothHomogeneousPresentation) (X : MonicPolynomialSystem 𝒮) (Φ : Finset X.K) (r : ℕ)
  (v v' : Fin r → Derivation ℚ X.K X.K) (μ : ℝ), X.SeparatedBasisData v →
  Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v) → X.derivation_bound_condition Φ v μ → X.derivation_bound_condition Φ v' μ

def joint_modular_model_polynomial_relation : Prop := ∀ (K : Type) [Field K] [CharZero K] (r m : ℕ) (v : Fin r → Derivation ℚ K K)
  (c : Fin m → Fin r → K) (g : K), (exists_eventual_affine_exponent fun j => ∑ a, c j a • v a) ∘ₗ LinearMap.mulLeft ℚ g -
    g • ∑ a : Fin m → Fin r, (∏ j, c j (a j)) • (exists_eventual_affine_exponent (v ∘ a) : K →ₗ[ℚ] K) ∈ differential_operator_span v m

def polynomial_reduction_condition : Prop := ∀ (K : Type) [Field K] [CharZero K] (r : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ]
  (v : Fin r → Derivation ℚ K K) (x : τ → K), derivations_and_finite_family_condition v x →
    ∃ (m : τ → ℕ) (a : ∀ b, Fin (m b) → Fin r), (Matrix.of fun b l => exists_eventual_affine_exponent (v ∘ a b) (x l)).det ≠ 0

def polynomial_family_condition_15 : Prop := ∀ (𝒮 : SmoothHomogeneousPresentation) (X : MonicPolynomialSystem 𝒮) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.SeparatedBasisData v → ¬ X.genus_indexed_derivation_family_condition v →
    ∃ t : Fin (r + 1) → X.K, (∀ j, t j ≠ 0) ∧ ∀ k, derivations_and_finite_family_condition v (exists_joint_modular_model (k := k) t)

def bounded_polynomial_representation_of_derivatives : Prop := ∀ (𝒮 : SmoothHomogeneousPresentation) (X : MonicPolynomialSystem 𝒮) (r n : ℕ) (v : Fin r → Derivation ℚ X.K X.K) (t : Fin n → X.K),
  X.SeparatedBasisData v → ∃ (N C : ℕ) (G : Fin N → X.K), ∀ (k m : ℕ) (a : Fin m → Fin r) (b : Fin n → Fin k),
    ∃ P : MvPolynomial (Fin N) X.κ, P.totalDegree ≤ C * (k + m) ∧ MvPolynomial.aeval G P = exists_eventual_affine_exponent (v ∘ a) (exists_joint_modular_model t b)

def reduction_polynomial_relation_condition : Prop := ∀ (𝒮 : SmoothHomogeneousPresentation) (X : MonicPolynomialSystem 𝒮) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
  (t : Fin (r + 1) → X.K) (A : ℕ), X.SeparatedBasisData v → (∀ a b, ⁅v a, v b⁆ = 0) →
    ∃ (k : ℕ) (y : (Fin (r + 1) → Fin k) → 𝒮.𝔸.L), y ≠ 0 ∧
      (∀ᶠ i in 𝒮.U, ∀ w b, rational_place_norm w (𝒮.𝔸.val i (y b)) ≤ bound 𝒮 (-k) i w) ∧
      ∀ m < A * k, ∀ a : Fin m → Fin r, ∑ b, y b * X.ι (exists_eventual_affine_exponent (v ∘ a) (exists_joint_modular_model t b)) = 0

def derivation_coordinate_condition_1 : Prop := ∀ (𝒮 : SmoothHomogeneousPresentation) (X : MonicPolynomialSystem 𝒮) (Φ : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
  (μ : ℝ), X.PrimePowerFiberScaling Φ → X.SeparatedBasisData v → (∀ Φ', X.PrimePowerFiberScaling Φ' → Φ ⊆ Φ' → X.derivation_bound_condition Φ' v μ) → ∀ η > (0 : ℝ),
    ∃ Φ₁, X.PrimePowerFiberScaling Φ₁ ∧ Φ ⊆ Φ₁ ∧ ∀ Φ', X.PrimePowerFiberScaling Φ' → Φ₁ ⊆ Φ' → X.compact_chart_density_gluing Φ' (X.derivation_eval_quotient v) ≤ X.compact_chart_density_gluing Φ₁ (X.derivation_eval_quotient v) + η

def polynomial_support_condition : Prop := ∀ (𝒮 : SmoothHomogeneousPresentation) (X : MonicPolynomialSystem 𝒮) (Φ S : Finset X.K) (r m : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.PrimePowerFiberScaling Φ → X.SeparatedBasisData v → ∃ (Φ' : Finset X.K) (c : (Fin r → X.K) → Matrix (Fin r) (Fin r) X.K),
    X.PrimePowerFiberScaling Φ' ∧ Φ ⊆ Φ' ∧ ∀ᶠ i in 𝒮.U, ∀ w, ∃ f : Fin r → X.K, (∀ k, f k ∈ Φ ∧ X.parametrization_support_condition i w (f k)) ∧
      c f * (Matrix.of fun a k => v a (f k) / f k) = 1 ∧ ∀ x ∈ S, rational_place_norm w (𝒮.𝔸.val i (X.ι x)) ≤ 1 →
        ∀ a : Fin m → Fin r, rational_place_norm w (𝒮.𝔸.val i (X.ι (exists_eventual_affine_exponent (fun j => ∑ b, c f (a j) b • v b) x))) *
          hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (exists_complementary_rank_minor X Φ (derivation_coordinates X v) i w) ^ 2 ^ m ≤ hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (exists_complementary_rank_minor X Φ' (derivation_coordinates X v) i w) ^ 2 ^ m

def binary_polynomial_growth : Prop := ∀ (𝒮 : SmoothHomogeneousPresentation) (X : MonicPolynomialSystem 𝒮) (n : ℕ) (t : Fin n → X.K), (∀ j, t j ≠ 0) → ∃ H : ℝ,
  ∀ (Φ : Finset X.K) (r k m : ℕ) (v : Fin r → Derivation ℚ X.K X.K) (lam : ℝ) (y : (Fin n → Fin k) → 𝒮.𝔸.L),
    X.PrimePowerFiberScaling Φ → X.SeparatedBasisData v → (∀ Φ', X.PrimePowerFiberScaling Φ' → Φ ⊆ Φ' → X.derivation_bound_condition Φ' v (-lam)) →
    (∀ᶠ i in 𝒮.U, ∀ w b, rational_place_norm w (𝒮.𝔸.val i (y b)) ≤ bound 𝒮 (-k) i w) →
    (∀ j < m, ∀ a : Fin j → Fin r, ∑ b, y b * X.ι (exists_eventual_affine_exponent (v ∘ a) (exists_joint_modular_model t b)) = 0) →
    (∃ a : Fin m → Fin r, ∑ b, y b * X.ι (exists_eventual_affine_exponent (v ∘ a) (exists_joint_modular_model t b)) ≠ 0) → m * lam ≤ k * H

def polynomial_family_of_lift : Prop := arithmetic_field_extension_condition → polynomial_family_condition
def polynomial_system_hypothesis_3 : Prop := arithmetic_field_extension_condition → polynomial_family_condition_15
def number_field_extension_of_elimination : Prop := ded_100 → UniformBoxBounds → bounded_polynomial_representation_of_derivatives → reduction_polynomial_relation_condition
def polynomial_relation_criterion_7 : Prop := ded_100 → AbsoluteValueExtensionLaws → normalized_derivation_height_limit → prime_abs_condition → derivation_coordinate_condition_1
def polynomial_support_of_lift : Prop := ded_100 → AbsoluteValueExtensionLaws → normalized_derivation_height_limit → polynomial_support_condition
def polynomial_degree_condition_65 : Prop := ded_100 → AbsoluteValueExtensionLaws → normalized_derivation_height_limit → prime_abs_condition → joint_modular_model_polynomial_relation → derivation_coordinate_condition_1 → polynomial_support_condition →
  binary_polynomial_growth
def field_extension_of_theta_locus : Prop := polynomial_family_condition → derivation_bound_of_eq_span → polynomial_reduction_condition → polynomial_family_condition_15 →
  reduction_polynomial_relation_condition → binary_polynomial_growth → number_field_extension_condition_15

theorem uniform_polynomial_bounds_of_integrality (values : ded_100) (eventually_uniform_galois_estimate : UniformBoxBounds) (expansion : arithmetic_field_extension_condition)
    (exists_finsupp_finite_place_exponents : AbsoluteValueExtensionLaws) (prime_absolute_value_condition_5 : normalized_derivation_height_limit) (sum : prime_abs_condition) (span : derivation_bound_of_eq_span) (leading : joint_modular_model_polynomial_relation)
    (wronskian : polynomial_reduction_condition) (degree : bounded_polynomial_representation_of_derivatives) (commuting : polynomial_family_of_lift)
    (independent : polynomial_system_hypothesis_3) (small : number_field_extension_of_elimination) (stationary : polynomial_relation_criterion_7)
    (evaluation_at_injective_places : polynomial_support_of_lift) (order : polynomial_degree_condition_65) (complex_matrix_reduction_consequences : field_extension_of_theta_locus) : number_field_extension_condition_15 :=
  complex_matrix_reduction_consequences (commuting expansion) span wronskian (independent expansion) (small values eventually_uniform_galois_estimate degree)
    (order values exists_finsupp_finite_place_exponents prime_absolute_value_condition_5 sum leading (stationary values exists_finsupp_finite_place_exponents prime_absolute_value_condition_5 sum) (evaluation_at_injective_places values exists_finsupp_finite_place_exponents prime_absolute_value_condition_5))

end w_arith.V.weighted_order_bound.MatrixImplicationChain

module
public import P.UniformBoxBounds_M87300
public import P.AbsoluteValueExtensionPoint_M73884

@[expose] public section

noncomputable section
namespace w_arith.V.weighted_order_bound.chart_gluing_field_extension_condition
open NumberField Filter bombieri_lang_height_hypothesis directional_derivative_nonneg_criterion

def local_derivation_log_sum_bound : Prop := ∀ (𝒮 : SmoothHomogeneousPresentation) (X : MonicPolynomialSystem 𝒮) (Φ : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.PrimePowerFiberScaling Φ → X.SeparatedBasisData v → ∃ C : ℝ, ∀ᶠ i in 𝒮.U,
    (∀ w, 0 < X.local_derivation_bound_1 Φ (X.derivation_eval_quotient v) i w ∧
      (∃ f : Fin r → X.K, (∀ k, f k ∈ Φ ∧ X.parametrization_support_condition i w (f k)) ∧ der_108 v f ≠ 0 ∧
        X.local_derivation_bound_1 Φ (X.derivation_eval_quotient v) i w = rational_place_norm w (𝒮.𝔸.val i (X.ι (der_108 v f)))) ∧
      ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ ∧ X.parametrization_support_condition i w (f k)) →
        rational_place_norm w (𝒮.𝔸.val i (X.ι (der_108 v f))) ≤ X.local_derivation_bound_1 Φ (X.derivation_eval_quotient v) i w) ∧
    (Function.support fun w => Real.log (X.local_derivation_bound_1 Φ (X.derivation_eval_quotient v) i w)).Finite ∧
    |∑ᶠ w, Real.log (X.local_derivation_bound_1 Φ (X.derivation_eval_quotient v) i w)| ≤ C * 𝒮.J i

def rational_log_product_formula_and_height_bound : Prop := ∀ x : ℚ, x ≠ 0 → (Function.support fun w => Real.log (rational_place_norm w x)).Finite ∧
  ∑ᶠ w, Real.log (rational_place_norm w x) = 0 ∧ ∑ᶠ w, |Real.log (rational_place_norm w x)| ≤ 2 * AbcStatement_1.ht x

def polynomial_expansion_condition_2 : Prop := ∀ (𝒮 : SmoothHomogeneousPresentation) (X : MonicPolynomialSystem 𝒮),
  (∀ ξ : Fin X.s → X.K, der_108 X.D ξ ≠ 0 → IsTranscendenceBasis X.κ ξ ∧ ∃ E, derivation_coordinates_over_intermediate_field X.κ E ξ) ∧
    ∀ (b : ℕ) (t : Fin b → X.K), AlgebraicIndependent X.κ t → ∃ D, FieldExtensionData.derivation_coordinate_condition X.κ D t

def polynomial_substitution_condition_4 : Prop := ∀ (𝒮 : SmoothHomogeneousPresentation) (X : MonicPolynomialSystem 𝒮) (b r : ℕ) (t : Fin b → X.K)
  (D : Fin b → Derivation ℚ X.K X.K) (v : Fin r → Derivation ℚ X.K X.K), b + r = X.s → FieldExtensionData.derivation_coordinate_condition X.κ D t →
  X.SeparatedBasisData v → (∀ a k, v a (t k) = 0) → ∃ Δ : X.K, Δ ≠ 0 ∧ ∀ (ξ : Fin X.s → X.K) (E : Fin X.s → Derivation ℚ X.K X.K),
    derivation_coordinates_over_intermediate_field X.κ E ξ → ∀ B : Fin b → Fin X.s, Function.Injective B → ∃ B' : Fin r → Fin X.s, ∀ τ : Fin b → X.K,
      (∀ a, τ a ∈ adjoin_coordinates X.κ t) →
      (der_108 D τ * der_108 v (ξ ∘ B')) ^ 2 = (Δ * der_108 X.D ξ * der_108 (E ∘ B) τ) ^ 2

open Classical in
def reduction_polynomial_extension_condition : Prop := ∀ (𝒮 : SmoothHomogeneousPresentation) (X : MonicPolynomialSystem 𝒮) (b : ℕ) (t : Fin b → X.K) (D : Fin b → Derivation ℚ X.K X.K),
  AlgebraicIndependent X.κ t → FieldExtensionData.derivation_coordinate_condition X.κ D t → ∀ 𝒯 : Finset (Fin b → X.K),
  (∀ τ ∈ 𝒯, ∀ a, τ a ∈ adjoin_coordinates X.κ t) → ∀ ε > (0 : ℝ), ∀ᶠ i in 𝒮.U, ∀ τ : Option Nat.Primes → Fin b → X.K,
    (∀ w, τ w ∈ 𝒯 ∧ der_108 D (τ w) ≠ 0) →
    ∑ᶠ w, (Real.log (rational_place_norm w (𝒮.𝔸.val i (X.ι (der_108 D (τ w))))) -
      w.elim 0 fun q => if ∃ k, rational_place_norm w (𝒮.𝔸.val i (X.ι (τ w k))) ≠ 1 then Real.log (q : ℕ) else 0) ≤ ε * 𝒮.J i

open Classical in
def polynomial_elimination_condition_12 : Prop := ∀ (𝒮 : SmoothHomogeneousPresentation) (X : MonicPolynomialSystem 𝒮) (Φ : Finset X.K) (b r : ℕ) (t : Fin b → X.K)
  (D : Fin b → Derivation ℚ X.K X.K) (v : Fin r → Derivation ℚ X.K X.K), X.PrimePowerFiberScaling Φ → b + r = X.s →
  AlgebraicIndependent X.κ t → FieldExtensionData.derivation_coordinate_condition X.κ D t → X.SeparatedBasisData v → (∀ a k, v a (t k) = 0) →
  ∃ (Δ : X.K) (𝒯 : Finset (Fin b → X.K)) (P : Finset (Option Nat.Primes)) (C : ℝ), Δ ≠ 0 ∧
    (∀ τ ∈ 𝒯, ∀ a, τ a ∈ adjoin_coordinates X.κ t) ∧ ∀ᶠ i in 𝒮.U, ∀ w, ∃ τ ∈ 𝒯, der_108 D τ ≠ 0 ∧
      Real.log (X.local_derivation_bound_1 Φ (X.derivation_eval_quotient X.D) i w) + Real.log (rational_place_norm w (𝒮.𝔸.val i (X.ι Δ))) ≤
        Real.log (X.local_derivation_bound_1 Φ (X.derivation_eval_quotient v) i w) + (Real.log (rational_place_norm w (𝒮.𝔸.val i (X.ι (der_108 D τ)))) -
          w.elim 0 fun q => if ∃ k, rational_place_norm w (𝒮.𝔸.val i (X.ι (τ k))) ≠ 1 then Real.log (q : ℕ) else 0) +
        (w.elim 0 fun q => if q ∈ 𝒮.E i then Real.log (q : ℕ) else 0) + if w ∈ P then C else 0

def prime_extension_of_integrality : Prop := ded_100 → arithmetic_field_extension_condition → rational_log_product_formula_and_height_bound → local_derivation_log_sum_bound
def polynomial_expansion_of_lift : Prop := FieldExtensionData.valuation_compatibility_with_absolute_values → polynomial_expansion_condition_2
def multivariate_coefficient_bound : Prop := arithmetic_field_extension_condition → polynomial_substitution_condition_4
def polynomial_extension_of_lift : Prop := number_field_arithmetic_condition_7 → derivation_commutes_with_field_embedding → weighted_jacobian_log_norm_bound → reduction_polynomial_extension_condition
def polynomial_elimination_of_lift : Prop :=
  ded_100 → intermediate_field_condition_76 → local_derivation_log_sum_bound → polynomial_expansion_condition_2 → polynomial_substitution_condition_4 → absolute_value_compatibility_8 → polynomial_elimination_condition_12
def is_sum_of_terms : Prop := ded_100 → local_derivation_log_sum_bound → rational_log_product_formula_and_height_bound → polynomial_expansion_condition_2 → reduction_polynomial_extension_condition → polynomial_elimination_condition_12 → chart_gluing_field_extension_condition

theorem prime_extension_transport_condition (dual : FieldExtensionData.valuation_compatibility_with_absolute_values) (exists_log_in_span : number_field_arithmetic_condition_7) (values : ded_100) (points : intermediate_field_condition_76)
    (expansion : arithmetic_field_extension_condition) (weighted_order_integrality : derivation_commutes_with_field_embedding) (exists_relation_nonzero_mod_residue : absolute_value_compatibility_8) (gate : weighted_jacobian_log_norm_bound)
    (product : rational_log_product_formula_and_height_bound) (volume : prime_extension_of_integrality) (projection_mul_transport_absorb : polynomial_expansion_of_lift) (split : multivariate_coefficient_bound)
    (sub : polynomial_extension_of_lift) (loc : polynomial_elimination_of_lift) (sum : is_sum_of_terms) : chart_gluing_field_extension_condition :=
  sum values (volume values expansion product) product (projection_mul_transport_absorb dual) (sub exists_log_in_span weighted_order_integrality gate)
    (loc values points (volume values expansion product) (projection_mul_transport_absorb dual) (split expansion) exists_relation_nonzero_mod_residue)

end w_arith.V.weighted_order_bound.chart_gluing_field_extension_condition

module
public import P.NumberFieldPolynomialHypothesis_M09399

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith
open Ari_102 MvPolynomial NumberField

def field_extension_condition_9 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ), Module.finrank ℚ F = d →
    ∃ θ : 𝓞 F, (minpoly ℚ (θ : F)).natDegree = d ∧ Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * fueter_polya_constant_1 F

def arithmetic_height_condition_6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F), Module.finrank ℚ F = d →
    (minpoly ℚ (θ : F)).natDegree = d → Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * fueter_polya_constant_1 F →
    ∃ f : Polynomial ℤ, f.Monic ∧ f.natDegree = d ∧ Polynomial.aeval θ f = 0 ∧
      LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)) ∧ ∀ i, derivation_finset_prod (f.coeff i) ≤ primitiveElementConstant_1 d * fueter_polya_constant_1 F

def number_field_embedding_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ), Module.finrank ℚ F = d →
    f.Monic → f.natDegree = d → Polynomial.aeval θ f = 0 → LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)) →
    Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * fueter_polya_constant_1 F →
    ∃ Δ : ℤ, Δ ≠ 0 ∧ (∃ A B : Polynomial ℤ, A * f + B * Polynomial.derivative f = Polynomial.C Δ) ∧
      derivation_finset_prod Δ ≤ 4 * (d + 1) ^ 3 * fueter_polya_constant_1 F ∧ ∀ x : 𝓞 F, ∃ v : Fin d → ℤ, (Δ : 𝓞 F) * x = ∑ a : Fin d, v a • θ ^ (a : ℕ)

def bounded_discriminant_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ), Module.finrank ℚ F = d →
    f.Monic → f.natDegree = d → Polynomial.aeval θ f = 0 → LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)) →
    Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * fueter_polya_constant_1 F →
    Δ ≠ 0 → derivation_finset_prod Δ ≤ 4 * (d + 1) ^ 3 * fueter_polya_constant_1 F →
    ∀ (x : 𝓞 F) (v : Fin d → ℤ), (Δ : 𝓞 F) * x = ∑ a : Fin d, v a • θ ^ (a : ℕ) →
      ∀ a, derivation_finset_prod (v a) ≤ Real.log (max 1 (house (x : F))) + primitiveElementConstant_1 d * fueter_polya_constant_1 F

def arithmetic_evaluation_bound_1 : Prop := field_extension_condition_9 → arithmetic_height_condition_6 → number_field_embedding_condition → bounded_discriminant_condition → number_field_polynomial_hypothesis_7

end w_arith

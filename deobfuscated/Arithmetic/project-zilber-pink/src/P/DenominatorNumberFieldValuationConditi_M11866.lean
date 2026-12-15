import P.NormKroneckerEqMul_M76228

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods
open finite_scale_index MvPolynomial

variable {n : ℕ} (L : IntegralLieBracket n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → DifferentialGeneratingSystem L J₀ → ℂ)

def has_bounded_height_1 (b : ℕ) (S : Set (Fin n → ℝ)) : Prop :=
  ∃ η : ℂ, (∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ PolynomialExpressionBound b P ∧ aeval (fun _ => η) P = 0) ∧
    ∃ 𝓔 : Set (MvPolynomial (Option (Fin r)) ℤ), (∀ P ∈ 𝓔, PolynomialExpressionBound b P) ∧
      S = {J ∈ prime_quotient_substitution_relations L J₀ | ∀ P ∈ 𝓔, ∀ x ∈ con_100 L J₀ θ {J}, aeval (fun o => o.elim η x) P = 0}

def coefficient_growth_condition (M : ℕ) (c : ℕ → ℕ) : Prop :=
  ∀ Γ : Subgroup (GL (Fin n) ℤ), norm_kronecker_eq_mul L J₀ M ≤ Γ → Γ ≤ norm_kronecker_eq_mul L J₀ 1 → ∀ S, (∀ ω : ℕ, subgroup_growth_condition_1 L J₀ Γ ω S → has_bounded_height_1 L J₀ θ (c ω) S) ∧
    ∀ V W, domain_pair_condition L J₀ Γ V W → IsLeast {S | dyadic_derivation_condition L J₀ Γ S ∧ W ⊆ S} S → ValuationExtensionWithFrame L J₀ Γ W (V ∩ S)

def denominator_number_field_valuation_condition : Prop := box_parametrization_principle fun {n} L J₀ M s => ∃ (r : ℕ) (θ : Fin r → DifferentialGeneratingSystem L J₀ → ℂ), ∃ ζ, ProjectiveImageCriterion L J₀ θ M (exists_integral_lift_of_integer s) ζ ∧
  derivation_scalar_integrality L J₀ θ M ζ (characteristic_locus n (exists_integral_lift_of_integer (exists_integral_lift_of_integer s))) (exists_integral_lift_of_integer (exists_integral_lift_of_integer s)) ∧ coefficient_growth_condition L J₀ θ M fun ω => exists_integral_lift_of_integer (ω + s)

end PolynomialMethods

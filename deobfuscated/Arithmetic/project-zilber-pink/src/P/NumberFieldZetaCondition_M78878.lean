import P.DenominatorNumberFieldValuationConditi_M11866

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods
open finite_scale_index MvPolynomial

variable {n : ℕ} (L : IntegralLieBracket n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → DifferentialGeneratingSystem L J₀ → ℂ)

def degree_sequence_condition (M : ℕ) (c : ℕ → ℕ) : Prop :=
  ∀ Γ : Subgroup (GL (Fin n) ℤ), norm_kronecker_eq_mul L J₀ M ≤ Γ → Γ ≤ norm_kronecker_eq_mul L J₀ 1 → ∀ V, Closed_1 L J₀ Γ V → ∀ b, has_bounded_height_1 L J₀ θ b V →
    {W | domain_pair_condition L J₀ Γ V W}.Finite ∧ {W | domain_pair_condition L J₀ Γ V W}.ncard ≤ c b ∧ ∀ W, domain_pair_condition L J₀ Γ V W → has_bounded_height_1 L J₀ θ (c b) W ∧
      (dim L J₀ Γ W = 0 → ∀ x ∈ con_100 L J₀ θ W, ∀ i j,
        ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ PolynomialExpressionBound (c b) P ∧ aeval (fun _ => x i / x j) P = 0)

def number_field_zeta_condition : Prop := box_parametrization_principle fun {n} L J₀ M s => ∃ (r : ℕ) (θ : Fin r → DifferentialGeneratingSystem L J₀ → ℂ), ∃ ζ, ProjectiveImageCriterion L J₀ θ M (exists_integral_lift_of_integer s) ζ ∧
  derivation_scalar_integrality L J₀ θ M ζ (characteristic_locus n (exists_integral_lift_of_integer (exists_integral_lift_of_integer s))) (exists_integral_lift_of_integer (exists_integral_lift_of_integer s)) ∧ coefficient_growth_condition L J₀ θ M (fun ω => exists_integral_lift_of_integer (ω + s)) ∧
    degree_sequence_condition L J₀ θ M fun b => exists_integral_lift_of_integer^[12] (b + s)

end PolynomialMethods

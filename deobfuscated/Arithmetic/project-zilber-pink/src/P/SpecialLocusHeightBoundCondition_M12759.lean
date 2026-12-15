import P.BoundedFormSystem_M97678

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods
open finite_scale_index MvPolynomial

variable {n : ℕ} (L : IntegralLieBracket n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → DifferentialGeneratingSystem L J₀ → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

def special_locus_height_bound_condition (c : ℕ → ℕ) : Prop :=
  ∀ V, Closed_1 L J₀ Γ V → ∀ b, has_bounded_height_1 L J₀ θ b V →
    {W | domain_pair_condition L J₀ Γ V W}.Finite ∧ {W | domain_pair_condition L J₀ Γ V W}.ncard ≤ c b ∧ ∀ W, domain_pair_condition L J₀ Γ V W → has_bounded_height_1 L J₀ θ (c b) W ∧
      (dim L J₀ Γ W = 0 → ∀ x ∈ con_100 L J₀ θ W, ∀ i j,
        ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ PolynomialExpressionBound (c b) P ∧ aeval (fun _ => x i / x j) P = 0)

def unlikely_intersection_height_condition : Prop := box_parametrization_principle fun {n} L J₀ M s => ∀ Γ, sta_100 L J₀ Γ s → ∃ (r : ℕ) (θ : Fin r → DifferentialGeneratingSystem L J₀ → ℂ), ∃ ζ,
  BoundedFormSystem L J₀ θ (Γ ⊓ norm_kronecker_eq_mul L J₀ M) (exists_integral_lift_of_integer s) ζ ∧ complex_coefficient_growth L J₀ θ Γ ζ (characteristic_locus n (exists_integral_lift_of_integer (exists_integral_lift_of_integer s))) (exists_integral_lift_of_integer (exists_integral_lift_of_integer s)) ∧
    level_degree_bound L J₀ θ M (fun ω => exists_integral_lift_of_integer (ω + exists_integral_lift_of_integer s)) ∧ special_locus_height_bound_condition L J₀ θ Γ fun b => exists_integral_lift_of_integer^[12] (b + s)

end PolynomialMethods

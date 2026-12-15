import P.SeparatingFormFamily_M23661

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods
open finite_scale_index MvPolynomial

variable {n : ℕ} (L : IntegralLieBracket n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → DifferentialGeneratingSystem L J₀ → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

structure BoundedFormSystem (R : ℕ) (ζ : ℂ) : Prop where
  card : r ≤ R
  form : ∃ k, 0 < k ∧ k ≤ R ∧ (∀ i, IsForm_1 L J₀ Γ k (θ i)) ∧
    ∀ j f, IsForm_1 L J₀ Γ (k * j) f → ∀ x ∈ con_100 L J₀ θ (prime_quotient_substitution_relations L J₀), ∃ (e : ℕ) (P Q : MvPolynomial (Fin r) ℂ),
      P.IsHomogeneous (e + j) ∧ Q.IsHomogeneous e ∧ eval x Q ≠ 0 ∧
        ∀ J B, IntegralDifferentialBasis L J₀ J B → f B * eval (θ · B) Q = eval (θ · B) P
  ne : 0 ∉ con_100 L J₀ θ (prime_quotient_substitution_relations L J₀)
  sep : ∀ J ∈ prime_quotient_substitution_relations L J₀, ∀ J' ∈ prime_quotient_substitution_relations L J₀, con_100 L J₀ θ {J} = con_100 L J₀ θ {J'} → ∃ γ ∈ Γ, J' = arithmeticAction_1 γ J
  alg : ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ PolynomialExpressionBound R P ∧ aeval (fun _ => ζ) P = 0
  eqn : ∃ 𝓔 𝓧 : Set (MvPolynomial (Option (Fin r)) ℤ), (∀ P ∈ 𝓔 ∪ 𝓧, PolynomialExpressionBound R P) ∧ con_100 L J₀ θ (prime_quotient_substitution_relations L J₀) =
    {x | (∀ P ∈ 𝓔, aeval (fun o => o.elim ζ x) P = 0) ∧ ∃ P ∈ 𝓧, aeval (fun o => o.elim ζ x) P ≠ 0}

def complex_coefficient_growth (ζ : ℂ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ V, Closed_1 L J₀ Γ V →
    (∃ (δ D : ℕ) (K : IntermediateField ℚ ℂ), complex_intermediate_field_bound D K ∧ ζ ∈ K ∧ height_region_condition L J₀ θ K δ V) ∧
    ∀ (δ D e : ℕ) (K : IntermediateField ℚ ℂ), 0 < e → complex_intermediate_field_bound D K → ζ ∈ K → height_region_condition L J₀ θ K δ V →
      subgroup_growth_condition L J₀ Γ θ K (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) V

def bounded_form_zilber_pink_height_bound : Prop := box_parametrization_principle fun {n} L J₀ M s => ∀ Γ, sta_100 L J₀ Γ s → ∃ (r : ℕ) (θ : Fin r → DifferentialGeneratingSystem L J₀ → ℂ), ∃ ζ,
  BoundedFormSystem L J₀ θ (Γ ⊓ norm_kronecker_eq_mul L J₀ M) (exists_integral_lift_of_integer s) ζ ∧ complex_coefficient_growth L J₀ θ Γ ζ (characteristic_locus n (exists_integral_lift_of_integer (exists_integral_lift_of_integer s))) (exists_integral_lift_of_integer (exists_integral_lift_of_integer s)) ∧
    level_degree_bound L J₀ θ M fun ω => exists_integral_lift_of_integer (ω + exists_integral_lift_of_integer s)

end PolynomialMethods

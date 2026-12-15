import P.DenominatorNumberFieldValuationConditi_M11866

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods
open finite_scale_index

variable {n : ℕ} (L : IntegralLieBracket n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → DifferentialGeneratingSystem L J₀ → ℂ)

structure SeparatingFormFamily (Γ : Subgroup (GL (Fin n) ℤ)) {r' : ℕ} (Θ : Fin r' → DifferentialGeneratingSystem L J₀ → ℂ) (K : Set ℂ) (s : ℕ) : Prop where
  form : ∃ k ≤ s, ∀ i, IsForm_1 L J₀ Γ k (Θ i)
  sep : ∀ J ∈ prime_quotient_substitution_relations L J₀, ∀ J' ∈ prime_quotient_substitution_relations L J₀, con_100 L J₀ Θ {J} = con_100 L J₀ Θ {J'} → ∃ γ ∈ Γ, J' = arithmeticAction_1 γ J
  rat : ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) → ∀ J ∈ prime_quotient_substitution_relations L J₀, ∃ J' ∈ prime_quotient_substitution_relations L J₀,
    (σ ∘ ·) '' con_100 L J₀ θ {J} = con_100 L J₀ θ {J'} ∧ (σ ∘ ·) '' con_100 L J₀ Θ {J} = con_100 L J₀ Θ {J'}

def uniform_complex_degree_bound (M s : ℕ) (ζ : ℂ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ, sta_100 L J₀ Γ s → ∀ V, Closed_1 L J₀ Γ V → ∀ (r' : ℕ) (Θ : Fin r' → DifferentialGeneratingSystem L J₀ → ℂ) (δ D e : ℕ) (K : IntermediateField ℚ ℂ),
    0 < e → complex_intermediate_field_bound D K → ζ ∈ K → SeparatingFormFamily L J₀ θ (Γ ⊓ norm_kronecker_eq_mul L J₀ M) Θ K s → height_region_condition L J₀ Θ K δ V →
      subgroup_growth_condition L J₀ Γ θ K (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) V

def level_degree_bound (M : ℕ) (c : ℕ → ℕ) : Prop :=
  ∀ Γ, is_arithmetic_subgroup L J₀ Γ → ∀ S, let Z := {J | ∃ γ ∈ norm_kronecker_eq_mul L J₀ M, ∃ J' ∈ S, J = arithmeticAction_1 γ J'}
    (∀ ω : ℕ, subgroup_growth_condition_1 L J₀ Γ ω S → has_bounded_height_1 L J₀ θ (c ω) Z) ∧
      ∀ V W, domain_pair_condition L J₀ Γ V W → IsLeast {S | dyadic_derivation_condition L J₀ Γ S ∧ W ⊆ S} S → ValuationExtensionWithFrame L J₀ Γ W (V ∩ Z)

def FiltrationBreakpoints : Prop := box_parametrization_principle fun {n} L J₀ M s => ∀ (r : ℕ) (θ : Fin r → DifferentialGeneratingSystem L J₀ → ℂ) ζ, ProjectiveImageCriterion L J₀ θ M s ζ →
  uniform_complex_degree_bound L J₀ θ M s ζ (characteristic_locus n (exists_integral_lift_of_integer s)) (exists_integral_lift_of_integer s) ∧ level_degree_bound L J₀ θ M fun ω => exists_integral_lift_of_integer (ω + s)

def field_coordinate_relations : Prop := box_parametrization_principle fun L J₀ M s => ∀ (r : ℕ) (θ : Fin r → DifferentialGeneratingSystem L J₀ → ℂ) ζ, ProjectiveImageCriterion L J₀ θ M s ζ →
  ∀ Γ, is_arithmetic_subgroup L J₀ Γ → ∀ V, Closed_1 L J₀ Γ V → ∃ (s' r' : ℕ) (Θ : Fin r' → DifferentialGeneratingSystem L J₀ → ℂ) (δ D : ℕ) (K : IntermediateField ℚ ℂ),
    complex_intermediate_field_bound D K ∧ ζ ∈ K ∧ SeparatingFormFamily L J₀ θ (Γ ⊓ norm_kronecker_eq_mul L J₀ M) Θ K s' ∧ height_region_condition L J₀ Θ K δ V

end PolynomialMethods

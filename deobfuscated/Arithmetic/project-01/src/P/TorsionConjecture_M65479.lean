import P.NormKroneckerEqMul_M76228

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods
open finite_scale_index Matrix

variable {n : ℕ} (L : IntegralLieBracket n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → DifferentialGeneratingSystem L J₀ → ℂ)

def rational_subspace_weight_condition (U : Submodule ℚ (Fin n → ℚ)) (J : Fin n → ℝ) : Prop :=
  IsLeast {U | (∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) ∧ J ∈ exists_uniform_specialization_bounds L J₀ U} U

def Over (K : IntermediateField ℚ ℂ) (J : Fin n → ℝ) : Prop :=
  J ∈ prime_quotient_substitution_relations L J₀ ∧ ∀ x ∈ con_100 L J₀ θ {J}, ∀ i j, x i / x j ∈ K

def complex_matrix_condition_4 (M : ℕ) (ζ : ℂ) (κ : ℕ) : Prop :=
  ∀ D K, complex_intermediate_field_bound D K → ζ ∈ K → ∀ J, Over L J₀ θ K J →
    (∃ γ ∈ norm_kronecker_eq_mul L J₀ M, ∃ A : Set (Fin n → ℤ), (∀ a ∈ A, ∀ i, |a i| ≤ (κ * D) ^ κ) ∧
      rational_subspace_weight_condition L J₀ (Submodule.span ℚ ((fun (a : Fin n → ℤ) i => (a i : ℚ)) '' A)) (arithmeticAction_1 γ J)) ∧
    ∀ U (φ : Matrix (Fin n) (Fin n) ℚ), rational_subspace_weight_condition L J₀ U J → (∀ x ∈ U, ∀ y ∈ U, φ *ᵥ (ad L ℚ x *ᵥ y) = ad L ℚ (φ *ᵥ x) *ᵥ (φ *ᵥ y)) →
      Over L J₀ θ K (φ.map (Rat.cast : ℚ → ℝ) *ᵥ J) → ∃ N : ℕ, 0 < N ∧ N ≤ (κ * D) ^ κ ∧ ∀ a : Fin n → ℤ,
        (fun i => (a i : ℚ)) ∈ U → ∃ b : Fin n → ℤ, ((N : ℚ) • φ *ᵥ fun i => (a i : ℚ)) = fun i => (b i : ℚ)

def torsion_conjecture : Prop := box_parametrization_principle fun L J₀ M s => ∃ (r : ℕ) (θ : Fin r → DifferentialGeneratingSystem L J₀ → ℂ), ∃ ζ,
  ProjectiveImageCriterion L J₀ θ M (exists_integral_lift_of_integer s) ζ ∧ complex_matrix_condition_4 L J₀ θ M ζ (exists_integral_lift_of_integer s)

end PolynomialMethods

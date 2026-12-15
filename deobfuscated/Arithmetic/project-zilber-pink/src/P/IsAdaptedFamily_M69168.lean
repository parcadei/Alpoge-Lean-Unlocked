import P.PolynomialGrowthFiltration_M74762

set_option autoImplicit false
noncomputable section
namespace finite_scale_index

def is_adapted_family : Prop :=
  ∀ (n : ℕ) (L : IntegralLieBracket n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (M : ℕ), J₀ ∈ homogeneous_system_of_integral_extension L → is_arithmetic_subgroup L J₀ Γ → 0 < M →
    (∀ γ, real_matrix_condition L J₀ γ → (∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) →
      ∃ c : uniform_derivation_property L J₀ Γ, ∀ S, dyadic_derivation_condition L J₀ Γ S → dim L J₀ Γ S = 0 → ∀ J ∈ S, ∃ d, c.PolynomialGrowthFiltration ∅ d J

end finite_scale_index

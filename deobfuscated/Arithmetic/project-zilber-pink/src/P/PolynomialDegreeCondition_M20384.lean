import P.PolynomialGrowthFiltration_M74762

set_option autoImplicit false
noncomputable section
namespace finite_scale_index

variable {n : ℕ} (L : IntegralLieBracket n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def absolute_value_field_hypothesis : Prop :=
  ∀ (c : uniform_derivation_property L J₀ Γ) s d, ∀ P ∈ prime_quotient_substitution_relations L J₀, ∃ F : Set (Fin n → ℝ), F.Finite ∧
    ∀ J ∈ parameter_fiber L L P, c.PolynomialGrowthFiltration s d J → ∃ γ ∈ Γ, arithmeticAction_1 γ J ∈ F

def finite_coordinate_condition_5 : Prop :=
  ∀ δ, ∃ C : ℕ, ∀ V, is_bounded_polynomial_ideal L J₀ Γ δ V → {Q | Maximal (fun S => dyadic_derivation_condition L J₀ Γ S ∧ S ⊆ V) Q}.encard ≤ C ∧
    ∀ S, matrix_domain_condition L J₀ Γ V → dim L J₀ Γ V = 1 → IsLeast {S | dyadic_derivation_condition L J₀ Γ S ∧ V ⊆ S} S →
      ∃ F : Set (Fin n → ℝ), F.encard ≤ C ∧ ∀ T, dyadic_derivation_condition L J₀ Γ T → dim L J₀ Γ T + 2 ≤ dim L J₀ Γ S →
        ∀ J ∈ V ∩ T, ∃ γ ∈ Γ, arithmeticAction_1 γ J ∈ F

def finite_index_condition_63 : Prop :=
  ∀ (m : ℕ) (L' : IntegralLieBracket m), ∀ P ∈ homogeneous_system_of_integral_extension L', ∀ V S, matrix_domain_condition L J₀ Γ V → IsLeast {S | real_coordinate_set_condition L J₀ Γ S ∧ V ⊆ S} S →
    ∃ W, Closed_1 L J₀ Γ W ∧ ¬ V ⊆ W ∧ ∀ T, real_coordinate_set_condition L J₀ Γ T → (T ∩ parameter_fiber L L' P).Nonempty →
      dim L J₀ Γ V + dim L J₀ Γ T < dim L J₀ Γ S → V ∩ T ⊆ W

def polynomial_degree_condition_1 : Prop :=
  ∀ (n : ℕ) (L : IntegralLieBracket n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)), J₀ ∈ homogeneous_system_of_integral_extension L → is_arithmetic_subgroup L J₀ Γ →
    absolute_value_field_hypothesis L J₀ Γ ∧ finite_coordinate_condition_5 L J₀ Γ ∧ finite_index_condition_63 L J₀ Γ

end finite_scale_index

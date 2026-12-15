import P.ArithmeticAction_M57602

set_option autoImplicit false
noncomputable section
namespace finite_scale_index

def intermediate_polynomial_condition_3 : Prop :=
  ∀ (n : ℕ) (L : IntegralLieBracket n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)), J₀ ∈ homogeneous_system_of_integral_extension L → is_arithmetic_subgroup L J₀ Γ →
    search_procedure_spec L J₀ Γ ∧ ∀ V, matrix_domain_condition L J₀ Γ V → {Q | Maximal (fun S => dyadic_derivation_condition L J₀ Γ S ∧ S ⊆ V) Q}.Finite ∧
      ∀ S, dyadic_derivation_condition L J₀ Γ S → S ⊆ V → ∃ Q, Maximal (fun S => dyadic_derivation_condition L J₀ Γ S ∧ S ⊆ V) Q ∧ S ⊆ Q

end finite_scale_index

module
public import P.FinsumOverFiberEqBaseAddIte_M72203

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.bounded_directional_polynomial_tests
open Polynomial NumberField w_arith.One w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1

def nonarchimedean_extension : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : AbsoluteValue F ℝ), IsNonarchimedean w →
  ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ι : F →+* L) (w' : AbsoluteValue L ℝ),
    IsNonarchimedean w' ∧ ∀ z, w' (ι z) = w z

def absolute_value_criterion : Prop :=
  companion_polynomial_absolute_value_bound → archimedean_absolute_value_bound → absolute_polynomial_bound_2 → absolute_evaluation_condition → nonarchimedean_extension → place_norm_bound

theorem absolute_value_compatibility_of_extension (hE : nonarchimedean_extension) (hB : absolute_value_criterion) : place_norm_bound_of_auxiliary_conditions :=
  fun h₁ h₂ h₃ h₄ => hB h₁ h₂ h₃ h₄ hE

end w_arith.Variants_1.PrimeFamilyCompatibility.bounded_directional_polynomial_tests

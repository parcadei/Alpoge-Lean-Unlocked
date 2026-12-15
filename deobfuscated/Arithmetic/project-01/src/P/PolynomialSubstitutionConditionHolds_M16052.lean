module
public import P.RelationCoeffWeightFiltration_M56690

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.exists_symplectic_action_with_shift.Core

theorem polynomial_substitution_condition_holds_1 : witt_coeff_filtration_of_monomial_relations := by
  intro hInv lattice_period_condition_holds h_loc_16911 p _ K _ _ n α β den num c hden hnum l j hj
  have hD : ∀ j < n, (coordinate_witt_vector p K n (β := β) den).coeff j ∈
      weight_filtration_1 p _ K (1 : α ⊕ β → ℝ) ((c : ℝ) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
    intro j hj
    have h := (lattice_period_condition_holds p K n α β den num c 1 1 hden hnum zero_le_one
      (fun _ => ⟨zero_le_one, le_rfl⟩) j hj).1
    rwa [one_mul] at h
  have int_109 := fun j hj => (hInv p K n (α ⊕ β) 1 c (coordinate_witt_vector p K n (β := β) den) hD j hj).2
  exact h_loc_16911 p K n (α ⊕ β) β (rel p K n den num) l (-witt_vector_shift n (coordinate_witt_vector p K n (β := β) den)) 1
    (((n : ℝ) - 1) * c) int_109 j hj

end w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition

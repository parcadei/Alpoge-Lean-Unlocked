module
public import P.EvalWeightedHomogeneousScale_M41776

@[expose] public section

noncomputable section
namespace w_arith.V.has_negligible_height
open NumberField Height

theorem power_basis_coordinate_log_height_bound : log_height_coord_le_of_first_eq_one := by
  intro F _ _ M y hy i
  have e : (![y i, 1] : Fin 2 → F) = y ∘ ![i, 0] := by
    funext k
    fin_cases k <;> simp [hy]
  rw [logHeight₁_eq_logHeight, e]
  exact logHeight_comp_le _ y

end w_arith.V.has_negligible_height

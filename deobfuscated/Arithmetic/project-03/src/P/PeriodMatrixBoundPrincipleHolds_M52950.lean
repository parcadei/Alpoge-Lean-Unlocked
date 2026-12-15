module
public import P.NumberFieldHeight_M96927

public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

private theorem affine_height_eq_log_height_div_degree {K : Type} [Field K] [NumberField K] {n : ℕ}
    (x : Fin n → K) (hx : x ≠ 0) :
    affineHeight_1 x = Height.logHeight x / (Module.finrank ℚ K : ℝ) := by
  rw [affineHeight_1, relativeLogHeight_1, Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx]
  rfl

private theorem height_eq_log_height_div_finrank {K : Type} [Field K] [NumberField K] (a : K) :
    number_field_height a = Height.logHeight₁ a / (Module.finrank ℚ K : ℝ) := by
  have h1 : (Fin.cons 1 ![a] : Fin 2 → K) = ![1, a] := rfl
  have eva_108 : (![1, a] : Fin 2 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  rw [number_field_height, formHeight_1, h1, affine_height_eq_log_height_div_degree _ eva_108, Height.logHeight₁_eq_logHeight,
    Height.logHeight_swap]

theorem period_matrix_bound_principle_holds : period_matrix_bound_principle :=
  ⟨fun _ _ _ a => height_eq_log_height_div_finrank a, fun _ _ _ _ x hx => affine_height_eq_log_height_div_degree x hx⟩

end w_arith.Roth_1.Subspace_1

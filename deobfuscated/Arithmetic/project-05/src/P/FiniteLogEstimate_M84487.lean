module
public import P.FractionalLinearDifference_M62941

@[expose] public section

namespace Corollaries_1.NumberFieldPolynomials_4

open Height

theorem finite_log_estimate_4 : log_abs_le_height_of_primitive_tuple := by
  intro F _ _ ι _ x
  classical
  let e : ι → ι → Fin 2 := fun i j ↦ if j = i then 0 else 1
  have hx : x = (fun I : ι → Fin 2 ↦ ∏ a, ![x a, 1] (I a)) ∘ e := by
    ext i
    rw [Function.comp_apply, Fintype.prod_eq_single i fun a ha ↦ by simp [e, ha]]
    simp [e]
  calc logHeight x
      = logHeight ((fun I : ι → Fin 2 ↦ ∏ a, ![x a, 1] (I a)) ∘ e) := by rw [← hx]
    _ ≤ logHeight (fun I : ι → Fin 2 ↦ ∏ a, ![x a, 1] (I a)) := logHeight_comp_le _ _
    _ = ∑ i, logHeight₁ (x i) := by
      rw [logHeight_fun_prod_eq fun a ↦ by simp]
      simp only [logHeight₁_eq_logHeight]

end Corollaries_1.NumberFieldPolynomials_4

module
public import P.BoundedIntegralPolynomialData_M73293

@[expose] public section

namespace Corollaries_1

open NumberField Height Module AbcStatement_1

theorem dedekind_height_condition_holds : ht_sub_le_add_log_two := by
  intro F _ _ x y
  have hd : (0 : ℝ) < finrank ℚ F := mod_cast Module.finrank_pos
  have hsub := logHeight₁_sub_le x y
  rw [totalWeight_eq_finrank] at hsub
  calc ht (x - y)
    _ ≤ (finrank ℚ F * Real.log 2 + logHeight₁ x + logHeight₁ y) / finrank ℚ F := by
        unfold ht; gcongr
    _ = ht x + ht y + Real.log 2 := by
        unfold ht; field_simp; ring

end Corollaries_1

module
public import P.NumberFieldCoordinateCondition_M82179
public import P.PeriodMatrixBoundPrincipleHolds_M52950
public import Mathlib.NumberTheory.Height.NumberField

@[expose] public section

noncomputable section

namespace w_arith.Roth_1.Subspace_1

open Height

private theorem coordinate_height_le_affine_height {K : Type} [Field K] [NumberField K] {m : ℕ}
    (x : Fin m → K) (i : Fin m) :
    logHeight₁ (x i) ≤ logHeight (Fin.cons 1 x : Fin (m + 1) → K) := by
  have h : (![x i, 1] : Fin 2 → K) = (Fin.cons 1 x : Fin (m + 1) → K) ∘ ![i.succ, 0] := by
    ext j
    fin_cases j <;> rfl
  rw [logHeight₁_eq_logHeight, h]
  exact logHeight_comp_le _ _

private theorem log_height_coord_le_1 {K : Type} [Field K] [NumberField K] {m : ℕ}
    (x : Fin m → K) (i : Fin m) :
    logHeight₁ (x i) ≤ (Module.finrank ℚ K : ℝ) * formHeight_1 x := by
  have eva_108 : (Fin.cons 1 x : Fin (m + 1) → K) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  rw [formHeight_1, period_matrix_bound_principle_holds.2 K _ _ eva_108, mul_div_cancel₀ _ hd.ne']
  exact coordinate_height_le_affine_height x i

theorem number_field_extension_criterion_10 : arithmetic_size_condition := by
  intro K _ _ m B
  have hfin : (Set.univ.pi fun _ : Fin m =>
      {t : K | logHeight₁ t ≤ (Module.finrank ℚ K : ℝ) * B}).Finite :=
    Set.Finite.pi fun _ => NumberField.finite_setOfPred_logHeight₁_le K _
  refine hfin.subset fun x hx i _ => ?_
  have hd : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
  exact (log_height_coord_le_1 x i).trans (mul_le_mul_of_nonneg_left hx hd)

end w_arith.Roth_1.Subspace_1

module
public import P.ExtensionDegreeBudget_M35475
public import P.FiniteMulSupportVectorNorm_M62835

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

variable {K : Type} [Field K]

private theorem sup_single_coordinate_le (f : K → ℝ) {n : ℕ} (α : Fin n → K) (l : Fin n) :
    ⨆ k : Fin (1 + 1), f ((Fin.cons 1 ![α l] : Fin (1 + 1) → K) k) ≤
      ⨆ k : Fin (n + 1), f ((Fin.cons 1 α : Fin (n + 1) → K) k) := by
  have hb := (Set.finite_range fun k : Fin (n + 1) => f ((Fin.cons 1 α : Fin (n + 1) → K) k)).bddAbove
  refine ciSup_le fun k => ?_
  refine Fin.cases ?_ (fun k' => ?_) k
  · exact le_ciSup_of_le hb 0 (by simp)
  · refine Fin.cases ?_ (fun j => j.elim0) k'
    exact le_ciSup_of_le hb l.succ (by simp)

theorem polynomial_height_condition_holds_9 : polynomial_height_condition := by
  intro K _ _ n α l
  exact linear_forms_local_bound _ _ (fun w => sup_single_coordinate_le (fun y => w y) α l)
    (fun v => sup_single_coordinate_le (fun y => v y) α l)

end w_arith.Roth_1.Subspace_1

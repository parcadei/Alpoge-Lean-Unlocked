import P.HasAnalyticBound_M12227

noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures
open Ari_102 w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

theorem finite_index_statement : degree_eq_zero_fin_empty := by
  intro A S
  rw [int_102.Sub.sub_eq_of_is_empty S ⊥]
  have hsum : A.dg.deg (⊥ : A.M.Sub (Unit ⊕ Fin 0)) =
      A.dg.deg (⊥ : A.M.Sub Unit) + A.dg.deg (⊥ : A.M.Sub (Fin 0)) := by
    rw [← A.dg.sum_index_submodule ⊥ ⊥ (int_102.GeneratedSublattice.bot _) (int_102.GeneratedSublattice.bot _), int_102.Sub.sum_index_submodule_bot]
  have h_le_562 : A.dg.deg (⊥ : A.M.Sub (Unit ⊕ Fin 0)) = A.dg.deg (⊥ : A.M.Sub Unit) := by
    rw [← A.dg.reindex (Equiv.sumEmpty Unit (Fin 0)).symm ⊥ (int_102.GeneratedSublattice.bot _), int_102.Sub.map_bot_1]
  linarith

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures

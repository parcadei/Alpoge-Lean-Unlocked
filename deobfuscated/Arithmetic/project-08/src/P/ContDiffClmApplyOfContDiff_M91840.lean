import P.AdmissibleScale_M54950
import P.FinitePolynomialSystemEstimate_M41081
import P.LiftedFiltrationMono_M80197

open scoped NNReal
noncomputable section
namespace w_arith.E.PrimeResidueEstimates
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Ari_102.PrimeLocalAnalysis.weighted_witt_coordinate_set_inclusion

namespace residue_class_compatibility
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ}

theorem con_101 (h : HomogeneousEliminationData p η l) (L : FiltrationBreakpoints D η l) (j : ℕ) :
    Le ((L.G j).up (j + 1)) (L.G (j + 1)) ∧ EquivariantFiltrationAssignment (fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) ∧
      Le (fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E := by
  obtain ⟨O, hG', -⟩ := L.step j
  have hG := L.good j
  have hb := PrimeLinearModel.Lift.box (O := O) h hG hG' (O.exists_successor_lift h hG)
  exact ⟨(O.exists_successor_lift h hG).mono h hG hG' le_rfl fun _ _ => zero_le, hb.equivariant_filtration_assignment_of_approx,
    hb.mono h hG hb le_rfl fun _ _ => le_rfl⟩

end residue_class_compatibility

theorem residue_class_compatible : residue_class_compatibility := by
  intro p _ _ OrbitChartFamily n j η l S h ⟨D, L, hL⟩ hj
  have hj' : j + 1 ≤ n := Nat.succ_le_of_lt hj
  obtain ⟨le, equivariant_filtration_assignment_of_approx, flat⟩ := residue_class_compatibility.con_101 h L j
  have key : (L.G j).up n = ((L.G j).up (j + 1)).up n := (local_section_transport j.le_succ hj' (L.G j)).symm
  rw [hL j, hL (j + 1), key]
  refine ⟨lifted_filtration_mono hj' le, ?_, ?_⟩
  · exact equivariant_filtration_assignment_up (x := fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) hj' equivariant_filtration_assignment_of_approx
  · exact lifted_filtration_mono (x := fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E)
      (y := fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) hj' flat

end w_arith.E.PrimeResidueEstimates

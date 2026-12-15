module

public import P.WeightSequenceData_M83083

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.PlaceFamily
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : BlowupSequenceOpenCover L}

def exists_iterate_close_to_constant (F : E.WeightSequenceData) (k : ℕ) : E.w.W.M.F :=
  E.residue_family_element (fun j : Fin F.S.r => F.e j) (fun j => F.S.N j)
    (fun j => if (j : ℕ) < k then F.X.X' j else F.X.X j)

theorem terminal_iterate_eq (F : E.WeightSequenceData) : F.u = E.A • exists_iterate_close_to_constant F F.r := by
  have h : ∀ j : Fin F.S.r, (j : ℕ) < F.r := fun j => F.r_eq ▸ j.isLt
  simp only [WeightSequenceData.u, exists_iterate_close_to_constant, h, ite_true]

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.PlaceFamily

end

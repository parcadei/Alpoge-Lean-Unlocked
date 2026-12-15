module

public import P.SquareCornerBounds_M67794
public import P.FamilyEqIffEqOnBiunion_M25329
public import P.EntropyLeLogCardOfLoc_M03106

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.AdelicVolume

open com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem joint_residue_family_estimate (w : com_125.Field.Quantitative_1.FlatUltrafilterModel L) {r : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν] {q₁ m : ℕ}
    [NeZero q₁] [NeZero m] (X : Fin (r + 1) × ν → characteristic_locus → mem_of_coordinate_extension w.D q₁) (T : characteristic_locus → Fin (r + 1) × ν → mem_of_coordinate_extension w.D m)
    (hU : siegel_uniformization_1 (exi_114 (fun o x => X x o) T)) {S : ℝ} (hH : H (exi_114 (fun o x => X x o) T) ≤ S ^ 2) (B : FilteredNilpotentGenerators)
    (j : Fin (r + 1)) (hB : B.Is (exi_114 T fun o (x : {x : Fin (r + 1) × ν // x.1 < j}) => X x o)) :
    isi_100 (B.top w.W) ^ 2 ≤ S ^ 2 := by
  rw [hB.top, local_value_sq_eq hB.exists_column_choice_for_det_product]
  refine (com_125.entropy_le_log_card_of_loc hB.exists_column_choice_for_det_product).trans ?_
  have hsurj : Function.Surjective (fun p : (Fin (r + 1) × ν → mem_of_coordinate_extension w.D q₁) ×
      (Fin (r + 1) × ν → mem_of_coordinate_extension w.D m) =>
      (p.2, fun x : {x : Fin (r + 1) × ν // x.1 < j} => p.1 x.1)) := by
    rintro ⟨t, g⟩
    refine ⟨(fun x => if hx : x.1 < j then g ⟨x, hx⟩ else 0, t), Prod.ext rfl (funext fun x => ?_)⟩
    exact dif_pos x.2
  have hc := Fintype.card_le_of_surjective _ hsurj
  calc Real.log (Fintype.card ((Fin (r + 1) × ν → mem_of_coordinate_extension w.D m) ×
        ({x : Fin (r + 1) × ν // x.1 < j} → mem_of_coordinate_extension w.D q₁)))
      ≤ Real.log (Fintype.card ((Fin (r + 1) × ν → mem_of_coordinate_extension w.D q₁) ×
        (Fin (r + 1) × ν → mem_of_coordinate_extension w.D m))) :=
        Real.log_le_log (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast hc)
    _ = H (exi_114 (fun o x => X x o) T) := (siegel_uniformization_1.H hU).symm
    _ ≤ S ^ 2 := hH

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.AdelicVolume

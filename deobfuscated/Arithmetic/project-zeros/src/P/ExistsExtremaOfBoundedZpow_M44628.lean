module
public import P.SmoothHomogeneousPresentation_M15920
import P.PrimePowerLiftConditionReindex_M74183
import P.ExistsColumnChoiceForDetProduct_M70893

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.AdelicMeasure_10
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_extrema_of_bounded_zpow (E : BlowupSequenceOpenCover L) {ι : Type} [Fintype ι] [DecidableEq ι] (q : Option ι → ℕ)
    [∀ z, NeZero (q z)] (X : ∀ z : ι, characteristic_locus → mem_of_coordinate_extension E.w.D (q (some z))) (hX : E.coordinate_extension_condition X) :
    ∃ X' : ∀ z, characteristic_locus → mem_of_coordinate_extension E.w.D (q z), E.coordinate_extension_condition X' ∧ ∀ z, X' (some z) = X z := by
  have int_109 : Loc (fun o (z : ι) => X z o) := hX.1
  obtain ⟨W, hW, matrix_field_condition⟩ := exists_independent_subset_rank_bound (mem_of_coordinate_extension E.w.D (q none)) int_109
  have h_loc_7251 : siegel_uniformization_1 (exi_114 W (fun o (z : ι) => X z o)) := uniform_pair_iff.2 ⟨hW, hX, matrix_field_condition⟩
  have h := FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_7251 (Equiv.piOptionEquivProd (β := fun z => mem_of_coordinate_extension E.w.D (q z))).symm
  exact ⟨fun z o => (Equiv.piOptionEquivProd (β := fun z => mem_of_coordinate_extension E.w.D (q z))).symm (W o, fun z => X z o) z,
    h, fun z => rfl⟩

theorem coordinate_extension_erase (E : BlowupSequenceOpenCover L) {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℕ) [∀ z, NeZero (q z)]
    (X : ∀ z, characteristic_locus → mem_of_coordinate_extension E.w.D (q z)) (hX : E.coordinate_extension_condition X) (x : ι) :
    E.coordinate_extension_condition (fun z : {z // z ≠ x} => X z.1) := by
  have h := FiniteMeasureModels.siegel_uniformization_comp_equiv hX (Equiv.piEquivPiSubtypeProd (fun z => z ≠ x) (fun z => mem_of_coordinate_extension E.w.D (q z)))
  exact FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E := fun o (z : {z // z ≠ x}) => X z.1 o)
    (E' := fun o (z : {z // ¬ z ≠ x}) => X z.1 o) h

theorem coordinate_extension_2 (E : BlowupSequenceOpenCover L) {ι : Type} [Fintype ι] [DecidableEq ι] [IsEmpty ι] (q : ι → ℕ)
    [∀ z, NeZero (q z)] (X : ∀ z, characteristic_locus → mem_of_coordinate_extension E.w.D (q z)) : E.coordinate_extension_condition X := by
  refine ⟨⟨∅, fun _ _ _ => funext fun i => isEmptyElim i⟩, fun c => ?_⟩
  have hc : ∀ ω : characteristic_locus, (fun i => X i ω) = c := fun ω => funext fun i => isEmptyElim i
  simp [thi_100, hc]

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.AdelicMeasure_10

end

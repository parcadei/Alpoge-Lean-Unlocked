module

public import P.SmoothHomogeneousPresentation_M15920
public import P.CoprimeCurveDegreeCriterion_M27407
public import P.FiniteCoordinateChoice_M61841

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticFamilyBounds_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem relative_differential_family_bound : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (q q' : ι → ℕ) [∀ z, NeZero (q z)]
      [∀ z, NeZero (q' z)] (X : ∀ z, characteristic_locus → mem_of_coordinate_extension E.w.D (q z)), (∀ z, E.RelativeDifferentialPointData m r (q z)) →
      (∀ z, E.RelativeDifferentialPointData m r (q' z)) → E.coordinate_extension_condition X →
      ∃ X' : ∀ z, characteristic_locus → mem_of_coordinate_extension E.w.D (q' z), E.coordinate_extension_condition X' ∧
        ∀ z, thi_100 (fun o => E.exists_residue_specialization r (X z) o ≠ E.exists_residue_specialization r (X' z) o) ≤ E.sc.τ / 8 := by
  obtain ⟨c, hc⟩ := ArithmeticIndexChoice.coprime_curve_degree_criterion (L := L)
  refine ⟨c, ?_⟩
  intro E hE ι _ _ m r q q' _ _ X hS hS' hX
  choose Θ h_exists_23 h_loc_6527 f hf using fun z => hc E hE m r (q z) (q' z) (hS z) (hS' z)
  letI : ∀ z, Fintype (Θ z) := h_exists_23
  haveI : ∀ z, Nonempty (Θ z) := h_loc_6527
  obtain ⟨W, h_le_2645, hout⟩ := FiniteUnionMeasure.finite_coordinate_choice Θ f (fun z => (hf z).1) X hX
  refine ⟨fun z o => f z (X z o) (W z o), hout, fun z => (hf z).2 (X z) (W z) ?_⟩
  exact (joint_iff_marginals_and_independence.mp h_le_2645).1 z

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticFamilyBounds_1

end

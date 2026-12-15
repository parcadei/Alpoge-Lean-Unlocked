module
public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.RelativeDifferentialPointDataOfBounds_M23127
public import P.MemRealSliceIff_M14346
public import P.MeasureEstimateOfKobayashiChain_M70038
public import P.GaloisFieldMeasureCondition_M09036

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem galois_weight_bound_of_chain (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m r : ℕ) (f : PolynomialListBounds L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → (r : ℝ) ≤ E.Z ^ 3 → E.ProjectiveKobayashiChain m r f →
      E.galois_weight_bound_1 m r (E.Z ^ k)⁻¹ (E.exists_multiple_of_eigenvalue_mem f) := by
  intro k
  obtain ⟨k', c₁, hA⟩ := galois_weight_bound_of_power (L := L) k
  obtain ⟨c₂, hT⟩ := NumberFieldMeasures.measure_estimate_of_kobayashi_chain hH k'
  refine ⟨max c₁ c₂, fun E hE m r f h1 h_loc_17113 hmn hr hch => ?_⟩
  exact hA E (BlowupSequenceOpenCover.AffineRelationSystem.mono (le_max_left _ _) hE) m r (E.exists_multiple_of_eigenvalue_mem f) h1 h_loc_17113 hmn (NumberFieldMeasures.power_series_condition_of_eigenvalue E hch) hr
    (hT E (BlowupSequenceOpenCover.AffineRelationSystem.mono (le_max_right _ _) hE) m r f h1 h_loc_17113 hmn hr hch)

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end

module

public import P.ExistsPolynomialLiftWithSupport_M87576
public import P.ProjectionOfCharacterSum_M81186
public import P.DistinguishedVectorPairingBound_M78632
public import P.ProjectionEqZeroOfPolar_M85606

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GlobalFieldMeasures
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem distinguished_pairing_lower_bound_1 (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ F : E.ArithmeticMeasureIndices, (F.M : ℝ) ≤ E.Z ^ κ →
      (E.A : ℝ) * isi_100 F.distinguished_filtration ^ 2 - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.distinguished_filtration (E.field_to_space (distinguished_measure_vector F)) := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := ArchimedeanPlace.distinguished_filtration_vanishes (L := L)
  obtain ⟨c₂, h₂⟩ := ArchimedeanPlace.distinguished_vector_pairing_bound hH κ k
  refine ⟨max c₁ c₂, fun E hE F hM => ?_⟩
  have hm := h₁ E (hE.mono (le_max_left _ _)) F
  have hi := h₂ E (hE.mono (le_max_right _ _)) F hM
  have key := (E.S.exists_alg_closed_valuation_extension.pairing_le_and_dist_sq_le F.distinguished_filtration (E.A • distinguished_measure_vector F)).1
  rw [PlaceFamily.AdelicMeasure_7.GaloisAverages.pairing_lift_eq E.w.toExt hm, matrix_family_bilinear_form_smul_right] at key
  exact hi.trans key

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GlobalFieldMeasures

end

module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.ScaleErrorLeInvPow_M87635

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticOrbit
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem local_exponent_sum_sub_correction : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m r : ℕ) (a s : galois_weight_type L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → galois_weight_type.power_series_evaluation_condition E.g m a → galois_weight_type.power_series_evaluation_condition E.g m s →
      (r : ℝ) ≤ E.Z ^ 3 → (∀ τ j μ, a τ j μ ≤ s τ j μ) → E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ s → E.RelativeDifferentialPointData m r E.top →
      ∀ (D D' A : characteristic_locus → mem_of_coordinate_extension E.w.D E.top) (W : characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count E.υ)),
        siegel_uniformization_1 D → siegel_uniformization_1 (exi_114 W D') → siegel_uniformization_1 A → thi_100 (fun ω => E.exists_residue_specialization r D ω ≠ E.exists_residue_specialization r D' ω) ≤ E.sc.τ / 8 →
        thi_100 (fun ω => E.w.conjugate_integer_family 1 A ω ≠ E.w.conjugate_integer_family 1 W ω + 1 * E.w.conjugate_integer_family 1 D' ω) ≤ E.sc.τ / 8 →
        galois_weight_pairing_2 m a a - (E.Z ^ k)⁻¹ ≤ matrix_family_bilinear_form (E.commute_or_bounded_common_multiple a (E.slice_count E.υ) W ⊞₂ E.commute_or_bounded_common_multiple s E.top D) (E.commute_or_bounded_common_multiple a E.top A) := by
  exact exists_uniform_galois_weight_bound

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticOrbit

end

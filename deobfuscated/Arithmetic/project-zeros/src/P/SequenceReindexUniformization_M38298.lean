module
public import P.WeightedSequenceElement_M13559
public import P.LocalDeltaPairAndHeight_M52124

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisMeasures_1.ArithmeticMeasures_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sequence_reindex_uniformization (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ F : E.WeightSequenceData, E.galois_weight_bound_1 F.m F.r (E.Z ^ k')⁻¹ (E.frame_vanishing_and_independence F.v) →
      ∀ {m : ℕ} (C : characteristic_locus → Fin m), siegel_uniformization_1 (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      observable_relation C (fun ω => (F.X.V ω, F.X.A ω)) →
      observable_relation (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      E.S.b F.B (E.S.exists_fixed_tripotent_of_idempotent (weighted_sequence_element F)) + matrix_family_bilinear_form F.B (coloring_weight F C) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b F.B (E.S.exists_fixed_tripotent_of_idempotent (weighted_sequence_element F ⊞₂ coloring_weight F C)) := by
  intro k
  refine ⟨0, 0, fun E _ F _ m C hU hC h_le_2823 => ?_⟩
  have h_mem_2089 := com_125.local_defect_bound E.S.exists_alg_closed_valuation_extension (sequence_base_projection_zero F) (sequence_weight_projection_zero F) (projection_weight_zero F C (hU.1.smooth_curve_pair_function fun ω ω' e => congrArg Prod.snd e))
  rw [observable_sequence_comparison F C hU hC h_le_2823, mul_zero, Real.sqrt_zero, mul_zero, sub_zero] at h_mem_2089
  have int_109 : 0 < E.Z := lt_of_lt_of_le (by norm_num) E.number_field_measure_eq
  have hε : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg E.g.beta_condition.le (inv_nonneg.2 (pow_nonneg int_109.le k))
  exact le_trans (sub_le_self _ hε) h_mem_2089

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisMeasures_1.ArithmeticMeasures_1

end

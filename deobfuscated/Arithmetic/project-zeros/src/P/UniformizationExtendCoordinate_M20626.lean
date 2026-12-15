module

public import P.LocalizedIndicatorWeightSubEq_M59447
import P.SiegelUniformizationOfSameFibers_M04995

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.PlaceFamily.FinitePlaceMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : BlowupSequenceOpenCover L}

theorem uniformization_extend_coordinate (F : E.WeightSequenceData) {k : ℕ} (hk : k < F.r) :
    siegel_uniformization_1 fun ω => (F.X.X k ω, T₀ F k ω, F.X.X (k + 1) ω) := by
  have hk' : k < F.S.r := by rw [F.r_eq]; exact hk
  have hfr := F.X.uniformization_of_basis_images k hk'.le
  have hp : siegel_uniformization_1 (exi_114 (fun ω => (F.X.X k ω, T₀ F k ω, F.X.X (k + 1) ω)) F.X.U) := by
    refine siegel_uniformization_of_same_fibers hfr (fun ω ω' => ?_) ?_
    · simp only [exi_114, T₀, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, hU⟩
        refine ⟨⟨by simpa using congrFun h2 ⟨0, by omega⟩, ⟨h1, funext fun i => congrFun h2 ⟨i + 2, by omega⟩⟩,
          congrFun h2 ⟨1, by omega⟩⟩, hU⟩
      · rintro ⟨⟨h0, ⟨h1, hh⟩, h_loc_21736⟩, hU⟩
        refine ⟨h1, funext fun i => ?_, hU⟩
        rcases i with ⟨i, hi⟩
        match i, hi with
        | 0, _ => simpa using h0
        | 1, _ => exact h_loc_21736
        | i + 2, hi => exact congrFun hh ⟨i, by omega⟩
    · have e1 : (∏ x : Fin (F.S.r + 1 - k), ∏ _c : E.w.D, Fintype.card (ZMod (F.S.N (k + (x : ℕ))))) =
          (∏ _c : E.w.D, Fintype.card (ZMod (F.S.N k))) * (∏ _c : E.w.D, Fintype.card (ZMod (F.S.N (k + 1)))) *
            ∏ x : Fin (F.S.r - k - 1), ∏ _c : E.w.D, Fintype.card (ZMod (F.S.N (k + ((x : ℕ) + 2)))) := by
        rw [show F.S.r + 1 - k = F.S.r - k - 1 + 2 by omega, Fin.prod_univ_succ, Fin.prod_univ_succ]
        simp only [Fin.val_succ, Fin.val_zero, add_zero, zero_add, Nat.reduceAdd, add_assoc]
        ring
      simp only [Fintype.card_prod, Fintype.card_pi, weight_stage]
      rw [e1]
      ring
  exact FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 hp

theorem uniformization_pair_of_ne_1 (F : E.WeightSequenceData) {k : ℕ} (hk : k < F.r) : siegel_uniformization_1 fun ω γ => weight_sequence_coordinate F k γ ω := by
  have h2 : siegel_uniformization_1 (exi_114 (T₀ F k) (F.X.X (k + 1))) :=
    FiniteMeasureModels.uniformization_right (E := F.X.X k) (uniformization_extend_coordinate F hk)
  refine siegel_uniformization_of_same_fibers h2 (fun ω ω' => ?_) ?_
  · simp only [exi_114, T₀, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb⟩, hc⟩
      funext γ
      rcases γ with (i | i) | u
      · rw [congrFun (weight_sequence_coordinate_inl_left F k i) ω, congrFun (weight_sequence_coordinate_inl_left F k i) ω']; exact congrFun ha i
      · rw [congrFun (weight_sequence_coordinate_inl_inr F k i) ω, congrFun (weight_sequence_coordinate_inl_inr F k i) ω']; exact congrFun hb i
      · rw [congrFun (weight_sequence_coordinate_inr F k) ω, congrFun (weight_sequence_coordinate_inr F k) ω']; exact hc
    · intro h
      refine ⟨⟨funext fun i => ?_, funext fun i => ?_⟩, ?_⟩
      · have := congrFun h (.inl (.inl i))
        rw [congrFun (weight_sequence_coordinate_inl_left F k i) ω, congrFun (weight_sequence_coordinate_inl_left F k i) ω'] at this
        exact this
      · have := congrFun h (.inl (.inr i))
        rw [congrFun (weight_sequence_coordinate_inl_inr F k i) ω, congrFun (weight_sequence_coordinate_inl_inr F k i) ω'] at this
        exact this
      · have := congrFun h (.inr ())
        rw [congrFun (weight_sequence_coordinate_inr F k) ω, congrFun (weight_sequence_coordinate_inr F k) ω'] at this
        exact this
  · simp only [Fintype.card_prod, Fintype.card_pi, Fintype.prod_sum_type, Fintype.prod_unique, weight_stage]
    rfl

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.PlaceFamily.FinitePlaceMeasure

end

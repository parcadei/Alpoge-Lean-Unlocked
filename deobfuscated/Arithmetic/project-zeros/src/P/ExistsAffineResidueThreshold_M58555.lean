module
public import P.CombineCoordinateFamilies_M58192
public import P.CoordinateMembershipBound_M17638
public import P.CardMulScaleRatioLe_M19283
public import P.LogCardCoordinateBound_M78606

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArchimedeanMeasure_1

theorem exists_affine_residue_threshold : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ) (G : Matrix ι ι ℤ) (coordinate_field_condition_var h_loc_24982 : ι → ℕ) [∀ i, NeZero (coordinate_field_condition_var i)]
      [∀ i, NeZero (h_loc_24982 i)] (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (coordinate_field_condition_var i)) (D : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (h_loc_24982 i))
      (H : ι → characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.P ^ r ∣ coordinate_field_condition_var i) → (∀ i, E.P ^ r ∣ h_loc_24982 i) → (∀ i, h_loc_24982 i * E.Υ ≤ coordinate_field_condition_var i) → (∀ i, coordinate_field_condition_var i * E.Υ ≤ E.top) →
      siegel_uniformization_1 (fun ω => ((fun i => X i ω), ((fun i => D i ω), (fun i => H i ω)))) →
      siegel_uniformization_1 (exi_114 (fun ω i => NumberFieldMeasure_15.witt_matrix_coordinates E G r D H i ω) (fun ω i => NumberFieldMeasure_15.combine_coordinate_families (X i) (D i) ω)) ∧
      (∀ i, thi_100 (fun o => E.w.conjugate_integer_family 1 (NumberFieldMeasure_15.lift_coordinate_family E G (NumberFieldMeasure_15.witt_matrix_coordinates E G r D H)
          (fun l => NumberFieldMeasure_15.combine_coordinate_families (X l) (D l)) i) o ≠
          1 * E.w.conjugate_integer_family 1 (NumberFieldMeasure_15.witt_matrix_coordinates E G r D H i) o +
            ∑ l, (G i l : 𝓞 L) * exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (NumberFieldMeasure_15.combine_coordinate_families (X l) (D l) o)) ≤ E.sc.τ / 8) ∧
      Real.log (Fintype.card (∀ i, mem_of_coordinate_extension E.w.D (coordinate_field_condition_var i))) ≤ E.sc.T ^ 2 := by
  intro κ
  obtain ⟨c₁, h₁⟩ := FiniteArithmeticMatrices.exists_coordinate_extension_exponent (L := L) κ
  obtain ⟨c₂, h₂⟩ := AdelicHaar.log_card_coordinate_bound (L := L) κ
  refine ⟨max c₁ c₂, fun E hE => ?_⟩
  intro ι _ _ r G coordinate_field_condition_var h_loc_24982 _ _ X D H hι hr hG dif_105 hX hD h_le_7266 hqX hU
  exact ⟨HadamardFieldMeasure.coordinate_membership_bound E r G coordinate_field_condition_var h_loc_24982 X D H hr dif_105 hD hU,
    h₁ E (hE.mono (le_max_left _ _)) r G coordinate_field_condition_var h_loc_24982 X D H hι hr hG dif_105 hX hD h_le_7266 hqX hU,
    h₂ E (hE.mono (le_max_right _ _)) coordinate_field_condition_var hι hqX⟩

end ArchimedeanMeasure_1

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end

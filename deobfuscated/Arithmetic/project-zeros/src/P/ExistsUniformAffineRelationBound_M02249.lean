module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.Core_M99929
public import P.NumField_Measure_M01237
public import P.ResidueFrobeniusPowSmul_M13864
public import P.NondivisibilityIndexBound_M49432
public import P.PolynomialListPairBound_M86260
public import P.GaloisFieldMeasureCondition_M09036
public import P.TendstoNormalizedResidueValue_M97659

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisMeasure_3
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem exists_uniform_affine_relation_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → PolynomialListBounds L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, characteristic_locus → mem_of_coordinate_extension E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.filtered_submodule_condition m r₁ F → E.filtered_submodule_condition m r₂ F' → E.compatible_polynomial_bounds (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.RelativeDifferentialPointData m (r₁ + r₂) Q →
      E.RelativeDifferentialPointData m (r₁ + r₂) (Q * E.Υ ^ 2) → E.RelativeDifferentialPointData m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, SmallRangeSequence E.w E.sc m (q z)) → E.coordinate_extension_condition X → j₁ < E.preserves_product_and_polynomial → j₂ < E.preserves_product_and_polynomial →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      ¬ RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    isi_100 (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1)) q X)) ^ 2 ≤ E.Z ^ (2 * κ + 8) ∧
      isi_100 (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) q X)) ^ 2 ≤ E.Z ^ (2 * κ + 8) := by
  intro κ
  obtain ⟨cN, hN⟩ := ArithmeticFieldMeasure.card_coordinate_family_le (L := L) κ
  refine ⟨cN, fun E hE => ?_⟩
  intro ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hcard hm1 h_loc_17113 hmn hr hF hF' h_mem_380 hxy htx h_loc_18247 hle hQ
    hS0 hS2 integral_polynomial_data_1 h_loc_6467 hqz h_loc_5708 h_le_5808 hj₁ hj₂ hFi h_le_4490 exists_det_difference_representation
  have h_le_8531 : ∀ n ≤ r₁, ∀ z, E.EncodingSizeBounds m (E.exists_multiple_of_eigenvalue_mem (F n)) (q z) := fun n hn z =>
    ⟨hm1, hmn, h_loc_17113, NumberFieldMeasure_10.weight_bound_of_pointwise_le E (hF.2.2 n hn), h_loc_5708 z⟩
  have h_le_6074 : ∀ n ≤ r₂, ∀ z, E.EncodingSizeBounds m (E.exists_multiple_of_eigenvalue_mem (F' n)) (q z) := fun n hn z =>
    ⟨hm1, hmn, h_loc_17113, NumberFieldMeasure_10.weight_bound_of_pointwise_le E (hF'.2.2 n hn), h_loc_5708 z⟩
  exact ⟨hN E hE m (fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1)) q X hcard (fun z => h_le_8531 _ (hle z).1 z) h_le_5808,
    hN E hE m (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) q X hcard (fun z => h_le_6074 _ (hle z).2 z) h_le_5808⟩

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisMeasure_3

end

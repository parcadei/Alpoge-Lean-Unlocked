module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.Core_M99929
public import P.NumField_Measure_M01237
public import P.ResidueFrobeniusPowSmul_M13864
public import P.NondivisibilityIndexBound_M49432
public import P.PolynomialListPairBound_M86260
public import P.GaloisFieldMeasureCondition_M09036
public import P.TendstoNormalizedResidueValue_M97659
public import P.AffineRelationPairBound_M54096

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.IdealMeasure_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem exists_uniform_affine_relation_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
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
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    |isi_100 (E.S.dist_le_of_rare_residue_error (E.residue_family_element (transform_galois_weights (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) x y) q X)) ^ 2 - isi_100 (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) q X)) ^ 2| ≤ (E.Z ^ k)⁻¹ ∧
      isi_100 (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1)) q X)) ^ 2 ≤ E.Z ^ (2 * κ + 8) ∧ isi_100 (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) q X)) ^ 2 ≤ E.Z ^ (2 * κ + 8) ∧
      isi_100 (E.S.dist_le_of_rare_residue_error (E.residue_family_element (transform_galois_weights (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) x y) q X)) ^ 2 ≤ E.Z ^ (2 * κ + 8) ∧
      isi_100 (E.S.ControlledFiberMap (X x)) ^ 2 ≤ E.Z ^ (2 * κ + 8) ∧ isi_100 (E.S.ControlledFiberMap (X y)) ^ 2 ≤ E.Z ^ (2 * κ + 8) ∧
      galois_weight_bound_2 m (E.exists_multiple_of_eigenvalue_mem (F (i + 1))) + ∑ z : pair_index_type x y, galois_weight_bound_2 m (E.exists_multiple_of_eigenvalue_mem (F (t z.1).1)) ≤ E.Z ^ (2 * κ + 8) ∧
      galois_weight_bound_2 m (E.exists_multiple_of_eigenvalue_mem (F' (j + 1))) + ∑ z : pair_index_type x y, galois_weight_bound_2 m (E.exists_multiple_of_eigenvalue_mem (F' (t z.1).2)) ≤ E.Z ^ (2 * κ + 8) ∧
      galois_weight_bound_2 m (E.exists_multiple_of_eigenvalue_mem (F (i + 1))) ≤ E.Z ^ (2 * κ + 8) ∧ galois_weight_bound_2 m (E.exists_multiple_of_eigenvalue_mem (F i)) ≤ E.Z ^ (2 * κ + 8) ∧
      galois_weight_bound_2 m (E.exists_multiple_of_eigenvalue_mem (F' (j + 1))) ≤ E.Z ^ (2 * κ + 8) ∧ galois_weight_bound_2 m (E.exists_multiple_of_eigenvalue_mem (F' j)) ≤ E.Z ^ (2 * κ + 8) := by
  intro κ k
  obtain ⟨cN, hN⟩ := ArithmeticFieldMeasure.card_coordinate_family_le (L := L) κ
  obtain ⟨cS, hS⟩ := AdelicMeasure_1.affine_relation_pair_bound hH κ k
  refine ⟨max cN cS, fun E hE => ?_⟩
  intro ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hcard hm1 h_loc_17113 hmn hr hF hF' h_mem_380 hxy htx h_loc_18247 hle hQ
    hS0 hS2 integral_polynomial_data_1 h_loc_6467 hqz h_loc_5708 h_le_5808 hj₁ hj₂ hFi h_le_4490 exists_det_difference_representation
  have h_loc_13491 : E.AffineRelationSystem cN := hE.mono (le_max_left _ _)
  have h_mem_1776 : E.AffineRelationSystem cS := hE.mono (le_max_right _ _)
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_loc_7837 : E.Z ^ 4 ≤ E.Z ^ (2 * κ + 8) := pow_le_pow_right₀ map_zeta_ratio (by omega)
  have h_loc_17763 : E.Z ^ 8 ≤ E.Z ^ (2 * κ + 8) := pow_le_pow_right₀ map_zeta_ratio (by omega)
  have h_le_8531 : ∀ n ≤ r₁, ∀ z, E.EncodingSizeBounds m (E.exists_multiple_of_eigenvalue_mem (F n)) (q z) := fun n hn z =>
    ⟨hm1, hmn, h_loc_17113, NumberFieldMeasure_10.weight_bound_of_pointwise_le E (hF.2.2 n hn), h_loc_5708 z⟩
  have h_le_6074 : ∀ n ≤ r₂, ∀ z, E.EncodingSizeBounds m (E.exists_multiple_of_eigenvalue_mem (F' n)) (q z) := fun n hn z =>
    ⟨hm1, hmn, h_loc_17113, NumberFieldMeasure_10.weight_bound_of_pointwise_le E (hF'.2.2 n hn), h_loc_5708 z⟩
  have hx := hle x
  have hy := hle y
  rw [htx] at hx
  rw [h_loc_18247] at hy
  have hNF := hN E h_loc_13491 m (fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1)) q X hcard (fun z => h_le_8531 _ (hle z).1 z) h_le_5808
  have h_le_4683 := hN E h_loc_13491 m (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) q X hcard (fun z => h_le_6074 _ (hle z).2 z) h_le_5808
  have h_loc_9327 := hN E h_loc_13491 m (transform_galois_weights (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) x y) q X hcard (fun z => by
    simp only [transform_galois_weights]
    split_ifs
    · exact h_le_6074 _ (hle y).2 z
    · exact h_le_6074 _ (hle x).2 z
    · exact h_le_6074 _ (hle z).2 z) h_le_5808
  have h_le_5392 : ∀ n : ℕ, (n * E.Υ ≤ E.top ∨ n = E.top) → n ≤ E.top := by
    intro n hn
    rcases hn with hn | hn
    · exact le_trans (Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero (NeZero.ne _))) hn
    · exact hn.le
  have h_le_5160 : isi_100 (E.S.ControlledFiberMap (X x)) ^ 2 ≤ E.Z ^ (2 * κ + 8) := by
    refine le_trans (ArithmeticFieldMeasure.fiber_lipschitz_sq_le E (X x) (ArithmeticFieldMeasure.coordinate_extension_uniformization_1 E h_le_5808 x) ?_) h_loc_17763
    rw [h_loc_6467]
    exact h_le_5392 _ hS2.2.2
  have h_le_856 : isi_100 (E.S.ControlledFiberMap (X y)) ^ 2 ≤ E.Z ^ (2 * κ + 8) := by
    refine le_trans (ArithmeticFieldMeasure.fiber_lipschitz_sq_le E (X y) (ArithmeticFieldMeasure.coordinate_extension_uniformization_1 E h_le_5808 y) ?_) h_loc_17763
    rw [hqz y (Ne.symm hxy)]
    exact h_le_5392 _ hS0.2.2
  have hM : ∀ n ≤ r₁, galois_weight_bound_2 m (E.exists_multiple_of_eigenvalue_mem (F n)) ≤ E.Z ^ 4 := fun n hn =>
    ArithmeticFieldMeasure.galois_weight_le_fourth_pow E (hF.2.2 n hn) h_loc_17113
  have hM' : ∀ n ≤ r₂, galois_weight_bound_2 m (E.exists_multiple_of_eigenvalue_mem (F' n)) ≤ E.Z ^ 4 := fun n hn =>
    ArithmeticFieldMeasure.galois_weight_le_fourth_pow E (hF'.2.2 n hn) h_loc_17113
  have hsum : ∀ (G : ι → ℝ) (a₀ : ℝ), a₀ ≤ E.Z ^ 4 → (∀ z, G z ≤ E.Z ^ 4) →
      a₀ + ∑ z : pair_index_type x y, G z.1 ≤ E.Z ^ (2 * κ + 8) := by
    intro G a₀ ha hG
    have hc : (Fintype.card (pair_index_type x y) : ℝ) ≤ E.Z ^ κ :=
      le_trans (by exact_mod_cast Fintype.card_le_of_injective Subtype.val Subtype.val_injective) hcard
    have h1 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ map_zeta_ratio
    have h2 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
    have hp : 0 ≤ E.Z ^ κ * E.Z ^ 4 := by positivity
    have h4 : E.Z ^ 4 ≤ E.Z ^ κ * E.Z ^ 4 := le_mul_of_one_le_left (by positivity) h1
    calc a₀ + ∑ z : pair_index_type x y, G z.1 ≤ E.Z ^ 4 + ∑ _z : pair_index_type x y, E.Z ^ 4 :=
          add_le_add ha (Finset.sum_le_sum fun z _ => hG z.1)
      _ = E.Z ^ 4 + (Fintype.card (pair_index_type x y) : ℝ) * E.Z ^ 4 := by
          simp [Finset.sum_const, Finset.card_univ]
      _ ≤ E.Z ^ 4 + E.Z ^ κ * E.Z ^ 4 := by
          gcongr
      _ ≤ 2 * (E.Z ^ κ * E.Z ^ 4) := by linarith
      _ ≤ E.Z * (E.Z ^ κ * E.Z ^ 4) := mul_le_mul_of_nonneg_right h2 hp
      _ = E.Z ^ (κ + 5) := by ring
      _ ≤ E.Z ^ (2 * κ + 8) := pow_le_pow_right₀ map_zeta_ratio (by omega)
  refine ⟨hS E h_mem_1776 m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 h_loc_17113 hmn hr hF hF' h_mem_380 hxy htx h_loc_18247 hle hQ
      hS0 hS2 integral_polynomial_data_1 h_loc_6467 hqz h_loc_5708 h_le_5808 hj₁ hj₂ hFi h_le_4490 exists_det_difference_representation, hNF, h_le_4683, h_loc_9327, h_le_5160, h_le_856,
    hsum _ _ (hM _ hx.1) (fun z => hM _ (hle z).1), hsum _ _ (hM' _ hx.2) (fun z => hM' _ (hle z).2),
    (hM _ hx.1).trans h_loc_7837, (hM _ hy.1).trans h_loc_7837, (hM' _ hx.2).trans h_loc_7837, (hM' _ hy.2).trans h_loc_7837⟩

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.IdealMeasure_1

end

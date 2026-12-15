module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.Core_M99929
public import P.NumField_Measure_M01237
public import P.ResidueFrobeniusPowSmul_M13864
public import P.NondivisibilityIndexBound_M49432
public import P.PolynomialListPairBound_M86260
public import P.GaloisFieldMeasureCondition_M09036
public import P.ExistsAffineErrorExponent_M28371
public import P.BilinearFormLowerBound_M42036
public import P.PolarFamilyComparison_M02951
public import P.ResidueAlgebraMapMul_M37888
public import P.MemRealSliceIff_M14346

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.AdelicMeasure_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem affine_relation_pair_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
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
    |isi_100 (E.S.dist_le_of_rare_residue_error (E.residue_family_element (transform_galois_weights (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) x y) q X)) ^ 2 - isi_100 (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) q X)) ^ 2| ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨block_matrix_complexity_bound, h_loc_15537⟩ := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.LocalMeasures.GaloisPrimeMeasure.exists_affine_error_exponent (L := L) (κ + k + 1)
  refine ⟨block_matrix_complexity_bound + 2, ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hcard hm1 h_loc_17113 hmn hr hch h_loc_9530 hap hxy htx h_loc_18247 hle hQ
    hS1 hS2 integral_polynomial_data_1 h_loc_6467 hqz hadm hX hj₁ hj₂ hF hF' exists_det_difference_representation
  have nor_101 : 2 ≤ E.nat_matrix_to_real := (hE.mono (by omega)).1
  have h_loc_6344 := h_loc_15537 E (hE.mono (by omega))
  have hchain : ∀ l, l ≤ r₂ → E.ProjectiveKobayashiChain m l (F' l) := fun l hl =>
    ⟨F', ⟨h_loc_9530.1, fun i' hi' => h_loc_9530.2.1 i' (by omega), fun i' hi' => h_loc_9530.2.2 i' (by omega)⟩, rfl⟩
  have h_loc_21766 : ∀ z, siegel_uniformization_1 (X z) := fun z => ((Ari_102.PrimeLocalAnalysis.joint_iff_marginals_and_independence (E := X)).1 hX).1 z
  have key : ∀ b : ι → galois_weight_type L, (∀ z, galois_weight_type.power_series_evaluation_condition E.g m (b z)) →
      |isi_100 (E.S.dist_le_of_rare_residue_error (E.residue_family_element b q X)) ^ 2 - ∑ z, ExtendedRiemannHypothesis_1.galois_weight_pairing_2 m (b z) (b z)| ≤
        (Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2) := by
    intro b hb
    have hT : ∀ z, ExtendedRiemannHypothesis_1.SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m (b z) := fun z => ⟨hm1, hmn, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, hb z⟩
    have hN : ∀ z, mem_polar_cone_1 (E.ℛ.pow_100 (b z) (q z) (X z)) := fun z => E.ℛ.preserved_under_nonneg_shift _ (hT z) (hadm z) (h_loc_21766 z)
    have h_ne_zero_818 : ∀ z, bou_100 (X z) (E.ℛ.pow_100 (b z) (q z) (X z)) := fun z => E.ℛ.fix _ (hT z) (hadm z) (h_loc_21766 z)
    have h1 : isi_100 (E.S.dist_le_of_rare_residue_error (E.residue_family_element b q X)) ^ 2 =
        ∑ z, matrix_family_bilinear_form (E.ℛ.pow_100 (b z) (q z) (X z)) (E.ℛ.pow_100 (b z) (q z) (X z)) := by
      rw [ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.tendsto_normalized_residue_value E.S, ← MetricCone.pairing_self_eq_norm_sq]
      exact ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.polar_family_comparison_1 hX (fun z => E.ℛ.pow_100 (b z) (q z) (X z)) (fun z => E.ℛ.pow_100 (b z) (q z) (X z))
        hN hN h_ne_zero_818 h_ne_zero_818
    rw [h1, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun z _ =>
      ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.siegel_coordinate_bound E.ℛ (by omega) nor_101 (hT z) (hT z) (hadm z) (h_loc_21766 z)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hon : ∀ z, galois_weight_type.power_series_evaluation_condition E.g m (E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) := fun z =>
    ExtendedRiemannHypothesis_1.NumberFieldMeasures.power_series_condition_of_eigenvalue E (hchain _ (hle z).2)
  have hswap : transform_galois_weights (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) x y =
      fun z => E.exists_multiple_of_eigenvalue_mem (F' (t (Equiv.swap x y z)).2) := by
    funext z
    simp only [transform_galois_weights, Equiv.swap_apply_def]
    split_ifs <;> rfl
  have hA := key _ hon
  have hB := key (transform_galois_weights (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) x y) (by rw [hswap]; exact fun z => hon _)
  have hsum : ∑ z, ExtendedRiemannHypothesis_1.galois_weight_pairing_2 m (transform_galois_weights (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) x y z)
      (transform_galois_weights (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) x y z) =
      ∑ z, ExtendedRiemannHypothesis_1.galois_weight_pairing_2 m (E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) (E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) := by
    rw [hswap]
    exact Equiv.sum_comp (Equiv.swap x y) (fun z => ExtendedRiemannHypothesis_1.galois_weight_pairing_2 m (E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) (E.exists_multiple_of_eigenvalue_mem (F' (t z).2)))
  rw [hsum] at hB
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h_diff : 0 < E.Z := by linarith
  have hcard0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have h_loc_2861 : (0 : ℝ) ≤ (E.Z ^ (κ + k + 1))⁻¹ := by positivity
  have hb1 : (Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ E.Z ^ κ * (E.Z ^ (κ + k + 1))⁻¹ :=
    (mul_le_mul_of_nonneg_left h_loc_6344 hcard0).trans (mul_le_mul_of_nonneg_right hcard h_loc_2861)
  have hb2 : E.Z ^ κ * (E.Z ^ (κ + k + 1))⁻¹ = (E.Z ^ k)⁻¹ * E.Z⁻¹ := by
    rw [pow_add, pow_add, pow_one]
    field_simp
  have h_mem_2364 : 2 * ((E.Z ^ k)⁻¹ * E.Z⁻¹) ≤ (E.Z ^ k)⁻¹ := by
    have h_loc_21736 : 0 < (E.Z ^ k)⁻¹ := by positivity
    have h2' : 2 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one h_diff]
      linarith
    calc 2 * ((E.Z ^ k)⁻¹ * E.Z⁻¹) = 2 * E.Z⁻¹ * (E.Z ^ k)⁻¹ := by ring
      _ ≤ 1 * (E.Z ^ k)⁻¹ := by gcongr
      _ = (E.Z ^ k)⁻¹ := one_mul _
  have hA' := abs_le.mp hA
  have hB' := abs_le.mp hB
  rw [abs_le]
  constructor <;> linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.AdelicMeasure_1

end

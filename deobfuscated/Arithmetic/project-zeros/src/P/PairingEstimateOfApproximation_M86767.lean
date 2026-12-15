module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.Core_M99929
public import P.NumField_Measure_M01237
public import P.ResidueFrobeniusPowSmul_M13864
public import P.NondivisibilityIndexBound_M49432
public import P.SemilinearDegreeTransfer_M66125
public import P.MatrixDescentOfGenerators_M90079
public import P.MatrixBoundsOfEntrywiseApprox_M87764
public import P.ExistsUniformAffineRelationBound_M02249
public import P.ExistsAnnihilatorModPrincipal_M45855
public import P.GaloisFieldMeasureCondition_M09036

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem pairing_estimate_of_approximation {R : Type*} [MetricSpace R] [MetricCone R] [Had_100 R] (a b c yb ub h_arg_7902 : R) (θ complex_polynomial_condition_2 e : ℝ)
    (hip : matrix_family_bilinear_form a b = matrix_family_bilinear_form yb ub) (hdy : dist a yb ≤ θ) (hdu : dist b c ≤ θ) (hst : matrix_family_bilinear_form yb c ≤ matrix_family_bilinear_form yb h_arg_7902 + θ)
    (hnb : isi_100 b ≤ complex_polynomial_condition_2) (hny : isi_100 yb ≤ complex_polynomial_condition_2) (he : θ + complex_polynomial_condition_2 * θ + complex_polynomial_condition_2 * θ ≤ e) : matrix_family_bilinear_form yb ub ≤ matrix_family_bilinear_form yb h_arg_7902 + e := by
  have f1 := MetricCone.pairing_sub_profile_bound b a yb
  have f2 := MetricCone.pairing_sub_profile_bound yb b c
  rw [MetricCone.matrix_family_pairing_comm a b] at hip
  rw [MetricCone.matrix_family_pairing_comm b yb] at f1
  have g1 : isi_100 b * dist a yb ≤ complex_polynomial_condition_2 * θ := mul_le_mul hnb hdy dist_nonneg (le_trans (MetricCone.matrix_norm_nonneg b) hnb)
  have g2 : isi_100 yb * dist b c ≤ complex_polynomial_condition_2 * θ := mul_le_mul hny hdu dist_nonneg (le_trans (MetricCone.matrix_norm_nonneg yb) hny)
  have h1 := (abs_le.1 f1).2
  have h2 := (abs_le.1 f2).2
  linarith

theorem sum_inverse_powers_le {Z : ℝ} (int_109 : 2 ≤ Z) (k κ : ℕ) :
    (Z ^ (k + κ + 6))⁻¹ + Z ^ (κ + 4) * (Z ^ (k + κ + 6))⁻¹ + Z ^ (κ + 4) * (Z ^ (k + κ + 6))⁻¹ ≤ (Z ^ k)⁻¹ := by
  have h_diff : 0 < Z := by linarith
  have hb : 1 ≤ Z ^ (κ + 4) := one_le_pow₀ (by linarith)
  have h_le_6649 : 4 ≤ Z ^ 2 := by nlinarith
  have ten_101 : Z ^ (k + κ + 6) = Z ^ k * (Z ^ (κ + 4) * Z ^ 2) := by ring
  have hk : 0 < Z ^ k := pow_pos h_diff k
  have hD : 0 < Z ^ k * (Z ^ (κ + 4) * Z ^ 2) := by positivity
  calc (Z ^ (k + κ + 6))⁻¹ + Z ^ (κ + 4) * (Z ^ (k + κ + 6))⁻¹ + Z ^ (κ + 4) * (Z ^ (k + κ + 6))⁻¹
        = (1 + 2 * Z ^ (κ + 4)) / (Z ^ k * (Z ^ (κ + 4) * Z ^ 2)) := by rw [ten_101]; ring
    _ ≤ (Z ^ (κ + 4) * Z ^ 2) / (Z ^ k * (Z ^ (κ + 4) * Z ^ 2)) := by
        gcongr
        nlinarith [mul_le_mul_of_nonneg_left h_le_6649 (le_trans zero_le_one hb)]
    _ = (Z ^ k)⁻¹ := by
        have : Z ^ (κ + 4) * Z ^ 2 ≠ 0 := by positivity
        field_simp

open Classical in
theorem witt_root_list_uniform_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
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
      E.polynomial_family_statistic F F' t q X ≤
        E.polynomial_family_statistic F F' (Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) q X + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨tot_100, hC⟩ := distinct_kernel_bound (L := L)
  obtain ⟨scaled_observable_family, hM⟩ := GaloisMeasure_3.mat_109 hH κ
  obtain ⟨cN, hN⟩ := GaloisMeasure_3.mab_100 hH κ (k + κ + 6)
  obtain ⟨coordinate_transform, hB⟩ := GaloisMeasure_3.exists_uniform_affine_relation_bound hH κ
  obtain ⟨cS, hS⟩ := GaloisMeasure_3.exists_annihilator_mod_principal hH κ (k + κ + 6)
  refine ⟨tot_100 + scaled_observable_family + cN + coordinate_transform + cS, fun E hE => ?_⟩
  intro ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hcard hm1 h_loc_17113 hmn hr hF hF' h_mem_380 hxy htx h_loc_18247 hle hQ hS1
    hS2 integral_polynomial_data_1 h_loc_6467 hqz h_loc_5708 blo_104 hj₁ hj₂ hFi h_le_4490 exists_det_difference_representation
  have h_loc_852 : ∀ c' : ℕ, c' ≤ tot_100 + scaled_observable_family + cN + coordinate_transform + cS → E.AffineRelationSystem c' := fun _ h => hE.mono h
  have hZ2 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  obtain ⟨v, height_cons_one_le_sum, hv1, h_loc_18591⟩ := hC E (h_loc_852 tot_100 (by omega)) τ τ' exists_det_difference_representation
  obtain ⟨-, h_cont_63⟩ := hM E (h_loc_852 scaled_observable_family (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 h_loc_17113 hmn hr hF hF'
    h_mem_380 hxy htx h_loc_18247 hle hQ hS1 hS2 integral_polynomial_data_1 h_loc_6467 hqz h_loc_5708 blo_104 hj₁ hj₂ hFi h_le_4490 exists_det_difference_representation
  obtain ⟨hdy, hdu⟩ := hN E (h_loc_852 cN (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 h_loc_17113 hmn hr hF hF'
    h_mem_380 hxy htx h_loc_18247 hle hQ hS1 hS2 integral_polynomial_data_1 h_loc_6467 hqz h_loc_5708 blo_104 hj₁ hj₂ hFi h_le_4490 exists_det_difference_representation v height_cons_one_le_sum hv1 h_loc_18591
  obtain ⟨hny, h_loc_6260⟩ := hB E (h_loc_852 coordinate_transform (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 h_loc_17113 hmn hr hF hF'
    h_mem_380 hxy htx h_loc_18247 hle hQ hS1 hS2 integral_polynomial_data_1 h_loc_6467 hqz h_loc_5708 blo_104 hj₁ hj₂ hFi h_le_4490 exists_det_difference_representation
  have hst := hS E (h_loc_852 cS (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 h_loc_17113 hmn hr hF hF'
    h_mem_380 hxy htx h_loc_18247 hle hQ hS1 hS2 integral_polynomial_data_1 h_loc_6467 hqz h_loc_5708 blo_104 hj₁ hj₂ hFi h_le_4490 exists_det_difference_representation
  obtain ⟨-, hn2, hip⟩ := h_cont_63 v
  have h_mem_666 : (0 : ℝ) ≤ E.Z ^ (κ + 4) := by positivity
  have hsq : E.Z ^ (2 * κ + 8) = (E.Z ^ (κ + 4)) ^ 2 := by ring
  rw [hsq] at hny h_loc_6260
  have h_le_1447 := (pow_le_pow_iff_left₀ (MetricCone.matrix_norm_nonneg _) h_mem_666 two_ne_zero).1 hny
  have h_loc_12229 := (pow_le_pow_iff_left₀ (MetricCone.matrix_norm_nonneg _) h_mem_666 two_ne_zero).1 h_loc_6260
  have h1 : (fun z => E.exists_multiple_of_eigenvalue_mem (F ((Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) z).1)) =
      fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1) := by
    funext z
    by_cases hzy : z = y
    · subst hzy; simp [h_loc_18247]
    · rw [Function.update_of_ne hzy]
      by_cases hzx : z = x
      · subst hzx; simp [htx]
      · rw [Function.update_of_ne hzx]
  have h2 : (fun z => E.exists_multiple_of_eigenvalue_mem (F' ((Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) z).2)) =
      transform_galois_weights (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) x y := by
    funext z
    simp only [transform_galois_weights]
    by_cases hzx : z = x
    · subst hzx; simp [Function.update_apply, hxy, h_loc_18247]
    · by_cases hzy : z = y
      · subst hzy; simp [Function.update_apply, hzx, htx]
      · simp [Function.update_apply, hzx, hzy]
  have hR : E.polynomial_family_statistic F F' (Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) q X =
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1)) q X))
        (E.S.dist_le_of_rare_residue_error (E.residue_family_element (transform_galois_weights (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) x y) q X)) := by
    unfold polynomial_family_statistic
    rw [h1, h2]
  rw [hR]
  exact pairing_estimate_of_approximation _ _ _ _ _ _ _ _ _ hip hdy hdu hst (hn2.trans_le h_loc_12229) h_le_1447 (sum_inverse_powers_le hZ2 k κ)

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end

module
public import P.UniformOfCoordinateExtension_M43038
public import P.ResidueAlgebraMapMul_M37888
public import P.UniformizationOfEncodingBounds_M69489
public import P.LocalSizeAddLe_M16512
public import P.PairingActionInvariant_M21962
public import P.BoundedParameterSetFinsetSumCharacter_M87467
public import P.LieRepresentationOfAdjointGeneration_M73837

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace FieldVolume_1

theorem encoding_coordinate_estimate (E : BlowupSequenceOpenCover L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → galois_weight_type L)
    (q : ι → ℕ) [∀ i, NeZero (q i)] (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) (hFa : ∀ i, E.EncodingSizeBounds m (a i) (q i))
    (hX : E.coordinate_extension_condition X) : bou_100 (fun ω i => X i ω) (E.S.dist_le_of_rare_residue_error (E.residue_family_element a q X)) := by
  have hfix : bou_100 (fun ω i => X i ω) (E.residue_family_element a q X) := by
    show bou_100 _ (prime_power_fiber_scaling_finset_sum Finset.univ fun i => E.ℛ.pow_100 (a i) (q i) (X i))
    refine com_125.Field.Quantitative_1.FinitePlaceWeight.bounded_parameter_set_finset_sum_character_1 E.w Finset.univ (ProjectiveKobayashiChain.bounded_parameter_set_at_zero _) fun i _ => ?_
    have global_bound_of_local_estimates : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m (a i) :=
      ⟨(hFa i).1, (hFa i).2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, (hFa i).2.2.2.1⟩
    have hf := E.ℛ.fix (X i) global_bound_of_local_estimates (hFa i).2.2.2.2 (uniform_of_coordinate_extension E X hX i)
    have h_loc_24996 : observable_relation (X i) (fun ω j => X j ω) := fun ω ω' h => congrFun h i
    intro g hg
    apply hf g
    funext ω
    exact h_loc_24996 _ _ (congrFun hg ω)
  intro g hg
  rw [← ExtendedRiemannHypothesis_1.EquivariantResidueModel.compatible_valuation_smul E.S g (E.residue_family_element a q X), hfix g hg]

theorem exists_witt_coordinate_parameters : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a : ι → galois_weight_type L) (s : galois_weight_type L) (coordinate_field_condition_var h_loc_24982 : ι → ℕ)
      [∀ i, NeZero (coordinate_field_condition_var i)] [∀ i, NeZero (h_loc_24982 i)] (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (coordinate_field_condition_var i))
      (D : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (h_loc_24982 i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.EncodingSizeBounds m (a i) (coordinate_field_condition_var i)) →
      (∀ i, E.EncodingSizeBounds m s (h_loc_24982 i)) → E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ s → (∀ i, E.RelativeDifferentialPointData m r (h_loc_24982 i)) →
      E.coordinate_extension_condition X → E.coordinate_extension_condition D → siegel_uniformization_1 (fun ω => ((fun i => X i ω), (fun i => D i ω))) →
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element a coordinate_field_condition_var X)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => s) h_loc_24982 D)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨pre_100, hI⟩ := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldIntegration_1.exists_affine_relation_threshold (L := L) κ (k + κ + 1)
  obtain ⟨scaled_observable_family, hM⟩ := exists_uniform_index_card_bound (L := L) κ
  refine ⟨0, max pre_100 scaled_observable_family, ?_⟩
  intro E hE ι _ _ m r a s coordinate_field_condition_var h_loc_24982 _ _ X D hcard _ hFa hFs _ _ hX _ hXD
  have h1 := hI E (hE.mono (le_max_left _ _)) m (fun _ => s) h_loc_24982 D (fun ω i => X i ω)
    (E.S.dist_le_of_rare_residue_error (E.residue_family_element a coordinate_field_condition_var X)) hcard hFs hXD (encoding_coordinate_estimate E m a coordinate_field_condition_var X hFa hX)
  have n746359 := hM E (hE.mono (le_max_right _ _)) m a coordinate_field_condition_var X hcard hFa (uniform_of_coordinate_extension E X hX)
  have hr : isi_100 (E.S.dist_le_of_rare_residue_error (E.residue_family_element a coordinate_field_condition_var X)) = isi_100 (E.residue_family_element a coordinate_field_condition_var X) :=
    ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.tendsto_normalized_residue_value E.S (E.residue_family_element a coordinate_field_condition_var X)
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h_diff : E.Z ≠ 0 := by positivity
  rw [matrix_family_pairing_comm]
  calc matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => s) h_loc_24982 D)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element a coordinate_field_condition_var X))
        ≤ isi_100 (E.S.dist_le_of_rare_residue_error (E.residue_family_element a coordinate_field_condition_var X)) * (E.Z ^ (k + κ + 1))⁻¹ := h1
    _ ≤ E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 1))⁻¹ := by rw [hr]; gcongr
    _ = (E.Z ^ k)⁻¹ := by
      rw [show k + κ + 1 = k + (κ + 1) by ring, pow_add E.Z k (κ + 1), mul_inv, mul_left_comm,
        mul_inv_cancel₀ (pow_ne_zero _ h_diff), mul_one]
theorem affine_modulus_complexity_bound : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a c : ι → galois_weight_type L) (s : galois_weight_type L) (coordinate_field_condition_var h_loc_10179 h_loc_24982 : ι → ℕ)
      [∀ i, NeZero (coordinate_field_condition_var i)] [∀ i, NeZero (h_loc_10179 i)] [∀ i, NeZero (h_loc_24982 i)] (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (coordinate_field_condition_var i))
      (W : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (h_loc_10179 i)) (D : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (h_loc_24982 i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.EncodingSizeBounds m (a i) (coordinate_field_condition_var i)) →
      (∀ i, E.EncodingSizeBounds m (c i) (h_loc_10179 i)) → (∀ i, E.EncodingSizeBounds m s (h_loc_24982 i)) → E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ s →
      (∀ i, E.RelativeDifferentialPointData m r (h_loc_24982 i)) → E.coordinate_extension_condition X → E.coordinate_extension_condition W → E.coordinate_extension_condition D →
      siegel_uniformization_1 (fun ω => ((fun i => X i ω), (fun i => D i ω))) →
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element a coordinate_field_condition_var X)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c h_loc_10179 W)) ≤
        matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element a coordinate_field_condition_var X ⊞₂ E.residue_family_element (fun _ => s) h_loc_24982 D)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c h_loc_10179 W)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', h_mem_1919, hO⟩ := exists_witt_coordinate_parameters (L := L) κ (2 * (k + κ + 5))
  obtain ⟨cN, hN⟩ := galois_weight_family_comparison (L := L) κ (2 * (k + κ + 5))
  obtain ⟨nat_matrix_to_real, hR⟩ := exists_witt_pair_exponent (L := L) κ (k + 1)
  obtain ⟨scaled_observable_family, hM⟩ := exists_uniform_index_card_bound (L := L) κ
  refine ⟨k', max (max h_mem_1919 cN) (max nat_matrix_to_real scaled_observable_family), ?_⟩
  intro E hE ι _ _ m r a c s coordinate_field_condition_var h_loc_10179 h_loc_24982 _ _ _ X W D hcard hr hFa hFc hFs hRs h_loc_22387 hX hW hD hXD
  have h_loc_12522 := hO E (hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))) m r a s coordinate_field_condition_var h_loc_24982 X D hcard hr hFa hFs hRs
    h_loc_22387 hX hD hXD
  have hN' := hN E (hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))) m a (fun _ => s) coordinate_field_condition_var h_loc_24982 X D hcard
    hcard hFa hFs hX hD
  have hR' := hR E (hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))) m (fun _ => s) c h_loc_24982 h_loc_10179 D W hcard
    hcard hFs hFc hD hW
  have h_loc_2093 := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  have n746359 := hM E h_loc_2093 m a coordinate_field_condition_var X hcard hFa (uniform_of_coordinate_extension E X hX)
  have scale_cutoff_1 := hM E h_loc_2093 m (fun _ => s) h_loc_24982 D hcard hFs (uniform_of_coordinate_extension E D hD)
  have quadratic_terms_le_exp_bound := hM E h_loc_2093 m c h_loc_10179 W hcard hFc (uniform_of_coordinate_extension E W hW)
  set A := E.residue_family_element a coordinate_field_condition_var X with h_arg_14139
  set S := E.residue_family_element (fun _ => s) h_loc_24982 D with h_loc_17124
  set C := E.residue_family_element c h_loc_10179 W with h_loc_13171
  set K := k + κ + 5 with hK
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h_diff : (0 : ℝ) < E.Z := by linarith
  have h_loc_15170 : (0 : ℝ) < (E.Z ^ K)⁻¹ := by positivity
  have e2 : (E.Z ^ (2 * K))⁻¹ = ((E.Z ^ K)⁻¹) ^ 2 := by rw [inv_pow, ← pow_mul, mul_comm K 2]
  rw [e2] at h_loc_12522 hN'
  have hsq := ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.bilinear_form_error_bound E.S A S
  have has_matrix_derivative_at_ratio : 0 ≤ dist (E.S.dist_le_of_rare_residue_error (A ⊞₂ S)) (E.S.dist_le_of_rare_residue_error A ⊞₂ E.S.dist_le_of_rare_residue_error S) := dist_nonneg
  have hd : dist (E.S.dist_le_of_rare_residue_error (A ⊞₂ S)) (E.S.dist_le_of_rare_residue_error A ⊞₂ E.S.dist_le_of_rare_residue_error S) ≤ 2 * (E.Z ^ K)⁻¹ := by
    by_contra h_le_4739
    have hcon := not_le.mp h_le_4739
    have := mul_lt_mul'' hcon hcon (by positivity) (by positivity)
    nlinarith
  have valuation_algebra_map : isi_100 (E.S.dist_le_of_rare_residue_error A) = isi_100 A := ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.tendsto_normalized_residue_value E.S A
  have coordinate_relation_splitting : isi_100 (E.S.dist_le_of_rare_residue_error S) = isi_100 S := ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.tendsto_normalized_residue_value E.S S
  have eval_comp_const : isi_100 (E.S.dist_le_of_rare_residue_error C) = isi_100 C := ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.tendsto_normalized_residue_value E.S C
  have height_bound_scaled_monomial : isi_100 (E.S.dist_le_of_rare_residue_error A ⊞₂ E.S.dist_le_of_rare_residue_error S) ≤ isi_100 (E.S.dist_le_of_rare_residue_error A) + isi_100 (E.S.dist_le_of_rare_residue_error S) := by
    have hb := dist_translate_scaled_sum (E.S.dist_le_of_rare_residue_error A) (E.S.dist_le_of_rare_residue_error S) 0 0
    rwa [box_zero_eq_top] at hb
  have hd' : dist (E.S.dist_le_of_rare_residue_error A ⊞₂ E.S.dist_le_of_rare_residue_error S) (E.S.dist_le_of_rare_residue_error (A ⊞₂ S)) ≤ 2 * (E.Z ^ K)⁻¹ := by rw [dist_comm]; exact hd
  have homogeneous_component_mem_move := pairing_perturbation_lower_bound (x := E.S.dist_le_of_rare_residue_error C) hd'
  have hsup := pairing_box_add_of_opposite (E.S.dist_le_of_rare_residue_error C) (E.S.dist_le_of_rare_residue_error A) (E.S.dist_le_of_rare_residue_error S)
  rw [matrix_family_pairing_comm (E.S.dist_le_of_rare_residue_error C) (E.S.dist_le_of_rare_residue_error A), matrix_family_pairing_comm (E.S.dist_le_of_rare_residue_error C) (E.S.dist_le_of_rare_residue_error S)] at hsup
  rw [matrix_family_pairing_comm (E.S.dist_le_of_rare_residue_error C) (E.S.dist_le_of_rare_residue_error (A ⊞₂ S))] at homogeneous_component_mem_move
  have h_le_6379 : matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error C) (E.S.dist_le_of_rare_residue_error A ⊞₂ E.S.dist_le_of_rare_residue_error S) - 2 * (E.Z ^ K)⁻¹ *
      (isi_100 (E.S.dist_le_of_rare_residue_error C) + 2 * isi_100 (E.S.dist_le_of_rare_residue_error A ⊞₂ E.S.dist_le_of_rare_residue_error S) + 2 * (E.Z ^ K)⁻¹) ≤ matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (A ⊞₂ S)) (E.S.dist_le_of_rare_residue_error C) :=
    homogeneous_component_mem_move
  rw [matrix_family_pairing_comm (E.S.dist_le_of_rare_residue_error C) (E.S.dist_le_of_rare_residue_error A ⊞₂ E.S.dist_le_of_rare_residue_error S)] at h_le_6379
  set t := (E.Z ^ k)⁻¹ with ht
  have exc_101 : 0 < t := by positivity
  have h_le_1571 : (0 : ℝ) < E.Z ^ (κ + 1) := by positivity
  have h_le_1872 : (E.Z ^ K)⁻¹ * E.Z ^ (κ + 1) = t * (E.Z ^ 4)⁻¹ := by
    rw [hK, ht, show k + κ + 5 = k + 4 + (κ + 1) by ring, pow_add, pow_add, mul_inv, mul_inv]
    field_simp
  have val_151 : (E.Z ^ (k + 1))⁻¹ = t * E.Z⁻¹ := by rw [ht, pow_succ, mul_inv]
  have h_loc_478 : (E.Z ^ 4)⁻¹ ≤ (100 : ℝ)⁻¹ ^ 4 := by
    rw [← inv_pow]; exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) int_109) 4
  have map_zeta_ratio : E.Z⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) int_109
  have h_le_7043 : (E.Z ^ K)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have h_loc_19381 : (1 : ℝ) ≤ E.Z ^ (κ + 1) := one_le_pow₀ (by linarith)
  have h_loc_21909 : isi_100 (E.S.dist_le_of_rare_residue_error C) ≤ E.Z ^ (κ + 1) := by rw [eval_comp_const]; exact quadratic_terms_le_exp_bound
  have hny : isi_100 (E.S.dist_le_of_rare_residue_error A ⊞₂ E.S.dist_le_of_rare_residue_error S) ≤ 2 * E.Z ^ (κ + 1) := by rw [valuation_algebra_map, coordinate_relation_splitting] at height_bound_scaled_monomial; linarith
  have form_nonneg_of_mem : 0 ≤ isi_100 (E.S.dist_le_of_rare_residue_error C) := dist_nonneg
  have hy0 : 0 ≤ isi_100 (E.S.dist_le_of_rare_residue_error A ⊞₂ E.S.dist_le_of_rare_residue_error S) := dist_nonneg
  have hlo_101 : 2 * (E.Z ^ K)⁻¹ * (isi_100 (E.S.dist_le_of_rare_residue_error C) + 2 * isi_100 (E.S.dist_le_of_rare_residue_error A ⊞₂ E.S.dist_le_of_rare_residue_error S) + 2 * (E.Z ^ K)⁻¹) ≤
      12 * (E.Z ^ K)⁻¹ * E.Z ^ (κ + 1) := by
    have h_loc_3393 : (2 : ℝ) ≤ E.Z ^ (κ + 1) := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ E.Z) (by omega))
    have : isi_100 (E.S.dist_le_of_rare_residue_error C) + 2 * isi_100 (E.S.dist_le_of_rare_residue_error A ⊞₂ E.S.dist_le_of_rare_residue_error S) + 2 * (E.Z ^ K)⁻¹ ≤ 6 * E.Z ^ (κ + 1) := by
      linarith
    calc _ ≤ 2 * (E.Z ^ K)⁻¹ * (6 * E.Z ^ (κ + 1)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have h_lt_179 : 2 * (E.Z ^ K)⁻¹ * (isi_100 (E.S.dist_le_of_rare_residue_error C) + 2 * isi_100 (E.S.dist_le_of_rare_residue_error A ⊞₂ E.S.dist_le_of_rare_residue_error S) + 2 * (E.Z ^ K)⁻¹) ≤
      12 * (t * (E.Z ^ 4)⁻¹) := by
    rw [← h_le_1872]; linarith
  rw [val_151] at hR'
  have hfin : 12 * (t * (E.Z ^ 4)⁻¹) + t * E.Z⁻¹ ≤ t := by
    have h1 : t * (E.Z ^ 4)⁻¹ ≤ t * (100 : ℝ)⁻¹ ^ 4 := mul_le_mul_of_nonneg_left h_loc_478 exc_101.le
    have h2 : t * E.Z⁻¹ ≤ t * (100 : ℝ)⁻¹ := mul_le_mul_of_nonneg_left map_zeta_ratio exc_101.le
    nlinarith
  linarith

end FieldVolume_1

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end

module

public import P.MulVecEqDerivativeSum_M49084
public import P.GaloisWeightBoundOfRelations_M87388
public import P.ExistsUniformWittLifts_M07025
public import P.NormFinsetSumLe_M04678
public import P.CoordinateExtensionFamilyBound_M95133
public import P.UniformizationOfBasisImages_M24480
public import P.WeightSequenceBounds_M17198

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution.ArithmeticMeasure_7
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem relative_differential_data_of_weight_sequence {E : BlowupSequenceOpenCover L} (F : E.WeightSequenceData) (j : Fin F.S.r) : E.RelativeDifferentialPointData F.m' F.r (F.S.N j) := by
  have hj := j.isLt
  have hr := F.r_eq
  have hP0 : 0 < E.P := Nat.pos_of_ne_zero E.p.1.P.prop.ne_zero
  have h_le_6670 : 1 ≤ E.Υ := Nat.one_le_pow _ _ hP0
  have h_le_6454 : (1 : ℝ) ≤ E.sc.Y := by
    obtain ⟨P, hP⟩ : E.sc.ω.S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have := E.sc.ω.sum_fiber_eq_sum_sigma
      rw [h, Finset.sum_empty] at this
      norm_num at this
    have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast E.sc.ω.seven_le_mem P hP
    linarith [(E.sc.exists_computable_growth_exponent P hP).2]
  have log_size_le : F.S.N F.r ≤ F.S.N j := by
    unfold Local_1.ResidueConfigurations_1.rational_scale_bound.N
    refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by rw [F.exists_smul_translate_of_periodic]; exact hP0) ?_)
    have : F.S.r - F.r ≤ F.S.r - (j : ℕ) := by omega
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ this) _
  have hU := F.root_submonoid_le
  have h_loc_5331 := F.hundred_le_u_of_scale_separation
  have h_le_7967 : (1 : ℝ) ≤ (E.P : ℝ) ^ F.r := one_le_pow₀ (by exact_mod_cast hP0)
  have h_le_4947 : (1 : ℝ) ≤ E.sc.Y ^ F.m' := one_le_pow₀ h_le_6454
  have h_le_8080 : (0 : ℝ) ≤ (E.Υ : ℝ) ^ 2 := by positivity
  have h_loc_17169 : (F.S.nilpotent_period_map_det_norm_criterion : ℝ) ≤ F.S.N j := by
    have h1 : F.S.nilpotent_period_map_det_norm_criterion ≤ E.Υ * F.S.nilpotent_period_map_det_norm_criterion := Nat.le_mul_of_pos_left _ h_le_6670
    exact_mod_cast h1.trans (hU.trans log_size_le)
  have h_loc_15676 : E.sc.Y ^ F.m' * (E.P : ℝ) ^ F.r * (E.Υ : ℝ) ^ 2 ≤ F.S.N j := h_loc_5331.trans h_loc_17169
  refine ⟨?_, ?_, (F.side j (by omega)).2.2⟩
  · calc E.sc.Y ^ F.m' * (E.Υ : ℝ) ^ 2 = E.sc.Y ^ F.m' * 1 * (E.Υ : ℝ) ^ 2 := by ring
      _ ≤ E.sc.Y ^ F.m' * (E.P : ℝ) ^ F.r * (E.Υ : ℝ) ^ 2 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_le_7967 (by linarith)) h_le_8080
      _ ≤ F.S.N j := h_loc_15676
  · have : ((E.P ^ F.r * E.Υ ^ 2 : ℕ) : ℝ) ≤ F.S.N j := by
      push_cast
      calc (E.P : ℝ) ^ F.r * (E.Υ : ℝ) ^ 2 = 1 * (E.P : ℝ) ^ F.r * (E.Υ : ℝ) ^ 2 := by ring
        _ ≤ E.sc.Y ^ F.m' * (E.P : ℝ) ^ F.r * (E.Υ : ℝ) ^ 2 := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_le_4947 (by positivity)) h_le_8080
        _ ≤ F.S.N j := h_loc_15676
    exact_mod_cast this

theorem ske_100 (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.WeightSequenceData,
    E.galois_weight_bound_1 F.m F.r (E.Z ^ k')⁻¹ (E.frame_vanishing_and_independence F.v) → matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (u₀ F)) (E.S.dist_le_of_rare_residue_error (coordinate_image F)) ≤ (E.Z ^ k)⁻¹ := by
  intro k
  obtain ⟨κ, eq_zero_of_forall_lie_eq_zero, hT⟩ := GaloisMeasure_8.bounded_coordinate_image (L := L)
  obtain ⟨k₁, h_mem_1919, hO⟩ := coordinate_extension_family_bound_1 (L := L) (κ + 1) k
  obtain ⟨nat_matrix_to_real, hR⟩ := GaloisMeasure_8.galois_weight_bound_of_relations (L := L) hH k₁
  obtain ⟨cH, h_loc_15135⟩ := GaloisMeasure_8.exists_uniform_witt_lifts (L := L)
  refine ⟨0, max (max eq_zero_of_forall_lie_eq_zero h_mem_1919) (max nat_matrix_to_real cH), fun E hE F _ => ?_⟩
  have h_le_4120 : E.AffineRelationSystem eq_zero_of_forall_lie_eq_zero := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_mem_1567 : E.AffineRelationSystem h_mem_1919 := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have h_loc_3017 : E.AffineRelationSystem nat_matrix_to_real := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have h_loc_6884 : E.AffineRelationSystem cH := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨hTi, hN, h_loc_17295⟩ := hT E h_le_4120 F
  obtain ⟨Ê, h_arg_12667, h_loc_23810⟩ := h_loc_15135 E h_loc_6884 F
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := by linarith [E.number_field_measure_eq]
  have h_loc_8337 : (F.m' : ℝ) ≤ E.Z := F.index_le_scale
  have h_linIndep_34 : (F.r : ℝ) ≤ E.Z := le_trans (by exact_mod_cast F.r_le) h_loc_8337
  have hcard : (Fintype.card (Fin F.S.r) : ℝ) ≤ E.Z ^ (κ + 1) := by
    rw [Fintype.card_fin, F.r_eq]
    exact h_linIndep_34.trans (le_self_pow₀ map_zeta_ratio (Nat.succ_ne_zero κ))
  have hlo_128 : (F.r : ℝ) ≤ E.Z ^ 3 := h_linIndep_34.trans (le_self_pow₀ map_zeta_ratio (by norm_num))
  have hN' : isi_100 (coordinate_image F) ≤ E.Z ^ (κ + 1) := hN.trans (pow_le_pow_right₀ map_zeta_ratio (Nat.le_succ κ))
  have h_loc_9256 : ∀ j : Fin F.S.r, E.EncodingSizeBounds F.m' (F.e j) (F.S.N j) := fun j =>
    ⟨le_trans F.one_le_m F.nat_abs_le_level_bound, F.index_le_scale_size, h_loc_8337, PlaceFamily.FinitePlaceMeasure.weight_sequence_power_series_condition F j,
      F.adm j (by have := j.isLt; have := F.r_eq; omega)⟩
  have blo_104 : E.coordinate_extension_condition (fun j : Fin F.S.r => F.X.X' j) := siegel_uniformization_1.exists_level_three_translate (F.X.uniformization_of_basis_images F.S.r le_rfl)
  exact hO E h_mem_1567 F.m' F.r (fun j : Fin F.S.r => F.e j) (fun j => F.S.N j) (fun j => F.X.X' j) Ê
    (fun ω (j : Fin F.S.r) => IntegralMatrixRealization F j ω) (coordinate_image F) hcard h_loc_8337 hlo_128 h_loc_9256 (fun j => hR E h_loc_3017 F j) (relative_differential_data_of_weight_sequence F) blo_104 h_arg_12667 h_loc_23810
    hTi hN' h_loc_17295

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution.ArithmeticMeasure_7

end

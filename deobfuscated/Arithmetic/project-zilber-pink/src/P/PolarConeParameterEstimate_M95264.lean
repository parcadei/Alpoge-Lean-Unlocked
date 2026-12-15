module

public import P.ScaledDistanceComparison_M31661
public import P.SatisfiesMaskedBounds_M82434
public import P.FinsetSumCharacterCongr_M50030

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis

variable {A : DenseRationalPlaceSystem}

theorem polar_cone_parameter_estimate (hI : masked_coefficient_condition_1 A) (ℓ : Nat.Primes) {Γ Δ : Type} [Fintype Γ] {E : characteristic_locus → Γ} (hE : siegel_uniformization_1 E)
    {Z : characteristic_locus → Δ} (hi : Indep E Z) {q y : A.M.F} (hq : bou_100 Z q) (tan_101 : q.mul_volume_ball_le_lintegral_of_circle_average = 0) (hy : bou_100 Z y)
    (hy0 : y.mul_volume_ball_le_lintegral_of_circle_average = 0) (t : ℝ≥0) :
    (A.pl ℓ).b y ((A.pl ℓ).exists_fixed_tripotent_of_idempotent (q ⊞₂ t • witt_lift_matrix_condition A.toNormalizedMeasureAction E)) ≤ (A.pl ℓ).b y ((A.pl ℓ).exists_fixed_tripotent_of_idempotent q) := by
  classical
  obtain ⟨B, h_loc_14001, h_mem_481⟩ := siegel_uniformization_1.periodic_relation_of_coefficients hE hi
  have hFE : witt_lift_matrix_condition A.toNormalizedMeasureAction E = B.top A.toNormalizedMeasureAction := by
    unfold witt_lift_matrix_condition FilteredNilpotentGenerators.top
    rw [h_loc_14001]
  rw [hFE]
  set 𝒦 : Set A.M.F := {x | x.mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ B.power_series_evaluation_condition x} with h_arg_6685
  have h_loc_5357 : BoxCone 𝒦 := by
    refine ⟨⟨Mri_100.projection_eq_zero_of_galois, (box_cone_and_is_closed (X := A.M.F) B).1.zero⟩, ?_, ?_⟩
    · intro c x hx
      exact ⟨by rw [Mri_100.residue_weight_eq_succ, hx.1, mul_zero], (box_cone_and_is_closed (X := A.M.F) B).1.smul c x hx.2⟩
    · intro x hx x' hx'
      exact ⟨by rw [Mri_100.filtration_sum_projection, hx.1, hx'.1, add_zero], (box_cone_and_is_closed (X := A.M.F) B).1.box x hx.2 x' hx'.2⟩
  have h_mem_460 : ∀ x ∈ 𝒦, mem_polar_cone_1 x ∧ B.power_series_evaluation_condition x := fun x hx => ⟨mem_polar_cone_of_action_eq_zero hx.1, hx.2⟩
  have h_ne_zero_8 : (B.top A.toNormalizedMeasureAction).mul_volume_ball_le_lintegral_of_circle_average = 0 := (B.preserved_under_nonneg_shift (W := A.toNormalizedMeasureAction)).1.mul_volume_ball_le_lintegral_of_circle_average
  have h_loc_7973 : (B.exi_106 A.toNormalizedMeasureAction).mul_volume_ball_le_lintegral_of_circle_average = 0 := (B.preserved_under_nonneg_shift (W := A.toNormalizedMeasureAction)).2.mul_volume_ball_le_lintegral_of_circle_average
  have h_mem_1745 : t • B.top A.toNormalizedMeasureAction ∈ 𝒦 := h_loc_5357.smul t _ ⟨h_ne_zero_8, (FilteredNilpotentGenerators.power_series_evaluation_conditions (W := A.toNormalizedMeasureAction) B).1⟩
  have h_mem_2224 : t • B.exi_106 A.toNormalizedMeasureAction ∈ 𝒦 := h_loc_5357.smul t _ ⟨h_loc_7973, (FilteredNilpotentGenerators.power_series_evaluation_conditions (W := A.toNormalizedMeasureAction) B).2⟩
  have h_loc_7688 : B.uniform_polynomial_criterion A.toNormalizedMeasureAction q := bou_100.exists_common_exceptional_integer hq h_mem_481
  have h_loc_2404 : B.uniform_polynomial_criterion A.toNormalizedMeasureAction y := bou_100.exists_common_exceptional_integer hy h_mem_481
  have h_loc_22796 : B.uniform_polynomial_criterion A.toNormalizedMeasureAction (0 : A.M.F) := bou_100.exists_common_exceptional_integer ((box_cone_and_is_closed_of_bounded_parameters Z).1.zero) h_mem_481
  have height_bound_prod := dist_sum_sq_eq_of_box_cone h_loc_5357 h_mem_460 h_mem_1745 h_mem_2224 h_loc_7688 h_loc_22796
  have h_loc_17436 := dist_sum_sq_eq_of_box_cone h_loc_5357 h_mem_460 h_mem_1745 h_mem_1745 h_loc_7688 h_loc_22796
  have hnt : B.exi_106 A.toNormalizedMeasureAction ⊞₂ B.top A.toNormalizedMeasureAction = 0 := PrimeIndexedMeasures.boundary_add_top_eq_zero (W := A.toNormalizedMeasureAction) B
  have hsq : isi_100 (B.exi_106 A.toNormalizedMeasureAction) ^ 2 + isi_100 (B.top A.toNormalizedMeasureAction) ^ 2 + 2 * matrix_family_bilinear_form (B.exi_106 A.toNormalizedMeasureAction) (B.top A.toNormalizedMeasureAction) = 0 := by
    rw [← norm_add_sq_1, hnt, prime_local_map_zero]; ring
  have h_le_4126 : |matrix_family_bilinear_form (B.exi_106 A.toNormalizedMeasureAction) (B.top A.toNormalizedMeasureAction)| ≤ isi_100 (B.exi_106 A.toNormalizedMeasureAction) * isi_100 (B.top A.toNormalizedMeasureAction) := abs_bilinear_form_le_1 _ _
  have hnn : isi_100 (B.exi_106 A.toNormalizedMeasureAction) = isi_100 (B.top A.toNormalizedMeasureAction) := by
    have has_independent_restrictions : -(isi_100 (B.exi_106 A.toNormalizedMeasureAction) * isi_100 (B.top A.toNormalizedMeasureAction)) ≤
        matrix_family_bilinear_form (B.exi_106 A.toNormalizedMeasureAction) (B.top A.toNormalizedMeasureAction) := by
      linarith [neg_abs_le (matrix_family_bilinear_form (B.exi_106 A.toNormalizedMeasureAction) (B.top A.toNormalizedMeasureAction))]
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : (isi_100 (B.exi_106 A.toNormalizedMeasureAction) - isi_100 (B.top A.toNormalizedMeasureAction)) ^ 2 =
        isi_100 (B.exi_106 A.toNormalizedMeasureAction) ^ 2 + isi_100 (B.top A.toNormalizedMeasureAction) ^ 2 -
          2 * (isi_100 (B.exi_106 A.toNormalizedMeasureAction) * isi_100 (B.top A.toNormalizedMeasureAction)) := by ring
    have h1 : (isi_100 (B.exi_106 A.toNormalizedMeasureAction) - isi_100 (B.top A.toNormalizedMeasureAction)) ^ 2 ≤ 0 := by
      rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]; linarith [hsq, has_independent_restrictions]
    have h2 : isi_100 (B.exi_106 A.toNormalizedMeasureAction) - isi_100 (B.top A.toNormalizedMeasureAction) = 0 :=
      pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h1 (sq_nonneg _))
    linarith
  have h_loc_8127 : matrix_family_bilinear_form (B.top A.toNormalizedMeasureAction) (B.exi_106 A.toNormalizedMeasureAction) = -isi_100 (B.top A.toNormalizedMeasureAction) ^ 2 := by
    have h3 := hsq
    rw [hnn] at h3
    rw [matrix_family_pairing_comm]; linarith
  have hsum : t • B.exi_106 A.toNormalizedMeasureAction ⊞₂ t • B.top A.toNormalizedMeasureAction = 0 := by rw [← smul_metric_cone_box, hnt, MetricCone.smul_zero_1]
  have hx0 : (q ⊞₂ t • B.top A.toNormalizedMeasureAction).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.filtration_sum_projection, tan_101, Mri_100.residue_weight_eq_succ, h_ne_zero_8]; ring
  have hu0 : (t • B.exi_106 A.toNormalizedMeasureAction).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.residue_weight_eq_succ, h_loc_7973, mul_zero]
  have h_ne_zero_415 : (t • B.top A.toNormalizedMeasureAction).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.residue_weight_eq_succ, h_ne_zero_8, mul_zero]
  have hiso : ∀ c : ℝ≥0, dist ((A.pl ℓ).exists_fixed_tripotent_of_idempotent (c • t • B.exi_106 A.toNormalizedMeasureAction)) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent (c • t • B.top A.toNormalizedMeasureAction)) =
      c * dist (t • B.exi_106 A.toNormalizedMeasureAction) (t • B.top A.toNormalizedMeasureAction) := by
    intro c
    have hR : (c : ℝ) * dist (t • B.exi_106 A.toNormalizedMeasureAction) (t • B.top A.toNormalizedMeasureAction) =
        dist ((c * t) • B.exi_106 A.toNormalizedMeasureAction) ((c * t) • B.top A.toNormalizedMeasureAction) := by
      rw [MetricCone.dist_smul_smul, MetricCone.dist_smul_smul, NNReal.coe_mul, mul_assoc]
    rw [smul_smul, smul_smul, hR]
    by_cases ha : c * t = 0
    · rw [ha, MetricCone.zero_smul', MetricCone.zero_smul', dist_self, dist_self]
    · have h_lt_942 : (0 : ℝ) < ((c * t : ℝ≥0) : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ha)
      have hxt : (configuration_space.F (Setoid.ker E)).EventualResidueModel := eventual_residue_model_of_local hE.1
      have hxn : ((configuration_space.finite_family_element ⊤ B.I).move B.g.1).EventualResidueModel := (eventual_residue_model_top B.I).move B.g.2
      have h_loc_10318 : B.top A.toNormalizedMeasureAction = A.F (configuration_space.F (Setoid.ker E)) := by
        unfold FilteredNilpotentGenerators.top; rw [h_loc_14001]
      have h_loc_13314 : B.exi_106 A.toNormalizedMeasureAction = A.F ((configuration_space.finite_family_element ⊤ B.I).move B.g.1) := by
        unfold FilteredNilpotentGenerators.exi_106 finite_coordinate_element
        rw [NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.configuration_map_equivariant _ _ (eventual_residue_model_top B.I)]
      obtain ⟨GeneratedFunctionAlgebra, hIn⟩ := hxn
      obtain ⟨complex_scalar_tuple_condition, h_loc_24784⟩ := hxt
      have hpn : (((configuration_space.finite_family_element ⊤ B.I).move B.g.1).eval_weighted_homogeneous_scale ((c * t : ℝ≥0) : ℝ)).EventualResidueModel := ⟨GeneratedFunctionAlgebra, hIn.eval_weighted_homogeneous_scale h_lt_942⟩
      have exists_ad_nilpotent_eigenvector_of_row_pairings : ((configuration_space.F (Setoid.ker E)).eval_weighted_homogeneous_scale ((c * t : ℝ≥0) : ℝ)).EventualResidueModel := ⟨complex_scalar_tuple_condition, h_loc_24784.eval_weighted_homogeneous_scale h_lt_942⟩
      have hsn : (c * t) • B.exi_106 A.toNormalizedMeasureAction = A.F (((configuration_space.finite_family_element ⊤ B.I).move B.g.1).eval_weighted_homogeneous_scale ((c * t : ℝ≥0) : ℝ)) := by
        rw [h_loc_13314, A.toNormalizedMeasureAction.scale (c * t) _ ha ⟨GeneratedFunctionAlgebra, hIn⟩]
      have hst : (c * t) • B.top A.toNormalizedMeasureAction = A.F ((configuration_space.F (Setoid.ker E)).eval_weighted_homogeneous_scale ((c * t : ℝ≥0) : ℝ)) := by
        rw [h_loc_10318, A.toNormalizedMeasureAction.scale (c * t) _ ha ⟨complex_scalar_tuple_condition, h_loc_24784⟩]
      have hm1 : ((c * t) • B.exi_106 A.toNormalizedMeasureAction).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.residue_weight_eq_succ, h_loc_7973, mul_zero]
      have par_101 : ((c * t) • B.top A.toNormalizedMeasureAction).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.residue_weight_eq_succ, h_ne_zero_8, mul_zero]
      have key := hI ℓ _ _ hpn exists_ad_nilpotent_eigenvector_of_row_pairings
      rw [← hsn, ← hst, normalize_eq_self_of_zero hm1, normalize_eq_self_of_zero par_101] at key
      exact key
  have hip : matrix_family_bilinear_form (q ⊞₂ t • B.top A.toNormalizedMeasureAction) (t • B.exi_106 A.toNormalizedMeasureAction) + matrix_family_bilinear_form (q ⊞₂ t • B.top A.toNormalizedMeasureAction) (t • B.top A.toNormalizedMeasureAction) = 0 := by
    have e1 : matrix_family_bilinear_form (q ⊞₂ t • B.top A.toNormalizedMeasureAction) (t • B.exi_106 A.toNormalizedMeasureAction) = matrix_family_bilinear_form (t • B.top A.toNormalizedMeasureAction) (t • B.exi_106 A.toNormalizedMeasureAction) + matrix_family_bilinear_form q 0 := by
      rw [binary_sum_comm q, ← height_bound_prod.2.1, box_zero_eq_top]
    have e2 : matrix_family_bilinear_form (q ⊞₂ t • B.top A.toNormalizedMeasureAction) (t • B.top A.toNormalizedMeasureAction) = matrix_family_bilinear_form (t • B.top A.toNormalizedMeasureAction) (t • B.top A.toNormalizedMeasureAction) + matrix_family_bilinear_form q 0 := by
      rw [binary_sum_comm q, ← h_loc_17436.2.1, box_zero_eq_top]
    have e0 : matrix_family_bilinear_form q (0 : A.M.F) = 0 := by
      have := bilinear_form_smul_invariant (1 : ℝ≥0) (0 : ℝ≥0) q q
      rw [one_smul, MetricCone.zero_smul'] at this
      rw [this]; simp
    rw [e1, e2, e0, bilinear_form_smul_invariant, bilinear_form_smul_invariant, h_loc_8127, pairing_self_eq_norm_sq]; ring
  have h_loc_99 : matrix_family_bilinear_form y (t • B.exi_106 A.toNormalizedMeasureAction) = 0 := by
    rw [matrix_family_pairing_comm]; exact bilinear_form_eq_zero_of_polar_1 (mem_polar_cone_of_action_eq_zero hu0) (h_loc_5357.smul t _ ⟨h_loc_7973, (FilteredNilpotentGenerators.power_series_evaluation_conditions (W := A.toNormalizedMeasureAction) B).2⟩).2 h_loc_2404
  have hlo_120 : (q ⊞₂ t • B.top A.toNormalizedMeasureAction) ⊞₂ t • B.exi_106 A.toNormalizedMeasureAction = q := by
    have := height_bound_prod.2.2
    rw [box_zero_eq_top, box_zero_eq_top] at this
    rw [binary_sum_comm q, this, binary_sum_comm (t • B.top A.toNormalizedMeasureAction), hsum, zero_box_add_1]
  have key := scaled_distance_comparison (A.pl ℓ) hx0 hu0 h_ne_zero_415 hy0 hsum hiso hip
  rw [h_loc_99, add_zero, hlo_120] at key
  exact key

end com_125

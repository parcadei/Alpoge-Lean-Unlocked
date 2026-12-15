module
public import P.ExistsAlgClosedValuationExtension_M10891
import P.OriginMemClosedFamily_M25786
import P.ResidueMapPreservesInvariants_M93060
import P.BoundAfterSpecialization_M96062
import P.Place_M18843
import P.Bounded_M58991
import P.ExistsContinuousPolynomialDividedDiffe_M64608
import P.ResidueWeightEqSucc_M71103
import P.DistNormalizeLeOfZero_M88122
import P.NormKroneckerEqMul_M07387
import P.FiltrationSumProjection_M65838
import P.BoundedFiltration_M26432

@[expose] public section

noncomputable section
namespace com_125.Field.PrimeIdealModel
open Ari_102 MetricCone
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeIdealModel 𝔽 O M P 𝔓} {ι : O →+* prime_field_alg_closure P} {R : Fin_101.{0} (prime_field_alg_closure P)}

theorem residue_pairing_lower_bound (Z : GradedCoefficientSystem B ι R) {y z : M.F} (hy : (Set.range y.step).Finite)
    (hz : (Set.range z.step).Finite) (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) :
    B.exists_alg_closed_valuation_extension.b y (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent z) ≤ matrix_family_bilinear_form (Z.map_105 y) (Z.map_105 z).exists_maximal_ideal_of_valuation := by
  have form_nonneg_of_mem : B.exists_alg_closed_valuation_extension.compact_chart_density_gluing (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent z) = 0 := (B.exists_alg_closed_valuation_extension.filtration_projection_properties z z).2.1
  rw [B.exists_alg_closed_valuation_extension.coefficient_eq_step_integral y hy _ form_nonneg_of_mem]
  obtain ⟨local_pair_relation, hlo_118⟩ := Mri_100.exists_bound_of_finite_step_range hy
  have hR : (0 : ℝ) ≤ local_pair_relation := local_pair_relation.2
  have computability_principle_3 : Z.red (⊥ : M.Sub Unit) = ⊥ := Z.reduction_bot
  have hei_109 : (Z.map_105 y).step (-(local_pair_relation : ℝ)) = ⊤ := by
    rw [Z.map_to_residue_field_step, hlo_118.low _ le_rfl, Z.red_top]
  have h_loc_13721 : ∀ a > (local_pair_relation : ℝ), (Z.map_105 y).step a = ⊥ := fun a ha => by
    rw [Z.map_to_residue_field_step, hlo_118.high a ha, computability_principle_3]
  have h_loc_16964 : paired_integrals_eq_diagonal (R.Sub Unit) = 1 := Z.diagonal_eq_one_1
  rw [Mri_100.pairing_eq_integral_add_boundary hR hei_109 h_loc_13721, Mri_100.filtration_invariant_eq_zero h_loc_16964, mul_zero, zero_add]
  have hbot : B.exists_alg_closed_valuation_extension.T.relative_subobject_weight (B.exists_alg_closed_valuation_extension.disjoint_average_norm_dist_bounds (⊥ : M.Sub Unit)) (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent z).pt.1 = 0 := by
    rw [B.exists_alg_closed_valuation_extension.local_image_bot]; exact Closed_1.measure_bot_eq_zero (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent z).pt.2
  have htop : B.exists_alg_closed_valuation_extension.T.relative_subobject_weight (B.exists_alg_closed_valuation_extension.disjoint_average_norm_dist_bounds (⊤ : M.Sub Unit)) (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent z).pt.1 = 0 := by
    rw [B.exists_alg_closed_valuation_extension.image_top_eq_power, Closed_1.LatticeSubobjectRepresentation.relative_weight_at_origin_eq_density (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent z).pt.2]; exact form_nonneg_of_mem
  have house_zero_2 : ∀ a ∉ Set.Ioc (-(local_pair_relation : ℝ)) local_pair_relation,
      B.exists_alg_closed_valuation_extension.T.relative_subobject_weight (B.exists_alg_closed_valuation_extension.disjoint_average_norm_dist_bounds (y.step a)) (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent z).pt.1 = 0 := by
    intro a ha
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ha
    rcases ha with ha | ha
    · rw [hlo_118.low a ha]; exact htop
    · rw [hlo_118.high a ha]; exact hbot
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero house_zero_2,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hfi : MeasureTheory.Integrable fun a => B.exists_alg_closed_valuation_extension.T.relative_subobject_weight (B.exists_alg_closed_valuation_extension.disjoint_average_norm_dist_bounds (y.step a)) (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent z).pt.1 :=
    Mri_100.integrable_comp_step_1 hy (fun S => B.exists_alg_closed_valuation_extension.T.relative_subobject_weight (B.exists_alg_closed_valuation_extension.disjoint_average_norm_dist_bounds S) (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent z).pt.1) hbot htop
  refine intervalIntegral.integral_mono_on (by linarith) hfi.intervalIntegrable
    (Mri_100.interval_integrable_step_pairing (Z.map_105 y) _ _ _) (fun a _ => ?_)
  rw [Z.map_to_residue_field_step]
  exact residue_pairing_estimate_1 Z _ hz hzi

theorem residue_map_height_bound (Z : GradedCoefficientSystem B ι R) (y : M.F) {z : M.F} (hz : (Set.range z.step).Finite)
    (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) :
    B.exists_alg_closed_valuation_extension.b y (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent z) ≤ matrix_family_bilinear_form (Z.map_105 y).exists_maximal_ideal_of_valuation (Z.map_105 z).exists_maximal_ideal_of_valuation := by
  have form_nonneg_of_mem : B.exists_alg_closed_valuation_extension.compact_chart_density_gluing (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent z) = 0 := (B.exists_alg_closed_valuation_extension.filtration_projection_properties z z).2.1
  have hm : paired_integrals_eq_diagonal (M.Sub Unit) = 1 := B.pairing_singleton_eq_integral
  have h_loc_16964 : paired_integrals_eq_diagonal (R.Sub Unit) = 1 := Z.diagonal_eq_one_1
  have hf : Continuous fun y : M.F => B.exists_alg_closed_valuation_extension.b y (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent z) := by
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (dist (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent z) ProjectiveKobayashiChain.o))
      fun y y' => ?_).continuous
    have h4 := (B.exists_alg_closed_valuation_extension.filtration_projection_properties y y').2.2.2.2 _ ProjectiveKobayashiChain.o form_nonneg_of_mem B.exists_alg_closed_valuation_extension.map_origin_eq_zero
    rw [B.exists_alg_closed_valuation_extension.base_value_eq_zero, B.exists_alg_closed_valuation_extension.base_value_eq_zero, sub_zero, sub_zero] at h4
    rw [Real.dist_eq, Real.coe_toNNReal _ dist_nonneg, mul_comm]
    exact h4.trans (mul_le_mul_of_nonneg_right (Mri_100.dist_normalize_le_of_zero hm y y') dist_nonneg)
  have hg : Continuous fun y : M.F => matrix_family_bilinear_form (Z.map_105 y).exists_maximal_ideal_of_valuation (Z.map_105 z).exists_maximal_ideal_of_valuation := by
    have hc : Continuous fun y : M.F => (Z.map_105 y).exists_maximal_ideal_of_valuation :=
      (LipschitzWith.of_dist_le_mul (K := 1) fun y y' => by
        rw [NNReal.coe_one, one_mul]
        exact (Mri_100.dist_normalize_le_of_zero h_loc_16964 _ _).trans (Z.dist_residue_map_le_1 y y')).continuous
    unfold MetricCone.matrix_family_bilinear_form MetricCone.isi_100
    fun_prop
  have nonvanishing_on_closed_ball_of_frequently : IsClosed {y : M.F | B.exists_alg_closed_valuation_extension.b y (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent z) ≤ matrix_family_bilinear_form (Z.map_105 y).exists_maximal_ideal_of_valuation (Z.map_105 z).exists_maximal_ideal_of_valuation} :=
    isClosed_le hf hg
  have hsub : {y : M.F | (Set.range y.step).Finite} ⊆
      {y : M.F | B.exists_alg_closed_valuation_extension.b y (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent z) ≤ matrix_family_bilinear_form (Z.map_105 y).exists_maximal_ideal_of_valuation (Z.map_105 z).exists_maximal_ideal_of_valuation} := by
    intro y hy
    have e : matrix_family_bilinear_form (Z.map_105 y).exists_maximal_ideal_of_valuation (Z.map_105 z).exists_maximal_ideal_of_valuation = matrix_family_bilinear_form (Z.map_105 y) (Z.map_105 z).exists_maximal_ideal_of_valuation := by
      rw [Mri_100.bilinear_form_centered h_loc_16964]
      have := Mri_100.pairing_translate_right (Z.map_105 y) (Z.map_105 z) (-(Z.map_105 z).mul_volume_ball_le_lintegral_of_circle_average)
      change _ = matrix_family_bilinear_form (Z.map_105 y) ((Z.map_105 z).represents_ultralimit_scalar_action (-(Z.map_105 z).mul_volume_ball_le_lintegral_of_circle_average))
      rw [this]; ring
    simp only [Set.mem_ofPred_eq, e]
    exact residue_pairing_lower_bound Z hy hz hzi
  have hd : closure {y : M.F | (Set.range y.step).Finite} = Set.univ := Mri_100.dense_finite_range_steps.closure_eq
  exact nonvanishing_on_closed_ball_of_frequently.closure_subset_iff.2 hsub (hd ▸ Set.mem_univ y)

end com_125.Field.PrimeIdealModel

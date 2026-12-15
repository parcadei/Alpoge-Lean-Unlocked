module

public import P.ExistsFiniteFiberOffExceptionalSet_M82523
import P.IntegrableStepSubIndicator_M81303

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
variable {K : Type} [Field K] [Infinite K] {Λ : ThresholdIndexedPath K} {M : Fin_101.{0} K}

private theorem tendsto_specialized_pairing (ξ η : TranscendentalParameter Λ M) :
    Tendsto (fun s => matrix_family_bilinear_form (ξ.exi_113 s) (η.exi_113 s)) cofinite (𝓝 (matrix_family_bilinear_form ξ η)) :=
  Mri_100.bilinear_form_tendsto (L' := M.Sub Unit) (l := cofinite) IterateGrowthBounds.ev IterateGrowthBounds.eval_aeval_eq IterateGrowthBounds.top_filtration_apply
    (fun x y => IterateGrowthBounds.tendsto_inf_1 x y) ξ η

namespace FixedPairDecomposition
variable (c c' : FixedPairDecomposition M) (f : ℕ)
theorem specialization_field_range (s : OnePoint K) : (c.backward_orbit_parameter Λ f).exi_113 s = c.exi_113 (field_range_le_of_ratios_generate (Λ.coordinate_derivative_of_simple_root f s)) := rfl
theorem orbit_parameter_distance : matrix_family_bilinear_form (c.backward_orbit_parameter Λ f) (c'.backward_orbit_parameter Λ f) = c.polynomial_measure_constant c' :=
  tendsto_nhds_unique (tendsto_specialized_pairing _ _)
    ((c.tendsto_bilinear_form_cofinite c').comp (Function.LeftInverse.injective (Λ.up_specialization f)).tendsto_cofinite)
theorem depth_weight_eq_scaled_quotient (s : OnePoint K) (z : M.F) :
    TranscendentalParameter.estimate_of_single_depth_weight s z (c.backward_orbit_parameter Λ f) = c.estimate_of_single_depth_weight (projective_point_matrix (Λ.coordinate_derivative_of_simple_root f s)) (Λ.Q f • z) / Λ.Q f := by
  have const : ∀ S, (SaturatedSiegelFamilyData.const S).backward_orbit_weight_1 Λ f s z = IterateGrowthBounds.estimate_of_single_depth_weight s z (IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ S) := fun S => by
    rw [← IterateGrowthBounds.single_depth_weight_gen s z f _ (SaturatedSiegelFamilyData.const_condition_and_bound S).1, PolynomialIntegrals_3.generator_eq_specialization_relation rfl]
  have top : IterateGrowthBounds.estimate_of_single_depth_weight s z (⊤ : IterateGrowthBounds Λ M) = z.mul_volume_ball_le_lintegral_of_circle_average := by rw [← IterateGrowthBounds.map_top_unit, IterateGrowthBounds.single_depth_eq_pairing, Mri_100.pairing_top_eq]
  have step : ∀ a, IterateGrowthBounds.estimate_of_single_depth_weight s z ((c.backward_orbit_parameter Λ f).step a) = (c.step a).backward_orbit_weight_1 Λ f s z := fun a =>
    IterateGrowthBounds.single_depth_weight_gen s z f _ (c.deg a)
  have int := PolynomialIntegrals_3.integrable_step_sub_indicator_2 c (·.backward_orbit_weight_1 Λ f s z) (by rw [const, IterateGrowthBounds.single_depth_eq_pairing, Mri_100.residual_bot, bilinear_form_zero_left])
  rw [const, IterateGrowthBounds.map_top_unit] at int
  rw [TranscendentalParameter.estimate_of_single_depth_weight, Mri_100.filtration_degree_eq_integral_2 (by simpa only [step] using int), FixedPairDecomposition.estimate_of_single_depth_weight, ← integral_div]
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
  have hQ : (Λ.Q f : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 (Λ.re_quadratic_form_pos f).ne'
  simp only [step, top, le_iff_lt_or_eq, show ¬ a = 0 from ha, or_false, Mri_100.residue_weight_eq_succ, sub_div, ite_div, zero_div,
    mul_div_cancel_left₀ _ hQ, SaturatedSiegelFamilyData.backward_orbit_weight_1]
theorem orbit_coefficient_bound_le_div : (c.backward_orbit_parameter Λ f).transcendental_parameter_condition ∧ (c.backward_orbit_parameter Λ f).coefficient_bound_of_algebraic_independence ≤ c.coefficient_bound_of_algebraic_independence / Λ.Q f := by
  have le : (c.backward_orbit_parameter Λ f).ideal_tuple_condition ≤ ENNReal.ofReal (c.coefficient_bound_of_algebraic_independence / Λ.Q f) := by
    rw [FixedPairDecomposition.coefficient_bound_of_algebraic_independence, ← integral_div, ofReal_integral_eq_lintegral_ofReal ((PolynomialIntegrals_3.integrable_step_coefficient c).div_const _)
      (.of_forall fun a => div_nonneg (c.step a).algebraic_independence_coefficient_bound_nonneg (Λ.Q f).coe_nonneg)]
    exact lintegral_mono fun a => IterateGrowthBounds.generator_bound_le_div f _ (c.deg a)
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top le,
    ENNReal.toReal_le_of_le_ofReal (div_nonneg c.algebraic_independence_coefficient_bound_nonneg (Λ.Q f).coe_nonneg) le⟩
end FixedPairDecomposition
namespace TranscendentalParameter
variable (ξ η : TranscendentalParameter Λ M) (s : OnePoint K) (z z' : M.F)
theorem exists_eventual_residue_bound {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ c c' : FixedPairDecomposition M, dist ξ (c.backward_orbit_parameter Λ f) ≤ ε ∧ dist η (c'.backward_orbit_parameter Λ f) ≤ ε := by
  obtain ⟨f, hf, ⟨c, hc⟩, c', hc'⟩ := ((eventually_ge_atTop f₀).and
    ((PolynomialIntegrals_3.eventually_exists_backward_orbit_approx ξ hε).and (PolynomialIntegrals_3.eventually_exists_backward_orbit_approx η hε))).exists
  exact ⟨f, hf, c, c', hc, hc'⟩
theorem exists_ratio_le_bound_add_epsilon (h : ξ.transcendental_parameter_condition) {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ c : FixedPairDecomposition M, dist ξ (c.backward_orbit_parameter Λ f) ≤ ε ∧ c.coefficient_bound_of_algebraic_independence / Λ.Q f ≤ ξ.coefficient_bound_of_algebraic_independence + ε :=
  ((eventually_ge_atTop f₀).and (PolynomialIntegrals_3.exists_ratio_le_parameter_add_epsilon h hε)).exists
theorem ideal_tuple_le_liminf (x : ℕ → TranscendentalParameter Λ M) (h : Tendsto x atTop (𝓝 ξ)) : ξ.ideal_tuple_condition ≤ liminf (fun n => (x n).ideal_tuple_condition) atTop :=
  le_of_forall_lt_imp_le_of_dense fun c hc => le_liminf_of_le (by isBoundedDefault)
    ((h.eventually (PolynomialIntegrals_3.lower_semicontinuous_ideal_condition ξ c hc)).mono fun _ => le_of_lt)
theorem period_action_permutation : (ξ.exi_113 s).exists_computable_theta_level = ξ.exists_computable_theta_level := Mri_100.filtration_map_level ..
theorem integrality_invariant_under_modification_1 : isi_100 (ξ.exi_113 s) = isi_100 ξ := (Mri_100.pairing_le_and_norm_eq _ _ _ ξ ξ).2
theorem polynomial_criterion_smul (a : ℝ≥0) : (a • ξ).exi_113 s = a • ξ.exi_113 s := Mri_100.filtration_map_smul_1 ..
theorem bilinear_form_le_specialization : matrix_family_bilinear_form ξ η ≤ matrix_family_bilinear_form (ξ.exi_113 s) (η.exi_113 s) := (Mri_100.pairing_le_and_norm_eq _ _ _ ξ η).1
theorem controlled_differential_dist_le : dist (ξ.exi_113 s) (η.exi_113 s) ≤ dist ξ η :=
  ((Mri_100.lipschitz_with_one_pullback (IterateGrowthBounds.ev s) (IterateGrowthBounds.eval_aeval_eq s) (IterateGrowthBounds.top_filtration_apply s)).dist_le_mul ξ η).trans_eq (by simp)
theorem tendsto_specialized_pairing : Tendsto (fun s => matrix_family_bilinear_form (ξ.exi_113 s) (η.exi_113 s)) cofinite (𝓝 (matrix_family_bilinear_form ξ η)) :=
  weighted_atlas_transform.tendsto_specialized_pairing ξ η
theorem fiber_add (h : matrix_family_bilinear_form (ξ.exi_113 s) (η.exi_113 s) ≤ matrix_family_bilinear_form ξ η) : exi_113 (ξ ⊞₂ η) s = ξ.exi_113 s ⊞₂ η.exi_113 s :=
  Mri_100.transfer_cone_add _ _ _ ξ η (h.antisymm (bilinear_form_le_specialization ξ η s))
theorem ext_of_fiber_eq (h : ∀ s, ξ.exi_113 s = η.exi_113 s) : ξ = η :=
  Mri_100.ext (funext fun a => IterateGrowthBounds.ext fun s => congrArg (·.step a) (h s))
theorem recover_lattice_coordinate : (algebraic_relation_of_cofinite_specializations Λ z).exi_113 s = z := rfl
theorem bilinear_form_eq_of_frame : matrix_family_bilinear_form (algebraic_relation_of_cofinite_specializations Λ z) (algebraic_relation_of_cofinite_specializations Λ z') = matrix_family_bilinear_form z z' := Mri_100.bilinear_form_transfer _ _ _ IterateGrowthBounds.specialization_inf z z'
theorem filtration_transform_smul (a : ℝ≥0) : algebraic_relation_of_cofinite_specializations Λ (a • z) = a • algebraic_relation_of_cofinite_specializations Λ z := Mri_100.filtration_map_smul_1 ..
theorem specialization_relation_vanishes : (algebraic_relation_of_cofinite_specializations Λ z).ideal_tuple_condition = 0 := (lintegral_congr fun a => IterateGrowthBounds.coefficient_bound_eq_zero (z.step a)).trans lintegral_zero
end TranscendentalParameter
end weighted_atlas_transform
end Ari_102

module
public import P.WeightedIncidenceOperator_M91876
public import P.ExistsFiniteFiberOffExceptionalSet_M96835
public import P.FieldRangeLeOfRatiosGenerate_M75980
public import P.ModelLevelIntegralConstTop_M92907
public import P.ProjectionColoringRemainder_M41580
public import P.PairingLeOfSmul_M86859
public import P.Place_M18843
public import P.Bounded_M58991
public import P.ExistsContinuousPolynomialDividedDiffe_M64608
public import P.IntegrableStepSubIndicator_M80717
public import P.DistNormalizeLeOfZero_M88122
public import P.NormKroneckerEqMul_M07387
public import P.IntegrableAndPairingEqIntegral_M76341
public import P.LogQuadraticBound_M64423

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped ENNReal NNReal
namespace com_125.Field
open Ari_102 MetricCone weighted_atlas_transform

namespace PrimeIdealModel
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PrimeIdealModel 𝔽 O M P 𝔓)

theorem integrable_model_level_step (c : FixedPairDecomposition M) (s : O) (E : ℝ) :
    MeasureTheory.Integrable fun a => B.model_level_integral (c.step a) s E := by
  have h := weighted_atlas_transform.PolynomialIntegrals.integrable_step_sub_indicator_2 c (fun 𝔟 => B.model_level_integral 𝔟 s E) (B.model_level_integral_const_bot s E)
    (B.model_level_integral_const_top s E)
  simpa using h

theorem fixed_pair_integral_difference (c : FixedPairDecomposition M) {s u : O} (finite_family_of_valuation_bound : s ≠ u) (hP : s - u ∈ 𝔓) {z : M.F} {R : ℕ}
    (hz : is_bounded_integral_filtration z R) :
    c.matrix_action_weight (toF (weighted_incidence_operator u)) z R - z.mul_volume_ball_le_lintegral_of_circle_average * (c.exi_113 (algebraMap O 𝔽 s, 1)).mul_volume_ball_le_lintegral_of_circle_average -
        ∫ a, B.model_level_integral (c.step a) s (2 * R) ≤
      B.exists_alg_closed_valuation_extension.b (c.exi_113 (algebraMap O 𝔽 s, 1)) (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent z) := by
  classical
  set p : 𝔽 × 𝔽 := (algebraMap O 𝔽 s, 1) with h_loc_5588
  have hp : p ≠ 0 := by simp [h_loc_5588, Prod.ext_iff]
  have h_loc_15586 : s - u ≠ 0 := sub_ne_zero.2 finite_family_of_valuation_bound
  have hw1 : 1 ≤ B.val (s - u) := (B.sub_residue_mem_next (s - u) h_loc_15586 1).1 (by simpa using hP)
  set padic_valuation_scale : ℝ≥0 := (B.val (s - u) : ℝ≥0) with module_condition_of_extension
  set w : ℝ := (B.val (s - u) : ℝ) with hw
  have h_loc_10126 : 0 < w := by rw [hw]; exact_mod_cast hw1
  have hqr : ((padic_valuation_scale : ℝ≥0) : ℝ) = w := by simp [module_condition_of_extension, hw]
  have hm : paired_integrals_eq_diagonal (M.Sub Unit) = 1 := B.pairing_singleton_eq_integral
  set y := c.exi_113 p with hy
  have exists_square_parameter_configuration : ∀ a, y.step a = (c.step a).exi_113 p := fun a => IsCompleteFiltration.step_eq_1 _ a
  have h_finite_16 : (Set.range y.step).Finite := by
    have hsub : Set.range y.step ⊆ (fun 𝔟 : SaturatedSiegelFamilyData M => 𝔟.exi_113 p) '' Set.range c.step := by
      rintro _ ⟨a, rfl⟩
      exact ⟨c.step a, ⟨a, rfl⟩, (exists_square_parameter_configuration a).symm⟩
    exact (c.fin.image _).subset hsub
  set n0 := B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent (padic_valuation_scale • z) with form_nonneg_of_mem
  have h_loc_24025 : B.exists_alg_closed_valuation_extension.compact_chart_density_gluing n0 = 0 := (B.exists_alg_closed_valuation_extension.filtration_projection_properties (padic_valuation_scale • z) 0).2.1
  have hg : (toF (weighted_incidence_operator u) : Matrix (Fin 2) (Fin 2) 𝔽).det ≠ 0 := by
    simp [weighted_incidence_operator, Matrix.det_fin_two]
  set f : SaturatedSiegelFamilyData M → ℝ := fun 𝔟 =>
    𝔟.matrix_action_weight (toF (weighted_incidence_operator u)) z R - z.mul_volume_ball_le_lintegral_of_circle_average * 𝔟.exi_111 - B.model_level_integral 𝔟 s (2 * R) with hf
  have hI1 : MeasureTheory.Integrable fun a =>
      (c.step a).matrix_action_weight (toF (weighted_incidence_operator u)) z R - if a < 0 then z.mul_volume_ball_le_lintegral_of_circle_average else 0 :=
    weighted_atlas_transform.PolynomialIntegrals.integrable_step_sub_indicator_2 c (fun 𝔟 => 𝔟.matrix_action_weight (toF (weighted_incidence_operator u)) z R)
      (by simp only [weighted_atlas_transform.PolynomialIntegrals.const_model_transform_eq hg hz, Mri_100.residual_bot, bilinear_form_zero_left])
      (by simp only [weighted_atlas_transform.PolynomialIntegrals.const_model_transform_eq hg hz, Mri_100.pairing_top_eq])
  have hI2 := Mri_100.integrable_step_sub_indicator y
  have imaginary_unit_cube := B.integrable_model_level_step c s (2 * R)
  have hfeq : (fun a => f (c.step a)) = fun a =>
      ((c.step a).matrix_action_weight (toF (weighted_incidence_operator u)) z R - if a < 0 then z.mul_volume_ball_le_lintegral_of_circle_average else 0) -
        z.mul_volume_ball_le_lintegral_of_circle_average * (Con_101.val (y.step a) - if a < 0 then paired_integrals_eq_diagonal (M.Sub Unit) else 0) -
          B.model_level_integral (c.step a) s (2 * R) := by
    funext a
    rw [exists_square_parameter_configuration a, Fin_101.val_eq_ratio_multiplier, SaturatedSiegelFamilyData.fiber_rank_eq _ hp, hm]
    simp only [hf]
    split_ifs <;> ring
  have blo_104 : MeasureTheory.Integrable fun a =>
      ((c.step a).matrix_action_weight (toF (weighted_incidence_operator u)) z R - if a < 0 then z.mul_volume_ball_le_lintegral_of_circle_average else 0) -
        z.mul_volume_ball_le_lintegral_of_circle_average * (Con_101.val (y.step a) - if a < 0 then paired_integrals_eq_diagonal (M.Sub Unit) else 0) :=
    hI1.sub (hI2.const_mul _)
  have h_loc_9812 : ∫ a, f (c.step a) =
      c.matrix_action_weight (toF (weighted_incidence_operator u)) z R - z.mul_volume_ball_le_lintegral_of_circle_average * y.mul_volume_ball_le_lintegral_of_circle_average - ∫ a, B.model_level_integral (c.step a) s (2 * R) := by
    rw [hfeq, MeasureTheory.integral_sub blo_104 imaginary_unit_cube,
      MeasureTheory.integral_sub hI1 (hI2.const_mul _), MeasureTheory.integral_const_mul,
      ← Mri_100.filtration_invariant_eq_integral]
    rfl
  have hfint : MeasureTheory.Integrable fun a => f (c.step a) := by
    rw [hfeq]
    exact blo_104.sub imaginary_unit_cube
  have hgint : MeasureTheory.Integrable fun a => B.exists_alg_closed_valuation_extension.T.relative_subobject_weight (B.exists_alg_closed_valuation_extension.disjoint_average_norm_dist_bounds ((c.step a).exi_113 p)) n0.pt.1 := by
    have h' := weighted_atlas_transform.PolynomialIntegrals.integrable_step_sub_indicator_2 (r := 0) c (fun 𝔟 => B.exists_alg_closed_valuation_extension.T.relative_subobject_weight (B.exists_alg_closed_valuation_extension.disjoint_average_norm_dist_bounds (𝔟.exi_113 p)) n0.pt.1)
      (by
        simp only [SaturatedSiegelFamilyData.const_fiber]
        rw [B.exists_alg_closed_valuation_extension.local_image_bot]
        exact Closed_1.measure_bot_eq_zero n0.pt.2)
      (by
        simp only [SaturatedSiegelFamilyData.const_fiber]
        rw [B.exists_alg_closed_valuation_extension.image_top_eq_power, Closed_1.LatticeSubobjectRepresentation.relative_weight_at_origin_eq_density n0.pt.2]
        exact h_loc_24025)
    simp only [ite_self, sub_zero] at h'
    exact h'
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ a, w * f (c.step a) ≤ B.exists_alg_closed_valuation_extension.T.relative_subobject_weight (B.exists_alg_closed_valuation_extension.disjoint_average_norm_dist_bounds ((c.step a).exi_113 p)) n0.pt.1 :=
    fun a => B.projection_coloring_remainder (c.deg a) finite_family_of_valuation_bound hP hz
  have hmono : ∫ a, w * f (c.step a) ≤ ∫ a, B.exists_alg_closed_valuation_extension.T.relative_subobject_weight (B.exists_alg_closed_valuation_extension.disjoint_average_norm_dist_bounds ((c.step a).exi_113 p)) n0.pt.1 :=
    MeasureTheory.integral_mono (hfint.const_mul w) hgint exists_ad_nilpotent_eigenvector_of_row_pairings
  rw [MeasureTheory.integral_const_mul, h_loc_9812] at hmono
  have hby : B.exists_alg_closed_valuation_extension.b y n0 = ∫ a, B.exists_alg_closed_valuation_extension.T.relative_subobject_weight (B.exists_alg_closed_valuation_extension.disjoint_average_norm_dist_bounds ((c.step a).exi_113 p)) n0.pt.1 := by
    rw [B.exists_alg_closed_valuation_extension.coefficient_eq_step_integral y h_finite_16 n0 h_loc_24025]
    simp_rw [exists_square_parameter_configuration]
  rw [← hby] at hmono
  have h_loc_11336 : ∀ n, B.exists_alg_closed_valuation_extension.b y n = B.exists_alg_closed_valuation_extension.b y.exists_maximal_ideal_of_valuation n := fun n => by
    have h' := B.exists_alg_closed_valuation_extension.bound_smul 1 (-y.mul_volume_ball_le_lintegral_of_circle_average) y n
    rw [one_smul, NNReal.coe_one, one_mul] at h'
    exact h'.symm
  have h_loc_6260 : ∀ (x : M.F) (t : ℝ≥0), B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent (t • x) = B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent (t • x.exists_maximal_ideal_of_valuation) := by
    intro x t
    show B.exists_alg_closed_valuation_extension.filtration_point (t • x).exists_maximal_ideal_of_valuation = B.exists_alg_closed_valuation_extension.filtration_point (t • x.exists_maximal_ideal_of_valuation).exists_maximal_ideal_of_valuation
    rw [Mri_100.filtration_value_smul, Mri_100.filtration_value_smul, Mri_100.valuation_projection_idem hm]
  have hy0 : y.exists_maximal_ideal_of_valuation.mul_volume_ball_le_lintegral_of_circle_average = 0 := Mri_100.filtration_invariant_eq_zero hm y
  have hx0 : (padic_valuation_scale • z.exists_maximal_ideal_of_valuation).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.residue_weight_eq_succ, Mri_100.filtration_invariant_eq_zero hm, mul_zero]
  have tangent_size_one_of_height_axioms : (1 : ℝ≥0) ≤ padic_valuation_scale := by rw [module_condition_of_extension]; exact_mod_cast hw1
  have h_loc_19775 : padic_valuation_scale⁻¹ ≤ 1 := inv_le_one_of_one_le₀ tangent_size_one_of_height_axioms
  have aev_102 := pairing_le_of_smul B.exists_alg_closed_valuation_extension hy0 hx0 h_loc_19775
  have tan_101 : padic_valuation_scale ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos tangent_size_one_of_height_axioms)
  have hlo_172 : padic_valuation_scale⁻¹ • padic_valuation_scale • z.exists_maximal_ideal_of_valuation = z.exists_maximal_ideal_of_valuation := by rw [smul_smul, inv_mul_cancel₀ tan_101, one_smul]
  rw [hlo_172] at aev_102
  have e1 : B.exists_alg_closed_valuation_extension.b y n0 = B.exists_alg_closed_valuation_extension.b y.exists_maximal_ideal_of_valuation (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent (padic_valuation_scale • z.exists_maximal_ideal_of_valuation)) := by
    rw [h_loc_11336, form_nonneg_of_mem, h_loc_6260]
  have e2 : B.exists_alg_closed_valuation_extension.b y (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent z) = B.exists_alg_closed_valuation_extension.b y.exists_maximal_ideal_of_valuation (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent z.exists_maximal_ideal_of_valuation) := by
    rw [h_loc_11336]
    have h' := h_loc_6260 z 1
    rw [one_smul, one_smul] at h'
    rw [h']
  rw [e2]
  have h_loc_6102 : ((padic_valuation_scale⁻¹ : ℝ≥0) : ℝ) = 1 / w := by rw [NNReal.coe_inv, hqr, one_div]
  rw [h_loc_6102, ← e1] at aev_102
  calc _ = 1 / w * (w * (c.matrix_action_weight (toF (weighted_incidence_operator u)) z R - z.mul_volume_ball_le_lintegral_of_circle_average * y.mul_volume_ball_le_lintegral_of_circle_average -
          ∫ a, B.model_level_integral (c.step a) s (2 * R))) := by field_simp
    _ ≤ 1 / w * B.exists_alg_closed_valuation_extension.b y n0 := by gcongr
    _ ≤ _ := aev_102

end PrimeIdealModel
end com_125.Field

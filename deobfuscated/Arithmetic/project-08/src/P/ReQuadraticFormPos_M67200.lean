module

public import P.IntegralityInvariantUnderModification_M41177
public import P.FiltrationDegreeEqIntegral_M03533

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100 Con_101
namespace weighted_atlas_transform
variable {K : Type} [Field K] [Infinite K] {Λ : ThresholdIndexedPath K} {M : Fin_101.{0} K}

namespace PolynomialMeasures

theorem single_depth_weight_bot (s : OnePoint K) (z : M.F) : IterateGrowthBounds.estimate_of_single_depth_weight s z (⊥ : IterateGrowthBounds Λ M) = 0 := by
  rw [← IterateGrowthBounds.relation_bot_eq_bot, IterateGrowthBounds.single_depth_eq_pairing, Mri_100.residual_bot, bilinear_form_zero_left]
theorem estimate_top_eq_projection (s : OnePoint K) (z : M.F) : IterateGrowthBounds.estimate_of_single_depth_weight s z (⊤ : IterateGrowthBounds Λ M) = z.mul_volume_ball_le_lintegral_of_circle_average := by
  rw [← IterateGrowthBounds.map_top_unit, IterateGrowthBounds.single_depth_eq_pairing, Mri_100.pairing_top_eq]
theorem residual_value_eq_inf (s : OnePoint K) (z : M.F) (x : IterateGrowthBounds Λ M) : TranscendentalParameter.estimate_of_single_depth_weight s z (Mri_100.algebraic_independent_of_adjoin_eq_top x) = IterateGrowthBounds.estimate_of_single_depth_weight s z x :=
  Mri_100.filtration_degree_residual (single_depth_weight_bot s z) x
theorem single_depth_weight_smul (s : OnePoint K) (z : M.F) (a : ℝ≥0) (ξ : TranscendentalParameter Λ M) : TranscendentalParameter.estimate_of_single_depth_weight s z (a • ξ) = a * TranscendentalParameter.estimate_of_single_depth_weight s z ξ :=
  Mri_100.filtration_degree_smul (single_depth_weight_bot s z) a ξ

omit [Infinite K] in
def rescale_fixed_pair (c : FixedPairDecomposition M) (a : ℝ) (ha : 0 < a) : FixedPairDecomposition M where
  step b := c.step (b / a)
  fin := c.fin.subset (range_subset_iff.2 fun _ => mem_range_self _)
  deg _ := c.deg _
  anti _ _ h := c.anti (div_le_div_of_nonneg_right h ha.le)
  left b := by
    obtain ⟨ε, hε, h⟩ := c.left (b / a)
    refine ⟨ε * a, mul_pos hε ha, fun t ht => h _ ⟨?_, div_le_div_of_nonneg_right ht.2 ha.le⟩⟩
    rw [lt_div_iff₀ ha, sub_mul, div_mul_cancel₀ _ ha.ne']
    exact ht.1
  low := c.low.elim fun b h => ⟨b * a, by rw [mul_div_cancel_right₀ _ ha.ne', h]⟩
  high := c.high.elim fun b h => ⟨b * a, by rw [mul_div_cancel_right₀ _ ha.ne', h]⟩

theorem backward_orbit_smul (c : FixedPairDecomposition M) {a : ℝ≥0} (ha : 0 < a) (f : ℕ) :
    (rescale_fixed_pair c a ha).backward_orbit_parameter Λ f = a • c.backward_orbit_parameter Λ f :=
  Mri_100.ext (funext fun b => (Mri_100.smul_step_bounds ha.ne' (c.backward_orbit_parameter Λ f) b).symm)

omit [Infinite K] in
def pair_decomposition_of_measure (𝔟 : SaturatedSiegelFamilyData M) (h : 𝔟.polynomial_measure_principle) : FixedPairDecomposition M where
  step a := if a ≤ 0 then SaturatedSiegelFamilyData.const ⊤ else if a ≤ 1 then 𝔟 else SaturatedSiegelFamilyData.const ⊥
  fin := (toFinite {SaturatedSiegelFamilyData.const ⊤, 𝔟, SaturatedSiegelFamilyData.const ⊥}).subset (range_subset_iff.2 fun a => by split_ifs <;> simp)
  deg a := by split_ifs; exacts [(SaturatedSiegelFamilyData.const_condition_and_bound _).1, h, (SaturatedSiegelFamilyData.const_condition_and_bound _).1]
  anti a b hab := by
    have top : ∀ 𝔠 : SaturatedSiegelFamilyData M, 𝔠 ≤ SaturatedSiegelFamilyData.const ⊤ := fun 𝔠 e => le_top.trans (SaturatedSiegelFamilyData.const_top_apply e).ge
    have bot : ∀ 𝔠 : SaturatedSiegelFamilyData M, SaturatedSiegelFamilyData.const ⊥ ≤ 𝔠 := fun 𝔠 e => (SaturatedSiegelFamilyData.const_bot_apply e).le.trans bot_le
    dsimp only
    split_ifs <;> first | exact top _ | exact bot _ | exact le_rfl | linarith
  left a := by
    rcases le_or_gt a 0 with h₀ | h₀
    · exact ⟨1, one_pos, fun t ht => by rw [ite_eq_left h₀, ite_eq_left (ht.2.trans h₀)]⟩
    rcases le_or_gt a 1 with h₁ | h₁
    · refine ⟨a, h₀, fun t ht => ?_⟩
      rw [ite_eq_right h₀.not_ge, ite_eq_left h₁, ite_eq_right (by linarith [ht.1]), ite_eq_left (ht.2.trans h₁)]
    · refine ⟨a - 1, sub_pos.2 h₁, fun t ht => ?_⟩
      rw [ite_eq_right h₀.not_ge, ite_eq_right h₁.not_ge, ite_eq_right (by linarith [ht.1]),
        ite_eq_right (by linarith [ht.1])]
  low := ⟨0, ite_eq_left le_rfl⟩
  high := ⟨2, by rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]⟩

theorem parameter_eq_generator_image (𝔟 : SaturatedSiegelFamilyData M) (h : 𝔟.polynomial_measure_principle) (f : ℕ) :
    (pair_decomposition_of_measure 𝔟 h).backward_orbit_parameter Λ f = Mri_100.algebraic_independent_of_adjoin_eq_top (IterateGrowthBounds.gen Λ f 𝔟 h) := by
  refine TranscendentalParameter.ext_of_fiber_eq _ _ fun s => Mri_100.ext (funext fun a => ?_)
  change SaturatedSiegelFamilyData.exi_113 (if a ≤ 0 then SaturatedSiegelFamilyData.const ⊤ else if a ≤ 1 then 𝔟 else SaturatedSiegelFamilyData.const ⊥) _ =
    ((Mri_100.algebraic_independent_of_adjoin_eq_top (IterateGrowthBounds.gen Λ f 𝔟 h)).step a).1 s
  rw [Mri_100.single_step_apply]
  split_ifs
  exacts [(SaturatedSiegelFamilyData.const_fiber ..).trans (IterateGrowthBounds.top_filtration_apply s).symm, rfl, (SaturatedSiegelFamilyData.const_fiber ..).trans (IterateGrowthBounds.bot_apply_1 s).symm]

variable (c c' : FixedPairDecomposition M) (f : ℕ) (s : OnePoint K) (z z' : M.F)

omit [Infinite K] in
private theorem interpolation_bound_of_height : (projective_point_matrix s).det ≠ 0 := by rw [det_projective_point_matrix]; exact one_ne_zero
omit [Infinite K] in
private theorem re_quadratic_form_pos : (0 : ℝ) < Λ.Q f := NNReal.coe_pos.2 (Λ.re_quadratic_form_pos f)

private theorem local_weight_eq_mul_of_rank_eq : c.estimate_of_single_depth_weight (projective_point_matrix (Λ.coordinate_derivative_of_simple_root f s)) (Λ.Q f • z) = Λ.Q f * TranscendentalParameter.estimate_of_single_depth_weight s z (c.backward_orbit_parameter Λ f) := by
  rw [FixedPairDecomposition.depth_weight_eq_scaled_quotient, mul_div_cancel₀ _ (re_quadratic_form_pos f).ne']

private theorem backward_orbit_measure_identity : √(c.polynomial_measure_constant c) = isi_100 (c.backward_orbit_parameter Λ f) := by
  rw [← FixedPairDecomposition.orbit_parameter_distance (Λ := Λ) c c f, pairing_self_eq_norm_sq, Real.sqrt_sq (matrix_norm_nonneg _)]

private theorem decomposition_dist_eq_orbit_dist : c.polynomial_measure_constant_1 c' = dist (c.backward_orbit_parameter Λ f) (c'.backward_orbit_parameter Λ f) := by
  rw [FixedPairDecomposition.polynomial_measure_constant_1, ← FixedPairDecomposition.orbit_parameter_distance (Λ := Λ) c c f, ← FixedPairDecomposition.orbit_parameter_distance (Λ := Λ) c' c' f,
    ← FixedPairDecomposition.orbit_parameter_distance (Λ := Λ) c c' f, pairing_self_eq_norm_sq, pairing_self_eq_norm_sq, ← dist_sq_eq_symm_integral, Real.sqrt_sq dist_nonneg]

private theorem finite_projective_fiber : c.exi_113 (matrix_coordinate_pair (projective_point_matrix (Λ.coordinate_derivative_of_simple_root f s))) = (c.backward_orbit_parameter Λ f).exi_113 s := by
  rw [FixedPairDecomposition.specialization_field_range]
  rcases projective_matrix_coordinates (Λ.coordinate_derivative_of_simple_root f s) with e | e
  · rw [e]
  · refine Mri_100.ext (funext fun a => ?_)
    rw [e, ← neg_one_smul K]
    exact (c.step a).polynomial_criterion_smul _ (neg_ne_zero.2 one_ne_zero)

private theorem tendsto_cofinite_pairing :
    Tendsto (fun v : OnePoint K => matrix_family_bilinear_form z (c.exi_113 (field_range_le_of_ratios_generate v))) cofinite (𝓝 (matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations Λ z) (c.backward_orbit_parameter Λ f))) := by
  have := (TranscendentalParameter.tendsto_specialized_pairing (TranscendentalParameter.algebraic_relation_of_cofinite_specializations Λ z) (c.backward_orbit_parameter Λ f)).comp
    (Function.LeftInverse.injective (Λ.specialization_up f)).tendsto_cofinite
  simpa only [Function.comp_def, TranscendentalParameter.recover_lattice_coordinate, FixedPairDecomposition.specialization_field_range, Λ.specialization_up] using this

theorem estimate_add_pairing_le : TranscendentalParameter.estimate_of_single_depth_weight s z (c.backward_orbit_parameter Λ f) + matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations Λ z') (c.backward_orbit_parameter Λ f) ≤ TranscendentalParameter.estimate_of_single_depth_weight s (z ⊞₂ z') (c.backward_orbit_parameter Λ f) := by
  have := c.estimate_add_limit_le_translate (interpolation_bound_of_height (Λ.coordinate_derivative_of_simple_root f s)) (Λ.Q f • z) (Λ.Q f • z') (tendsto_cofinite_pairing (Λ := Λ) c f _)
  rw [← smul_metric_cone_box, local_weight_eq_mul_of_rank_eq, local_weight_eq_mul_of_rank_eq, TranscendentalParameter.filtration_transform_smul, bilinear_form_smul_left, ← mul_add] at this
  exact le_of_mul_le_mul_left this (re_quadratic_form_pos f)

theorem backward_orbit_pairing_bound : TranscendentalParameter.estimate_of_single_depth_weight s z (c.backward_orbit_parameter Λ f) ≤ matrix_family_bilinear_form z ((c.backward_orbit_parameter Λ f).exi_113 s) := by
  have := c.depth_weight_le_pairing (interpolation_bound_of_height (Λ.coordinate_derivative_of_simple_root f s)) (Λ.Q f • z)
  rw [local_weight_eq_mul_of_rank_eq, finite_projective_fiber, bilinear_form_smul_left] at this
  exact le_of_mul_le_mul_left this (re_quadratic_form_pos f)

theorem estimate_difference_le_dist_mul_dist : (TranscendentalParameter.estimate_of_single_depth_weight s z (c.backward_orbit_parameter Λ f) - TranscendentalParameter.estimate_of_single_depth_weight s z' (c.backward_orbit_parameter Λ f)) -
    (TranscendentalParameter.estimate_of_single_depth_weight s z (c'.backward_orbit_parameter Λ f) - TranscendentalParameter.estimate_of_single_depth_weight s z' (c'.backward_orbit_parameter Λ f)) ≤ dist z z' * dist (c.backward_orbit_parameter Λ f) (c'.backward_orbit_parameter Λ f) := by
  have := c.single_depth_weight_lipschitz (interpolation_bound_of_height (Λ.coordinate_derivative_of_simple_root f s)) c' (Λ.Q f • z) (Λ.Q f • z')
  rw [local_weight_eq_mul_of_rank_eq, local_weight_eq_mul_of_rank_eq, local_weight_eq_mul_of_rank_eq, local_weight_eq_mul_of_rank_eq, MetricCone.dist_smul_smul, decomposition_dist_eq_orbit_dist (Λ := Λ) c c' f, ← mul_sub, ← mul_sub, ← mul_sub,
    mul_assoc] at this
  exact le_of_mul_le_mul_left this (re_quadratic_form_pos f)

theorem orbit_parameter_lipschitz : TranscendentalParameter.estimate_of_single_depth_weight s z (c.backward_orbit_parameter Λ f) - TranscendentalParameter.estimate_of_single_depth_weight s z' (c.backward_orbit_parameter Λ f) ≤ dist z z' * isi_100 (c.backward_orbit_parameter Λ f) := by
  have := c.weight_sub_le_dist_mul_sqrt (interpolation_bound_of_height (Λ.coordinate_derivative_of_simple_root f s)) (Λ.Q f • z) (Λ.Q f • z')
  rw [local_weight_eq_mul_of_rank_eq, local_weight_eq_mul_of_rank_eq, MetricCone.dist_smul_smul, backward_orbit_measure_identity (Λ := Λ) c f, ← mul_sub, mul_assoc] at this
  exact le_of_mul_le_mul_left this (re_quadratic_form_pos f)

theorem orbit_measure_condition : real_function_measure_condition fun z => TranscendentalParameter.estimate_of_single_depth_weight s z (c.backward_orbit_parameter Λ f) := fun z z' t ht => by
  have := c.depth_weight_measure_condition (interpolation_bound_of_height (Λ.coordinate_derivative_of_simple_root f s)) (Λ.Q f • z) (Λ.Q f • z') t ht
  rw [← MetricCone.stable_subset_smul _ _ _ ht, local_weight_eq_mul_of_rank_eq, local_weight_eq_mul_of_rank_eq, local_weight_eq_mul_of_rank_eq, mul_left_comm, mul_left_comm t, ← mul_add] at this
  exact le_of_mul_le_mul_left this (re_quadratic_form_pos f)

theorem orbit_pairing_lower_bound : matrix_family_bilinear_form (c.backward_orbit_parameter Λ f) (c'.backward_orbit_parameter Λ f) - √(dist z z' ^ 2 + isi_100 (c.backward_orbit_parameter Λ f) ^ 2 -
    2 * (TranscendentalParameter.estimate_of_single_depth_weight s z' (c.backward_orbit_parameter Λ f) - TranscendentalParameter.estimate_of_single_depth_weight s z (c.backward_orbit_parameter Λ f))) * isi_100 (c'.backward_orbit_parameter Λ f) ≤
      TranscendentalParameter.estimate_of_single_depth_weight s z' (c'.backward_orbit_parameter Λ f) - TranscendentalParameter.estimate_of_single_depth_weight s z (c'.backward_orbit_parameter Λ f) := by
  have := (rescale_fixed_pair c (Λ.Q f) (Λ.re_quadratic_form_pos f)).recursive_weight_estimate (interpolation_bound_of_height (Λ.coordinate_derivative_of_simple_root f s)) c' (Λ.Q f • z) (Λ.Q f • z')
  rw [local_weight_eq_mul_of_rank_eq, local_weight_eq_mul_of_rank_eq, local_weight_eq_mul_of_rank_eq, local_weight_eq_mul_of_rank_eq, backward_orbit_measure_identity (Λ := Λ) c' f, ← FixedPairDecomposition.orbit_parameter_distance (Λ := Λ) _ _ f,
    ← FixedPairDecomposition.orbit_parameter_distance (Λ := Λ) _ _ f, backward_orbit_smul c (Λ.re_quadratic_form_pos f), single_depth_weight_smul, single_depth_weight_smul, pairing_self_eq_norm_sq, gauss_valuation_smul,
    bilinear_form_smul_left, MetricCone.dist_smul_smul] at this
  have root : ∀ d n u v : ℝ, √((Λ.Q f * d) ^ 2 + (Λ.Q f * n) ^ 2 - 2 * (Λ.Q f * (Λ.Q f * u) - Λ.Q f * (Λ.Q f * v))) =
      Λ.Q f * √(d ^ 2 + n ^ 2 - 2 * (u - v)) := fun d n u v => by
    rw [← Real.sqrt_sq (re_quadratic_form_pos (Λ := Λ) f).le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (re_quadratic_form_pos f).le]
    congr 1
    ring
  rw [root, mul_assoc, ← mul_sub, ← mul_sub] at this
  exact le_of_mul_le_mul_left this (re_quadratic_form_pos f)

end PolynomialMeasures
end weighted_atlas_transform
end Ari_102

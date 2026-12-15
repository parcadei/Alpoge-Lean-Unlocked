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
  rw [← IterateGrowthBounds.map_top_unit, IterateGrowthBounds.single_depth_eq_pairing, Mri_100.residual_top, Mri_100.bilinear_form_const_left, one_mul]
theorem residual_value_eq_inf (s : OnePoint K) (z : M.F) (x : IterateGrowthBounds Λ M) : TranscendentalParameter.estimate_of_single_depth_weight s z (Mri_100.algebraic_independent_of_adjoin_eq_top x) = IterateGrowthBounds.estimate_of_single_depth_weight s z x :=
  Mri_100.filtration_degree_residual (single_depth_weight_bot s z) x
theorem single_depth_weight_smul (s : OnePoint K) (z : M.F) (a : ℝ≥0) (ξ : TranscendentalParameter Λ M) :
    TranscendentalParameter.estimate_of_single_depth_weight s z (a • ξ) = a * TranscendentalParameter.estimate_of_single_depth_weight s z ξ :=
  Mri_100.filtration_degree_smul (single_depth_weight_bot s z) a ξ

omit [Infinite K] in
def rescale_fixed_pair (c : FixedPairDecomposition M) (a : ℝ) (ha : 0 < a) : FixedPairDecomposition M where
  step b := c.step (b / a)
  fin := c.fin.subset (range_subset_iff.2 fun b => ⟨b / a, rfl⟩)
  deg _ := c.deg _
  anti _ _ h := c.anti ((div_le_div_iff_of_pos_right ha).2 h)
  left b := by
    obtain ⟨ε, hε, h⟩ := c.left (b / a)
    refine ⟨ε * a, mul_pos hε ha, fun t ht => h _ ⟨?_, (div_le_div_iff_of_pos_right ha).2 ht.2⟩⟩
    rw [show b / a - ε = (b - ε * a) / a by field_simp]
    exact (div_lt_div_iff_of_pos_right ha).2 ht.1
  low := by
    obtain ⟨b, hb⟩ := c.low
    exact ⟨b * a, by rw [mul_div_cancel_right₀ _ ha.ne', hb]⟩
  high := by
    obtain ⟨b, hb⟩ := c.high
    exact ⟨b * a, by rw [mul_div_cancel_right₀ _ ha.ne', hb]⟩

theorem backward_orbit_smul (c : FixedPairDecomposition M) {a : ℝ≥0} (ha : 0 < a) (f : ℕ) :
    (rescale_fixed_pair c a ha).backward_orbit_parameter Λ f = a • c.backward_orbit_parameter Λ f :=
  Mri_100.ext (funext fun b => by
    simp only [FixedPairDecomposition.backward_orbit_parameter, IsCompleteFiltration.step_eq_1, Mri_100.smul_step_bounds ha.ne']
    rfl)

omit [Infinite K] in
def pair_decomposition_of_measure (𝔟 : SaturatedSiegelFamilyData M) (h : 𝔟.polynomial_measure_principle) : FixedPairDecomposition M where
  step a := if a ≤ 0 then SaturatedSiegelFamilyData.const ⊤ else if a ≤ 1 then 𝔟 else SaturatedSiegelFamilyData.const ⊥
  fin := (toFinite ({SaturatedSiegelFamilyData.const (⊤ : M.Sub Unit), 𝔟, SaturatedSiegelFamilyData.const ⊥} : Set (SaturatedSiegelFamilyData M))).subset
    (range_subset_iff.2 fun a => by split_ifs <;> simp)
  deg a := by
    split_ifs
    exacts [(SaturatedSiegelFamilyData.const_condition_and_bound _).1, h, (SaturatedSiegelFamilyData.const_condition_and_bound _).1]
  anti a b hab := by
    have top : ∀ 𝔠 : SaturatedSiegelFamilyData M, 𝔠 ≤ SaturatedSiegelFamilyData.const (⊤ : M.Sub Unit) := fun 𝔠 => SaturatedSiegelFamilyData.le_iff_pointwise.2 fun e => by
      rw [SaturatedSiegelFamilyData.const_top_apply]
      exact le_top
    have bot : ∀ 𝔠 : SaturatedSiegelFamilyData M, SaturatedSiegelFamilyData.const (⊥ : M.Sub Unit) ≤ 𝔠 := fun 𝔠 => SaturatedSiegelFamilyData.le_iff_pointwise.2 fun e => by
      rw [SaturatedSiegelFamilyData.const_bot_apply]
      exact bot_le
    beta_reduce
    split_ifs <;> first | exact le_rfl | exact top _ | exact bot _ | (exfalso; linarith)
  left a := by
    refine ⟨if a ≤ 0 then 1 else if a ≤ 1 then a else a - 1, by split_ifs <;> linarith,
      fun t ht => ?_⟩
    obtain ⟨h₁, h₂⟩ := ht
    split_ifs at h₁ ⊢ <;> first | rfl | (exfalso; linarith)
  low := ⟨0, ite_eq_left le_rfl⟩
  high := ⟨2, by rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]⟩

omit [Infinite K] in
private theorem gen_eq_adjoin_of_range_eq {f : ℕ} {𝔟 h_loc_9128 : SaturatedSiegelFamilyData M} (e : 𝔟 = h_loc_9128) (h : 𝔟.polynomial_measure_principle) (h' : h_loc_9128.polynomial_measure_principle) :
    IterateGrowthBounds.gen Λ f 𝔟 h = IterateGrowthBounds.gen Λ f h_loc_9128 h' := by subst e; rfl

theorem parameter_eq_generator_image (𝔟 : SaturatedSiegelFamilyData M) (h : 𝔟.polynomial_measure_principle) (f : ℕ) :
    (pair_decomposition_of_measure 𝔟 h).backward_orbit_parameter Λ f = Mri_100.algebraic_independent_of_adjoin_eq_top (IterateGrowthBounds.gen Λ f 𝔟 h) := by
  have algebraic_relation_of_cofinite_specializations : ∀ (S : M.Sub Unit) (hS : (SaturatedSiegelFamilyData.const S).polynomial_measure_principle),
      IterateGrowthBounds.gen Λ f (SaturatedSiegelFamilyData.const S) hS = IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ S :=
    fun S _ => IterateGrowthBounds.ext fun _ => SaturatedSiegelFamilyData.const_fiber S _
  refine Mri_100.ext (funext fun a => ?_)
  simp only [FixedPairDecomposition.backward_orbit_parameter, IsCompleteFiltration.step_eq_1, Mri_100.single_step_apply]
  split_ifs with h₀ h₁
  · rw [← IterateGrowthBounds.map_top_unit, ← algebraic_relation_of_cofinite_specializations _ (SaturatedSiegelFamilyData.const_condition_and_bound _).1]
    exact gen_eq_adjoin_of_range_eq (ite_eq_left h₀) _ _
  · exact gen_eq_adjoin_of_range_eq ((ite_eq_right h₀).trans (ite_eq_left h₁)) _ _
  · rw [← IterateGrowthBounds.relation_bot_eq_bot, ← algebraic_relation_of_cofinite_specializations _ (SaturatedSiegelFamilyData.const_condition_and_bound _).1]
    exact gen_eq_adjoin_of_range_eq ((ite_eq_right h₀).trans (ite_eq_right h₁)) _ _

variable (c c' : FixedPairDecomposition M) (f : ℕ) (s : OnePoint K) (z z' : M.F)

omit [Infinite K] in
private theorem interpolation_bound_of_height (t : OnePoint K) : (projective_point_matrix t).det ≠ 0 := by
  rw [det_projective_point_matrix]
  exact one_ne_zero

omit [Infinite K] in
private theorem quadratic_form_pos_3 : (0 : ℝ) < Λ.Q f := NNReal.coe_pos.2 (Λ.re_quadratic_form_pos f)

private theorem local_weight_eq_mul_of_rank_eq (c : FixedPairDecomposition M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    c.estimate_of_single_depth_weight (projective_point_matrix (Λ.coordinate_derivative_of_simple_root f s)) (Λ.Q f • z) = Λ.Q f * TranscendentalParameter.estimate_of_single_depth_weight s z (c.backward_orbit_parameter Λ f) := by
  rw [FixedPairDecomposition.depth_weight_eq_scaled_quotient, mul_div_cancel₀ _ (quadratic_form_pos_3 f).ne']

private theorem backward_orbit_measure_identity (c : FixedPairDecomposition M) (f : ℕ) : √(c.polynomial_measure_constant c) = isi_100 (c.backward_orbit_parameter Λ f) := by
  rw [← FixedPairDecomposition.orbit_parameter_distance c c f, MetricCone.pairing_self_eq_norm_sq, Real.sqrt_sq (matrix_norm_nonneg _)]

private theorem decomposition_dist_eq_orbit_dist : c.polynomial_measure_constant_1 c' = dist (c.backward_orbit_parameter Λ f) (c'.backward_orbit_parameter Λ f) := by
  rw [FixedPairDecomposition.polynomial_measure_constant_1, ← FixedPairDecomposition.orbit_parameter_distance (Λ := Λ) c c f, ← FixedPairDecomposition.orbit_parameter_distance (Λ := Λ) c' c' f,
    ← FixedPairDecomposition.orbit_parameter_distance (Λ := Λ) c c' f, MetricCone.pairing_self_eq_norm_sq, MetricCone.pairing_self_eq_norm_sq, ← MetricCone.dist_sq_eq_symm_integral,
    Real.sqrt_sq dist_nonneg]

private theorem finite_projective_fiber : c.exi_113 (matrix_coordinate_pair (projective_point_matrix (Λ.coordinate_derivative_of_simple_root f s))) = (c.backward_orbit_parameter Λ f).exi_113 s := by
  rw [FixedPairDecomposition.specialization_field_range]
  rcases projective_matrix_coordinates (Λ.coordinate_derivative_of_simple_root f s) with e | e
  · rw [e]
  · rw [e]
    refine Mri_100.ext (funext fun a => ?_)
    simp only [FixedPairDecomposition.exi_113, IsCompleteFiltration.step_eq_1]
    rw [← neg_one_smul K (field_range_le_of_ratios_generate _)]
    exact (c.step a).polynomial_criterion_smul _ (neg_ne_zero.2 one_ne_zero)

private theorem tendsto_cofinite_pairing :
    Tendsto (fun v : OnePoint K => matrix_family_bilinear_form z (c.exi_113 (field_range_le_of_ratios_generate v))) cofinite
      (𝓝 (matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations Λ z) (c.backward_orbit_parameter Λ f))) := by
  have lim : Tendsto (fun v => matrix_family_bilinear_form z (c.exi_113 (field_range_le_of_ratios_generate (Λ.coordinate_derivative_of_simple_root f v)))) cofinite
      (𝓝 (matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations Λ z) (c.backward_orbit_parameter Λ f))) :=
    (TranscendentalParameter.tendsto_specialized_pairing (TranscendentalParameter.algebraic_relation_of_cofinite_specializations Λ z) (c.backward_orbit_parameter Λ f)).congr fun v => by
      rw [TranscendentalParameter.recover_lattice_coordinate, FixedPairDecomposition.specialization_field_range]
  have ne : (cofinite : Filter (OnePoint K)).NeBot :=
    @cofinite_neBot _ (Infinite.of_injective ((↑) : K → OnePoint K) OnePoint.coe_injective)
  have inj : Function.Injective (Λ.coordinate_derivative_of_simple_root f) :=
    Function.LeftInverse.injective (g := Λ.up f) (Λ.up_specialization f)
  obtain ⟨r, hr⟩ := c.exists_cofinite_pairing_limit z
  rwa [tendsto_nhds_unique' ne (hr.comp inj.tendsto_cofinite) lim] at hr

theorem estimate_add_pairing_le :
    TranscendentalParameter.estimate_of_single_depth_weight s z (c.backward_orbit_parameter Λ f) + matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations Λ z') (c.backward_orbit_parameter Λ f) ≤
      TranscendentalParameter.estimate_of_single_depth_weight s (z ⊞₂ z') (c.backward_orbit_parameter Λ f) := by
  have hr : Tendsto (fun v => matrix_family_bilinear_form (Λ.Q f • z') (c.exi_113 (field_range_le_of_ratios_generate v))) cofinite
      (𝓝 (Λ.Q f * matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations Λ z') (c.backward_orbit_parameter Λ f))) := by
    simpa only [MetricCone.bilinear_form_smul_left] using (tendsto_cofinite_pairing c f z').const_mul (Λ.Q f : ℝ)
  have h := FixedPairDecomposition.estimate_add_limit_le_translate (interpolation_bound_of_height (Λ.coordinate_derivative_of_simple_root f s)) c (Λ.Q f • z) (Λ.Q f • z') hr
  rw [← MetricCone.smul_metric_cone_box, local_weight_eq_mul_of_rank_eq, local_weight_eq_mul_of_rank_eq, ← mul_add] at h
  exact le_of_mul_le_mul_left h (quadratic_form_pos_3 f)

theorem backward_orbit_pairing_bound : TranscendentalParameter.estimate_of_single_depth_weight s z (c.backward_orbit_parameter Λ f) ≤ matrix_family_bilinear_form z ((c.backward_orbit_parameter Λ f).exi_113 s) := by
  have h := FixedPairDecomposition.depth_weight_le_pairing (interpolation_bound_of_height (Λ.coordinate_derivative_of_simple_root f s)) c (Λ.Q f • z)
  rw [local_weight_eq_mul_of_rank_eq, finite_projective_fiber, MetricCone.bilinear_form_smul_left] at h
  exact le_of_mul_le_mul_left h (quadratic_form_pos_3 f)

theorem estimate_difference_le_dist_mul_dist : (TranscendentalParameter.estimate_of_single_depth_weight s z (c.backward_orbit_parameter Λ f) - TranscendentalParameter.estimate_of_single_depth_weight s z' (c.backward_orbit_parameter Λ f)) -
    (TranscendentalParameter.estimate_of_single_depth_weight s z (c'.backward_orbit_parameter Λ f) - TranscendentalParameter.estimate_of_single_depth_weight s z' (c'.backward_orbit_parameter Λ f)) ≤
      dist z z' * dist (c.backward_orbit_parameter Λ f) (c'.backward_orbit_parameter Λ f) := by
  have h := FixedPairDecomposition.single_depth_weight_lipschitz (interpolation_bound_of_height (Λ.coordinate_derivative_of_simple_root f s)) c c' (Λ.Q f • z) (Λ.Q f • z')
  rw [local_weight_eq_mul_of_rank_eq, local_weight_eq_mul_of_rank_eq, local_weight_eq_mul_of_rank_eq, local_weight_eq_mul_of_rank_eq, MetricCone.dist_smul_smul, decomposition_dist_eq_orbit_dist] at h
  exact le_of_mul_le_mul_left (by linear_combination h) (quadratic_form_pos_3 f)

theorem orbit_parameter_lipschitz :
    TranscendentalParameter.estimate_of_single_depth_weight s z (c.backward_orbit_parameter Λ f) - TranscendentalParameter.estimate_of_single_depth_weight s z' (c.backward_orbit_parameter Λ f) ≤ dist z z' * isi_100 (c.backward_orbit_parameter Λ f) := by
  have h := FixedPairDecomposition.weight_sub_le_dist_mul_sqrt (interpolation_bound_of_height (Λ.coordinate_derivative_of_simple_root f s)) c (Λ.Q f • z) (Λ.Q f • z')
  rw [local_weight_eq_mul_of_rank_eq, local_weight_eq_mul_of_rank_eq, MetricCone.dist_smul_smul, backward_orbit_measure_identity] at h
  exact le_of_mul_le_mul_left (by linear_combination h) (quadratic_form_pos_3 f)

theorem orbit_measure_condition : real_function_measure_condition fun z => TranscendentalParameter.estimate_of_single_depth_weight s z (c.backward_orbit_parameter Λ f) := by
  intro x y t ht
  beta_reduce
  have h := FixedPairDecomposition.depth_weight_measure_condition (interpolation_bound_of_height (Λ.coordinate_derivative_of_simple_root f s)) c (Λ.Q f • x) (Λ.Q f • y) t ht
  rw [← MetricCone.stable_subset_smul _ _ _ ht, local_weight_eq_mul_of_rank_eq, local_weight_eq_mul_of_rank_eq, local_weight_eq_mul_of_rank_eq] at h
  exact le_of_mul_le_mul_left (by linear_combination h) (quadratic_form_pos_3 f)

theorem orbit_pairing_lower_bound : matrix_family_bilinear_form (c.backward_orbit_parameter Λ f) (c'.backward_orbit_parameter Λ f) - √(dist z z' ^ 2 + isi_100 (c.backward_orbit_parameter Λ f) ^ 2 -
    2 * (TranscendentalParameter.estimate_of_single_depth_weight s z' (c.backward_orbit_parameter Λ f) - TranscendentalParameter.estimate_of_single_depth_weight s z (c.backward_orbit_parameter Λ f))) * isi_100 (c'.backward_orbit_parameter Λ f) ≤
      TranscendentalParameter.estimate_of_single_depth_weight s z' (c'.backward_orbit_parameter Λ f) - TranscendentalParameter.estimate_of_single_depth_weight s z (c'.backward_orbit_parameter Λ f) := by
  have hQ := quadratic_form_pos_3 (Λ := Λ) f
  have h := FixedPairDecomposition.recursive_weight_estimate (interpolation_bound_of_height (Λ.coordinate_derivative_of_simple_root f s)) (rescale_fixed_pair c _ hQ) c' (Λ.Q f • z) (Λ.Q f • z')
  rw [← FixedPairDecomposition.orbit_parameter_distance (Λ := Λ) _ _ f, ← FixedPairDecomposition.orbit_parameter_distance (Λ := Λ) _ _ f,
    local_weight_eq_mul_of_rank_eq, local_weight_eq_mul_of_rank_eq, local_weight_eq_mul_of_rank_eq, local_weight_eq_mul_of_rank_eq, backward_orbit_smul c (Λ.re_quadratic_form_pos f), MetricCone.bilinear_form_smul_left,
    MetricCone.pairing_self_eq_norm_sq, MetricCone.gauss_valuation_smul, MetricCone.dist_smul_smul, single_depth_weight_smul, single_depth_weight_smul, backward_orbit_measure_identity c' f,
    show ∀ q d n a b : ℝ, (q * d) ^ 2 + (q * n) ^ 2 - 2 * (q * (q * a) - q * (q * b)) =
      q ^ 2 * (d ^ 2 + n ^ 2 - 2 * (a - b)) from fun _ _ _ _ _ => by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hQ.le] at h
  exact le_of_mul_le_mul_left (by linear_combination h) hQ

end PolynomialMeasures
end weighted_atlas_transform
end Ari_102

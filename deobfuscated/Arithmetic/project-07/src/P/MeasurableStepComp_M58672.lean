module

public import P.ReQuadraticFormPos_M67200

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100 Con_101
namespace weighted_atlas_transform
variable {K : Type} [Field K] [Infinite K] {Λ : ThresholdIndexedPath K} {M : Fin_101.{0} K}

namespace PolynomialMeasures

variable (ξ η : TranscendentalParameter Λ M) (s : OnePoint K) (z z' : M.F) (x : IterateGrowthBounds Λ M)

section Density
@[reducible] local instance h_arg_1839 : MetricSpace (IterateGrowthBounds Λ M) := Con_101.measure_metric

private theorem continuous_of_sqrt_dist_bound {Y : Type*} [PseudoMetricSpace Y] {F : IterateGrowthBounds Λ M → Y} (C : ℝ)
    (h : ∀ x y, dist (F x) (F y) ≤ C * √(is_term_conditional_prod x y)) : Continuous F := continuous_iff_continuousAt.2 fun y => by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun x => h x y) ?_)
  have lim : Tendsto (fun x => is_term_conditional_prod x y) (𝓝 y) (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 tendsto_id
  simpa using lim.sqrt.const_mul C

private theorem single_depth_weight_continuous : Continuous (IterateGrowthBounds.estimate_of_single_depth_weight s z : IterateGrowthBounds Λ M → ℝ) := continuous_of_sqrt_dist_bound (isi_100 z) fun x y =>
  abs_sub_le_iff.2 ⟨IterateGrowthBounds.weight_sub_le_bilinear s z x y, controlled_product_with_indicator_comm x y ▸ IterateGrowthBounds.weight_sub_le_bilinear s z y x⟩

private theorem continuous_residual_parameter : Continuous (Mri_100.algebraic_independent_of_adjoin_eq_top : IterateGrowthBounds Λ M → TranscendentalParameter Λ M) := continuous_of_sqrt_dist_bound 1 fun x y => by
  rw [← Mri_100.dist_sq_eq_controlled_product, Real.sqrt_sq dist_nonneg, one_mul]

private theorem generator_bound_mono_1 {F G : IterateGrowthBounds Λ M → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ x f (c : FixedPairDecomposition M), c.backward_orbit_parameter Λ f = Mri_100.algebraic_independent_of_adjoin_eq_top x → F x ≤ G x) (x : IterateGrowthBounds Λ M) : F x ≤ G x := by
  refine (isClosed_le hF hG).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨f, 𝔟, -, fin, -, mab_100, -⟩ := IterateGrowthBounds.exists_simultaneous_small_products x x (half_pos hε)
  exact ⟨_, h _ f _ (parameter_eq_generator_image 𝔟 fin f), mab_100.trans_lt (half_lt_self hε)⟩

theorem orbit_estimate_le_weight : matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top x) (TranscendentalParameter.algebraic_relation_of_cofinite_specializations Λ z) ≤ IterateGrowthBounds.estimate_of_single_depth_weight s z x := by
  refine generator_bound_mono_1 (continuous_bilinear_form_1.comp (continuous_residual_parameter.prodMk continuous_const)) (single_depth_weight_continuous s z)
    (fun x f c e => ?_) x
  have := estimate_add_pairing_le (Λ := Λ) c f s 0 z
  rwa [e, zero_box_add_1, residual_value_eq_inf, residual_value_eq_inf, IterateGrowthBounds.scaled_depth_weight_lower_bound, zero_add, matrix_family_pairing_comm] at this

theorem weight_le_bilinear_form : IterateGrowthBounds.estimate_of_single_depth_weight s z x ≤ matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (x.1 s)) z := by
  have fib : ∀ x : IterateGrowthBounds Λ M, TranscendentalParameter.exi_113 (Mri_100.algebraic_independent_of_adjoin_eq_top x) s = Mri_100.algebraic_independent_of_adjoin_eq_top (x.1 s) := fun x => Mri_100.residual_map_apply ..
  have cont : Continuous fun x : IterateGrowthBounds Λ M => TranscendentalParameter.exi_113 (Mri_100.algebraic_independent_of_adjoin_eq_top x) s :=
    (Mri_100.lipschitz_with_one_pullback (IterateGrowthBounds.ev s) (IterateGrowthBounds.eval_aeval_eq s) (IterateGrowthBounds.top_filtration_apply s)).continuous.comp continuous_residual_parameter
  rw [← fib]
  refine generator_bound_mono_1 (single_depth_weight_continuous s z) (continuous_bilinear_form_1.comp (cont.prodMk continuous_const)) (fun x f c e => ?_) x
  have := backward_orbit_pairing_bound (Λ := Λ) c f s z
  rwa [e, residual_value_eq_inf, matrix_family_pairing_comm] at this

theorem estimate_difference_le_dist_mul_norm : IterateGrowthBounds.estimate_of_single_depth_weight s z x - IterateGrowthBounds.estimate_of_single_depth_weight s z' x ≤ dist z z' * isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top x) := by
  refine generator_bound_mono_1 ((single_depth_weight_continuous s z).sub (single_depth_weight_continuous s z'))
    ((continuous_residual_parameter.dist continuous_const).const_mul _) (fun x f c e => ?_) x
  have := orbit_parameter_lipschitz (Λ := Λ) c f s z z'
  rwa [e, residual_value_eq_inf, residual_value_eq_inf] at this
end Density

theorem continuous_single_depth_estimate : Continuous fun z : M.F => IterateGrowthBounds.estimate_of_single_depth_weight s z x := by
  refine (LipschitzWith.of_le_add_mul' (isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top x)) fun z z' => ?_).continuous
  linarith [estimate_difference_le_dist_mul_norm s z z' x]

theorem measurable_step_comp : Measurable fun a => IterateGrowthBounds.estimate_of_single_depth_weight s z (ξ.step a) := by
  have pairing_bound_of_filtration_level : ∀ {y y' : M.F}, y ≤ y' → Measurable fun a => IterateGrowthBounds.estimate_of_single_depth_weight s y' (ξ.step a) - IterateGrowthBounds.estimate_of_single_depth_weight s y (ξ.step a) :=
    fun h => Antitone.measurable fun a b hab => by linarith [IterateGrowthBounds.depth_weight_difference_le s (ξ.anti hab) h]
  simpa [IterateGrowthBounds.scaled_depth_weight_lower_bound] using (pairing_bound_of_filtration_level (le_sup_right : 0 ≤ z ⊔ 0)).fun_sub (pairing_bound_of_filtration_level (le_sup_left : z ≤ z ⊔ 0))

theorem cell_scale_weight_bound : Integrable (Mri_100.cell_scale_weight (IterateGrowthBounds.estimate_of_single_depth_weight s z) ξ) := by
  refine Mri_100.filtration_degree_of_step_bounds (measurable_step_comp ξ s z) ?_ ?_
    fun a => ⟨orbit_estimate_le_weight s z _, weight_le_bilinear_form s z _⟩
  · simpa only [estimate_top_eq_projection, TranscendentalParameter.algebraic_relation_of_cofinite_specializations, Mri_100.map_filtration_value] using Mri_100.integrable_centered_weighted_tail ξ (TranscendentalParameter.algebraic_relation_of_cofinite_specializations Λ z)
  · simpa only [estimate_top_eq_projection] using! Mri_100.integrable_centered_weighted_tail (ξ.exi_113 s) z

private theorem abs_cell_weight_difference_bound {z₁ z z₂ : M.F} (h₁ : z₁ ≤ z) (h₂ : z ≤ z₂) (a : ℝ) :
    |Mri_100.cell_scale_weight (IterateGrowthBounds.estimate_of_single_depth_weight s z) ξ a| ≤ |Mri_100.cell_scale_weight (IterateGrowthBounds.estimate_of_single_depth_weight s z₁) ξ a| + |Mri_100.cell_scale_weight (IterateGrowthBounds.estimate_of_single_depth_weight s z₂) ξ a| := by
  simp only [Mri_100.cell_scale_weight]
  split_ifs
  · refine (abs_le_max_abs_abs ?_ ?_).trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
      |>.trans_eq (add_comm _ _)
    · linarith [IterateGrowthBounds.depth_weight_difference_le s (le_top : ξ.step a ≤ ⊤) h₂]
    · linarith [IterateGrowthBounds.depth_weight_difference_le s (le_top : ξ.step a ≤ ⊤) h₁]
  · refine (abs_le_max_abs_abs ?_ ?_).trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
    · simpa only [single_depth_weight_bot] using IterateGrowthBounds.depth_weight_difference_le s (bot_le : ⊥ ≤ ξ.step a) h₁
    · simpa only [single_depth_weight_bot] using IterateGrowthBounds.depth_weight_difference_le s (bot_le : ⊥ ≤ ξ.step a) h₂

theorem tendsto_truncated_weight : Tendsto (fun A : ℝ≥0 => TranscendentalParameter.estimate_of_single_depth_weight s (z.prime_weight_bound_of_uniform_estimate A) ξ) atTop (𝓝 (TranscendentalParameter.estimate_of_single_depth_weight s z ξ)) := by
  simp only [TranscendentalParameter.estimate_of_single_depth_weight, Mri_100.filtration_degree_eq_integral (cell_scale_weight_bound ξ s _)]
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun A => (cell_scale_weight_bound ξ s _).aestronglyMeasurable)
    (.of_forall fun A => .of_forall fun a => abs_cell_weight_difference_bound ξ s (z.prime_weight_mem_interval A).1 (z.prime_weight_mem_interval A).2 a)
    ((cell_scale_weight_bound ξ s _).abs.add (cell_scale_weight_bound ξ s _).abs) (.of_forall fun a => ?_)
  have lim : ∀ x : IterateGrowthBounds Λ M, Tendsto (fun A : ℝ≥0 => IterateGrowthBounds.estimate_of_single_depth_weight s (z.prime_weight_bound_of_uniform_estimate A) x) atTop (𝓝 (IterateGrowthBounds.estimate_of_single_depth_weight s z x)) := fun x =>
    ((continuous_single_depth_estimate s x).tendsto z).comp z.tendsto_filtration_approx
  simp only [Mri_100.cell_scale_weight]
  split_ifs
  exacts [(lim _).sub (lim _), (lim _).sub_const 0]

private theorem single_depth_estimate_variation_bound {R : ℝ} (hz : z.BoundedFiltration R) (x y : IterateGrowthBounds Λ M) (h : y ≤ x) :
    |IterateGrowthBounds.estimate_of_single_depth_weight s z x - IterateGrowthBounds.estimate_of_single_depth_weight s z y| ≤ R * (val x - val y) := by
  have const : ∀ c (x : IterateGrowthBounds Λ M), IterateGrowthBounds.estimate_of_single_depth_weight s (Mri_100.const c : M.F) x = c * val x := fun c x => by
    rw [← Mri_100.scalar_action_preserves_constants, IterateGrowthBounds.depth_weight_translate, IterateGrowthBounds.scaled_depth_weight_lower_bound, zero_add]
  have low := IterateGrowthBounds.depth_weight_difference_le s h (z := Mri_100.const (-R)) (z' := z) fun a => by
    rw [Mri_100.const_step]
    split_ifs with ha
    exacts [(hz.low a ha).ge, bot_le]
  have high := IterateGrowthBounds.depth_weight_difference_le s h (z := z) (z' := Mri_100.const R) fun a => by
    rw [Mri_100.const_step]
    split_ifs with ha
    exacts [le_top, (hz.high a (not_le.1 ha)).le]
  rw [const, const] at low high
  rw [abs_le]
  constructor <;> linarith

theorem continuous_truncated_weight (A : ℝ≥0) : Continuous (TranscendentalParameter.estimate_of_single_depth_weight s (z.prime_weight_bound_of_uniform_estimate A) : TranscendentalParameter Λ M → ℝ) := by
  refine (LipschitzWith.of_le_add_mul' (A * √(paired_integrals_eq_diagonal (IterateGrowthBounds Λ M))) fun ξ η => ?_).continuous
  exact sub_le_iff_le_add'.1 (Mri_100.filtration_degree_sub_le A.coe_nonneg
    (sub_le_controlled_product (single_depth_estimate_variation_bound s _ (z.bounded_filtration_truncate A))) (cell_scale_weight_bound ξ s _) (cell_scale_weight_bound η s _))

end PolynomialMeasures
end weighted_atlas_transform
end Ari_102

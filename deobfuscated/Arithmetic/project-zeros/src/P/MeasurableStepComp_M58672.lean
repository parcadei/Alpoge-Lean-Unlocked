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
    (h : ∀ x y, dist (F x) (F y) ≤ C * √(is_term_conditional_prod x y)) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun x₀ => tendsto_iff_dist_tendsto_zero.2 ?_
  have := ((continuous_id'.dist continuous_const :
    Continuous fun y : IterateGrowthBounds Λ M => dist y x₀).sqrt.const_mul C).tendsto x₀
  simp only [dist_self, Real.sqrt_zero, mul_zero] at this
  exact squeeze_zero (fun _ => dist_nonneg) (fun y => h y x₀) this

private theorem norm_eq_sqrt_controlled_product {L : Type*} [CompleteValuedLattice L] (S T : L) : dist (Mri_100.algebraic_independent_of_adjoin_eq_top S) (Mri_100.algebraic_independent_of_adjoin_eq_top T) = √(is_term_conditional_prod S T) := by
  rw [← Mri_100.dist_sq_eq_controlled_product, Real.sqrt_sq dist_nonneg]

private theorem single_depth_weight_continuous : Continuous (IterateGrowthBounds.estimate_of_single_depth_weight s z : IterateGrowthBounds Λ M → ℝ) :=
  continuous_of_sqrt_dist_bound (isi_100 z) fun x y => abs_sub_le_iff.2
    ⟨IterateGrowthBounds.weight_sub_le_bilinear s z x y, Con_101.controlled_product_with_indicator_comm x y ▸ IterateGrowthBounds.weight_sub_le_bilinear s z y x⟩

private theorem continuous_residual_parameter : Continuous (Mri_100.algebraic_independent_of_adjoin_eq_top : IterateGrowthBounds Λ M → TranscendentalParameter Λ M) :=
  continuous_of_sqrt_dist_bound 1 fun x y => by rw [norm_eq_sqrt_controlled_product, one_mul]

private theorem residual_independence_apply : Continuous fun x : IterateGrowthBounds Λ M => Mri_100.algebraic_independent_of_adjoin_eq_top (x.1 s) :=
  continuous_of_sqrt_dist_bound 1 fun x y => by
    rw [norm_eq_sqrt_controlled_product, one_mul]
    exact Real.sqrt_le_sqrt ((IterateGrowthBounds.product_bound_iff x y _).1 le_rfl s)

private theorem generator_bound_mono_1 {F G : IterateGrowthBounds Λ M → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ x f (c : FixedPairDecomposition M), c.backward_orbit_parameter Λ f = Mri_100.algebraic_independent_of_adjoin_eq_top x → F x ≤ G x) (x : IterateGrowthBounds Λ M) : F x ≤ G x := by
  refine closure_minimal (s := {y | ∃ (f : ℕ) (c : FixedPairDecomposition M), c.backward_orbit_parameter Λ f = Mri_100.algebraic_independent_of_adjoin_eq_top y})
    (fun y ⟨f, c, hc⟩ => h y f c hc) (isClosed_le hF hG) (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨f, 𝔞, _, ha, _, hx, _⟩ := IterateGrowthBounds.exists_simultaneous_small_products (Λ := Λ) x x (half_pos hε)
  exact ⟨_, ⟨f, pair_decomposition_of_measure 𝔞 ha, parameter_eq_generator_image 𝔞 ha f⟩, hx.trans_lt (half_lt_self hε)⟩

theorem orbit_estimate_le_weight : matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top x) (TranscendentalParameter.algebraic_relation_of_cofinite_specializations Λ z) ≤ IterateGrowthBounds.estimate_of_single_depth_weight s z x := by
  refine generator_bound_mono_1 (continuous_bilinear_form_1.comp (continuous_residual_parameter.prodMk continuous_const)) (single_depth_weight_continuous s z) (fun y f c hc => ?_) x
  have := estimate_add_pairing_le (Λ := Λ) c f s 0 z
  rwa [hc, zero_box_add_1, residual_value_eq_inf, residual_value_eq_inf, IterateGrowthBounds.scaled_depth_weight_lower_bound, zero_add, matrix_family_pairing_comm] at this

theorem weight_le_bilinear_form : IterateGrowthBounds.estimate_of_single_depth_weight s z x ≤ matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (x.1 s)) z := by
  refine generator_bound_mono_1 (single_depth_weight_continuous s z)
    (continuous_bilinear_form_1.comp ((residual_independence_apply s).prodMk continuous_const)) (fun y f c hc => ?_) x
  have e : TranscendentalParameter.exi_113 (Mri_100.algebraic_independent_of_adjoin_eq_top y) s = Mri_100.algebraic_independent_of_adjoin_eq_top (y.1 s) := Mri_100.residual_map_apply _ _ _ y
  have := backward_orbit_pairing_bound (Λ := Λ) c f s z
  rwa [hc, residual_value_eq_inf, e, matrix_family_pairing_comm] at this

theorem estimate_difference_le_dist_mul_norm : IterateGrowthBounds.estimate_of_single_depth_weight s z x - IterateGrowthBounds.estimate_of_single_depth_weight s z' x ≤ dist z z' * isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top x) := by
  refine generator_bound_mono_1 ((single_depth_weight_continuous s z).sub (single_depth_weight_continuous s z')) (continuous_const.mul (continuous_residual_parameter.dist continuous_const))
    (fun y f c hc => ?_) x
  have := orbit_parameter_lipschitz (Λ := Λ) c f s z z'
  rwa [hc, residual_value_eq_inf, residual_value_eq_inf] at this
end Density

theorem continuous_single_depth_estimate : Continuous fun z : M.F => IterateGrowthBounds.estimate_of_single_depth_weight s z x :=
  (LipschitzWith.of_le_add_mul' (isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top x)) fun z z' => by
    linarith [estimate_difference_le_dist_mul_norm s z z' x]).continuous

theorem measurable_step_comp : Measurable fun a => IterateGrowthBounds.estimate_of_single_depth_weight s z (ξ.step a) := by
  have up : Monotone fun x : IterateGrowthBounds Λ M => IterateGrowthBounds.estimate_of_single_depth_weight s z x - IterateGrowthBounds.estimate_of_single_depth_weight s (z ⊓ 0) x := fun y x h => by
    have := IterateGrowthBounds.depth_weight_difference_le s h (z := z ⊓ 0) (z' := z) fun _ => inf_le_left
    linarith
  have down : Antitone fun x : IterateGrowthBounds Λ M => IterateGrowthBounds.estimate_of_single_depth_weight s (z ⊓ 0) x := fun y x h => by
    have := IterateGrowthBounds.depth_weight_difference_le s h (z := z ⊓ 0) (z' := 0) fun _ => inf_le_right
    rw [IterateGrowthBounds.scaled_depth_weight_lower_bound, IterateGrowthBounds.scaled_depth_weight_lower_bound] at this
    linarith
  have := (Monotone.comp_antitone up ξ.anti).measurable.add (Antitone.comp down ξ.anti).measurable
  simpa [Function.comp_def, Pi.add_def] using this

private theorem abs_cell_weight_difference_bound {z₁ z₂ : M.F} (h₁ : z₁ ≤ z) (h₂ : z ≤ z₂) (a : ℝ) :
    |Mri_100.cell_scale_weight (IterateGrowthBounds.estimate_of_single_depth_weight s z) ξ a| ≤ |Mri_100.cell_scale_weight (IterateGrowthBounds.estimate_of_single_depth_weight s z₁) ξ a| + |Mri_100.cell_scale_weight (IterateGrowthBounds.estimate_of_single_depth_weight s z₂) ξ a| := by
  refine le_trans ?_ (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
  rcases le_or_gt a 0 with ha | ha
  · have k₁ := IterateGrowthBounds.depth_weight_difference_le s (le_top : ξ.step a ≤ ⊤) h₁
    have k₂ := IterateGrowthBounds.depth_weight_difference_le s (le_top : ξ.step a ≤ ⊤) h₂
    simp only [Mri_100.cell_scale_weight, ha, ↓reduceIte] at k₁ k₂ ⊢
    rw [max_comm]
    exact abs_le_max_abs_abs (by linarith) (by linarith)
  · have k₁ := IterateGrowthBounds.depth_weight_difference_le s (bot_le : ⊥ ≤ ξ.step a) h₁
    have k₂ := IterateGrowthBounds.depth_weight_difference_le s (bot_le : ⊥ ≤ ξ.step a) h₂
    simp only [Mri_100.cell_scale_weight, ha.not_ge, ↓reduceIte, single_depth_weight_bot] at k₁ k₂ ⊢
    exact abs_le_max_abs_abs (by linarith) (by linarith)

theorem cell_scale_weight_bound : Integrable (Mri_100.cell_scale_weight (IterateGrowthBounds.estimate_of_single_depth_weight s z) ξ) := by
  refine Mri_100.filtration_degree_of_step_bounds (lo := fun a => matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (ξ.step a)) (TranscendentalParameter.algebraic_relation_of_cofinite_specializations Λ z))
    (hi := fun a => matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((ξ.exi_113 s).step a)) z) (measurable_step_comp ξ s z) ?_ ?_
    fun a => ⟨orbit_estimate_le_weight s z _, weight_le_bilinear_form s z _⟩
  · simpa only [show (TranscendentalParameter.algebraic_relation_of_cofinite_specializations Λ z).mul_volume_ball_le_lintegral_of_circle_average = z.mul_volume_ball_le_lintegral_of_circle_average from Mri_100.map_filtration_value _ _ _ _, estimate_top_eq_projection] using Mri_100.integrable_centered_weighted_tail ξ (TranscendentalParameter.algebraic_relation_of_cofinite_specializations Λ z)
  · simpa only [estimate_top_eq_projection] using Mri_100.integrable_centered_weighted_tail (ξ.exi_113 s) z

theorem tendsto_truncated_weight : Tendsto (fun A : ℝ≥0 => TranscendentalParameter.estimate_of_single_depth_weight s (z.prime_weight_bound_of_uniform_estimate A) ξ) atTop (𝓝 (TranscendentalParameter.estimate_of_single_depth_weight s z ξ)) := by
  have e : ∀ w : M.F, TranscendentalParameter.estimate_of_single_depth_weight s w ξ = ∫ a, Mri_100.cell_scale_weight (IterateGrowthBounds.estimate_of_single_depth_weight s w) ξ a :=
    fun w => Mri_100.filtration_degree_eq_integral (cell_scale_weight_bound ξ s w)
  simp only [e]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun a => |Mri_100.cell_scale_weight (IterateGrowthBounds.estimate_of_single_depth_weight s (z ⊓ 0)) ξ a| + |Mri_100.cell_scale_weight (IterateGrowthBounds.estimate_of_single_depth_weight s (z ⊔ 0)) ξ a|)
    (.of_forall fun A => (cell_scale_weight_bound ξ s _).aestronglyMeasurable)
    (.of_forall fun A => .of_forall fun a => ?_)
    ((cell_scale_weight_bound ξ s _).abs.add (cell_scale_weight_bound ξ s _).abs) (.of_forall fun a => ?_)
  · rw [Real.norm_eq_abs]
    exact abs_cell_weight_difference_bound ξ s _ (Mri_100.prime_weight_mem_interval A z).1 (Mri_100.prime_weight_mem_interval A z).2 a
  · have c := fun x : IterateGrowthBounds Λ M => ((continuous_single_depth_estimate s x).tendsto z).comp (Mri_100.tendsto_filtration_approx z)
    unfold Mri_100.cell_scale_weight
    split_ifs
    · exact (c (ξ.step a)).sub (c ⊤)
    · simpa only [sub_zero, Function.comp_def] using c (ξ.step a)

private theorem single_depth_estimate_variation_bound {R : ℝ} (hz : z.BoundedFiltration R) (x y : IterateGrowthBounds Λ M) (h : y ≤ x) :
    |IterateGrowthBounds.estimate_of_single_depth_weight s z x - IterateGrowthBounds.estimate_of_single_depth_weight s z y| ≤ R * (val x - val y) := by
  have lo : ∀ a, (Mri_100.const (-R) : M.F).step a ≤ z.step a := fun a => by
    rw [Mri_100.const_step]; split_ifs with ha
    exacts [(hz.low a ha).ge, bot_le]
  have hi : ∀ a, z.step a ≤ (Mri_100.const R : M.F).step a := fun a => by
    rw [Mri_100.const_step]; split_ifs with ha
    exacts [le_top, (hz.high a (not_le.1 ha)).le]
  have c : ∀ c : ℝ, IterateGrowthBounds.estimate_of_single_depth_weight s (Mri_100.const c : M.F) x - IterateGrowthBounds.estimate_of_single_depth_weight s (Mri_100.const c) y = c * (val x - val y) := fun c => by
    simp only [← Mri_100.scalar_action_preserves_constants, IterateGrowthBounds.depth_weight_translate, IterateGrowthBounds.scaled_depth_weight_lower_bound]
    ring
  have h₁ := IterateGrowthBounds.depth_weight_difference_le s h lo
  have h₂ := IterateGrowthBounds.depth_weight_difference_le s h hi
  rw [c] at h₁ h₂
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem continuous_truncated_weight (A : ℝ≥0) : Continuous (TranscendentalParameter.estimate_of_single_depth_weight s (z.prime_weight_bound_of_uniform_estimate A) : TranscendentalParameter Λ M → ℝ) := by
  have exists_eval_growth_lipschitz : ∀ S T : IterateGrowthBounds Λ M, IterateGrowthBounds.estimate_of_single_depth_weight s (z.prime_weight_bound_of_uniform_estimate A) S - IterateGrowthBounds.estimate_of_single_depth_weight s (z.prime_weight_bound_of_uniform_estimate A) T ≤ A * is_term_conditional_prod S T :=
    Con_101.sub_le_controlled_product (single_depth_estimate_variation_bound s _ (Mri_100.bounded_filtration_truncate z A))
  refine (LipschitzWith.of_le_add_mul' (A * √(paired_integrals_eq_diagonal (IterateGrowthBounds Λ M))) fun ξ η => ?_).continuous
  exact sub_le_iff_le_add'.1 (Mri_100.filtration_degree_sub_le A.2 exists_eval_growth_lipschitz (cell_scale_weight_bound ξ s _) (cell_scale_weight_bound η s _))

end PolynomialMeasures
end weighted_atlas_transform
end Ari_102

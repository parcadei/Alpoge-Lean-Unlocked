module

public import P.BilinearFormFactor_M49649

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K}

abbrev scale_element (z : M.F) (θ : ℝ) : M.F := (z.represents_ultralimit_scalar_action θ).modular_transition 1 0 one_pos

theorem shifted_step_apply (z : M.F) (θ a : ℝ) : (scale_element z θ).step a = z.step (⌈a⌉ - θ) := by simp

theorem scaled_truncation_bounded (z : M.F) (θ : ℝ) (n : ℕ) : is_bounded_integral_filtration ((scale_element z θ).prime_weight_bound_of_uniform_estimate n) n := by
  refine ⟨fun a => ?_, (Mri_100.bounded_filtration_truncate _ n).low _ le_rfl, (Mri_100.bounded_filtration_truncate _ n).high _ (by simp)⟩
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ -n ↔ a ≤ -n := by exact_mod_cast Int.ceil_le (z := -n)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ n ↔ a ≤ n := by exact_mod_cast Int.ceil_le (z := n)
  simp only [Mri_100.truncated_filtration_step, shifted_step_apply, NNReal.coe_natCast, low, high, Int.ceil_intCast]

theorem step_mono_of_uniform_estimate {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (A : ℝ≥0) (a : ℝ) :
    (z.prime_weight_bound_of_uniform_estimate A).step a ≤ (z'.prime_weight_bound_of_uniform_estimate A).step a := by
  simp only [Mri_100.truncated_filtration_step]
  split_ifs
  exacts [le_rfl, h a, le_rfl]

theorem scaled_integral_upper_bound (z : M.F) {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (n : ℕ) :
    isi_100 ((scale_element z θ).prime_weight_bound_of_uniform_estimate n) ≤ √M.paired_integrals_eq_diagonal + (isi_100 z + √M.paired_integrals_eq_diagonal) := by
  have clip := (Mri_100.lipschitz_scaled_projection (n : ℝ≥0)).dist_le_mul (scale_element z θ) 0
  rw [(Mri_100.bounded_filtration_zero.mono (NNReal.coe_nonneg _)).truncate_normalized_eq, NNReal.coe_one, one_mul] at clip
  have round := Mri_100.dist_discretization_le (θ := 0) one_pos (z.represents_ultralimit_scalar_action θ)
  rw [one_mul, dist_comm] at round
  have const : isi_100 ((0 : M.F).represents_ultralimit_scalar_action θ) ≤ √M.paired_integrals_eq_diagonal := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [Mri_100.scalar_action_preserves_constants]
    have := Mri_100.filtration_square_le (x := (Mri_100.const θ : M.F)) (R := 1)
      (Mri_100.const_step_eq_top (by linarith [hθ.1])) fun a ha => Mri_100.const_step_eq_bot_of_lt (hθ.2.trans_lt ha)
    rwa [one_pow, one_mul] at this
  exact clip.trans ((dist_triangle4 _ (z.represents_ultralimit_scalar_action θ) ((0 : M.F).represents_ultralimit_scalar_action θ) _).trans
    ((add_assoc _ _ _).trans_le (add_le_add round (add_le_add (Mri_100.dist_scalar_action_1 z 0 θ).le const))))

namespace SaturatedSiegelFamilyData
variable (𝔟 : SaturatedSiegelFamilyData M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem depth_weight_eq_matrix_action_weight {z : M.F} {R : ℕ} (hz : is_bounded_integral_filtration z R) : 𝔟.estimate_of_single_depth_weight g z = 𝔟.matrix_action_weight g z R := by
  rw [𝔟.matrix_scale_weight_bound hg (bounded_of_integral_filtration hz), intervalIntegral.integral_congr_ae (g := fun _ => 𝔟.matrix_action_weight g z R)
    (.of_forall fun a ha => ?_)]
  · simp
  rw [Set.uIoc_of_le (by linarith)] at ha
  have step : ∀ i : ℕ, z.step (a - i) = z.step (R - i) := fun i => by
    rw [hz.1, Int.ceil_sub_natCast, show ⌈a⌉ = R from Int.ceil_eq_iff.2 (by exact_mod_cast ha)]
    norm_cast
  simp only [matrix_scale_weight, step]
  rfl

theorem depth_weight_mono {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) : 𝔟.estimate_of_single_depth_weight g z ≤ 𝔟.estimate_of_single_depth_weight g z' :=
  le_of_tendsto_of_tendsto' (𝔟.tendsto_normalized_depth_weight hg z) (𝔟.tendsto_normalized_depth_weight hg z') fun q =>
    div_le_div_of_nonneg_right (𝔟.matrix_weight_mono h q) q.cast_nonneg

theorem depth_weight_zero : 𝔟.estimate_of_single_depth_weight g 0 = 0 :=
  tendsto_nhds_unique (𝔟.tendsto_normalized_depth_weight hg 0) (by simp [matrix_weight_zero])

theorem tendsto_truncated_weight (z : M.F) : Tendsto (fun n : ℕ => 𝔟.estimate_of_single_depth_weight g (z.prime_weight_bound_of_uniform_estimate n)) atTop (𝓝 (𝔟.estimate_of_single_depth_weight g z)) := by
  have lim := (Mri_100.tendsto_dist_approx_zero z).const_mul √𝔟.exi_111
  rw [mul_zero] at lim
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim)
  rw [dist_comm]
  exact 𝔟.abs_weight_sub_le_dist hg _ _

theorem scaled_weight_estimate (z : M.F) (n : ℕ) :
    𝔟.estimate_of_single_depth_weight g (z.prime_weight_bound_of_uniform_estimate n) = ∫ θ in (0 : ℝ)..1, 𝔟.estimate_of_single_depth_weight g ((scale_element z θ).prime_weight_bound_of_uniform_estimate n) := by
  have flip := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun a => 𝔟.matrix_scale_weight g (2 * n) (z.prime_weight_bound_of_uniform_estimate n) a - n * 𝔟.exi_111) n
  rw [sub_zero] at flip
  rw [𝔟.matrix_scale_weight_bound hg (R := n) (Mri_100.bounded_filtration_truncate z n), ← flip]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (1 : ℝ))] with θ h1 hθ
  rw [Set.uIoc_of_le zero_le_one] at hθ
  have lt : θ < 1 := hθ.2.lt_of_ne h1
  rw [𝔟.depth_weight_eq_matrix_action_weight hg (scaled_truncation_bounded z θ n), matrix_action_weight, matrix_scale_weight, matrix_sequence_measure, exists_common_integral_basis]
  congr 4
  funext i
  have hi : ((i : ℕ) : ℝ) + 1 ≤ 2 * n := by exact_mod_cast i.2
  have i0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  simp only [Mri_100.truncated_filtration_step, shifted_step_apply, NNReal.coe_natCast]
  rw [ite_eq_right (by linarith), ite_eq_left (by linarith [hθ.1]), ite_eq_right (by linarith),
    ite_eq_left (by linarith), Int.ceil_sub_natCast, Int.ceil_natCast]
  congr 1
  push_cast
  ring

theorem estimate_eq_integral_scaled_weight (z : M.F) : 𝔟.estimate_of_single_depth_weight g z = ∫ θ in (0 : ℝ)..1, 𝔟.estimate_of_single_depth_weight g (scale_element z θ) := by
  refine tendsto_nhds_unique (𝔟.tendsto_truncated_weight hg z) ?_
  simp only [𝔟.scaled_weight_estimate hg z]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => √𝔟.exi_111 * (√M.paired_integrals_eq_diagonal + (isi_100 z + √M.paired_integrals_eq_diagonal))) (.of_forall fun n => ?_)
    (.of_forall fun n => .of_forall fun θ hθ => ?_) intervalIntegrable_const
    (.of_forall fun θ _ => 𝔟.tendsto_truncated_weight hg _)
  · refine (Monotone.measurable fun θ θ' h => 𝔟.depth_weight_mono hg (step_mono_of_uniform_estimate (fun a => ?_) _)).aestronglyMeasurable
    rw [shifted_step_apply, shifted_step_apply]
    exact z.anti (sub_le_sub_left h _)
  · rw [Set.uIoc_of_le zero_le_one] at hθ
    have := 𝔟.abs_weight_sub_le_dist hg ((scale_element z θ).prime_weight_bound_of_uniform_estimate n) 0
    rw [𝔟.depth_weight_zero hg, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left (scaled_integral_upper_bound z hθ n) (Real.sqrt_nonneg _))

theorem unit_filtration_estimate_formula {z : M.F} (h₀ : ∀ a ≤ 0, z.step a = ⊤) (h₁ : ∀ a > 1, z.step a = ⊥) :
    𝔟.estimate_of_single_depth_weight g z = matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.exi_113 (matrix_coordinate_pair g))) z := by
  have hz : z.BoundedFiltration (1 : ℕ) := ⟨fun a ha => h₀ a (by simp at ha; linarith), fun a ha => h₁ a (by simpa using ha)⟩
  rw [𝔟.matrix_scale_weight_bound hg hz, Mri_100.step_pairing_eq_integral, Nat.cast_one, sub_self,
    intervalIntegral.integral_of_le zero_le_one]
  refine (setIntegral_congr_fun measurableSet_Ioc fun a ha => ?_).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha => ?_)
  · rw [matrix_scale_weight, 𝔟.matrix_sequence_measure_succ hg (q := 1) (h₀ _ (by simpa using ha.2)), 𝔟.congruence_measure_one hg,
      ite_eq_right ha.1.not_ge]
    simp [Fin_101.val_eq_ratio_multiplier]
  · rcases le_or_gt a 0 with h | h
    · rw [h₀ a h, inf_top_eq, ite_eq_left h, sub_self]
    · rw [h₁ a (not_le.1 fun h' => ha ⟨h, h'⟩), inf_bot_eq, ite_eq_right h.not_ge, CompleteValuedLattice.val_bot, sub_zero]

end SaturatedSiegelFamilyData

theorem FixedPairDecomposition.glued_residue_error (c : FixedPairDecomposition M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) (q : ℕ) :
    Integrable (fun a => (c.step a).matrix_weight g z q - if a ≤ 0 then z.mul_volume_ball_le_lintegral_of_circle_average * q else 0) ∧
    matrix_family_bilinear_form (subspace_complexity_filtration z q) (c.exists_glued_residue_data g hg q) - matrix_family_bilinear_form (subspace_complexity_filtration (0 : M.F) q) (c.exists_glued_residue_data g hg q) =
      ∫ a, ((c.step a).matrix_weight g z q - if a ≤ 0 then z.mul_volume_ball_le_lintegral_of_circle_average * q else 0) := by
  have mean : (subspace_complexity_filtration z q).mul_volume_ball_le_lintegral_of_circle_average - (subspace_complexity_filtration (0 : M.F) q).mul_volume_ball_le_lintegral_of_circle_average = z.mul_volume_ball_le_lintegral_of_circle_average * q := by
    have := SaturatedSiegelFamilyData.bilinear_form_factor hg ⊤ z q
    rw [SaturatedSiegelFamilyData.matrix_weight, SaturatedSiegelFamilyData.glue_const _ hg, product_top_eq_top, matrix_family_pairing_comm, matrix_family_pairing_comm (subspace_complexity_filtration 0 q)] at this
    simpa only [Mri_100.residual_top, Mri_100.bilinear_form_const_left, one_mul] using this
  have e : ∀ a, ((c.step a).matrix_weight g z q - if a ≤ 0 then z.mul_volume_ball_le_lintegral_of_circle_average * q else 0) =
      (matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((c.exists_glued_residue_data g hg q).step a)) (subspace_complexity_filtration z q) - if a ≤ 0 then (subspace_complexity_filtration z q).mul_volume_ball_le_lintegral_of_circle_average else 0) -
      (matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((c.exists_glued_residue_data g hg q).step a)) (subspace_complexity_filtration 0 q) - if a ≤ 0 then (subspace_complexity_filtration (0 : M.F) q).mul_volume_ball_le_lintegral_of_circle_average else 0) := by
    intro a
    rw [SaturatedSiegelFamilyData.matrix_weight, matrix_family_pairing_comm, matrix_family_pairing_comm (subspace_complexity_filtration 0 q), ← mean]
    change _ = matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((c.step a).exists_glued_residue_data g q)) _ - _ - (matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((c.step a).exists_glued_residue_data g q)) _ - _)
    split_ifs <;> ring
  simp only [e]
  refine ⟨(Mri_100.integrable_centered_weighted_tail _ _).sub (Mri_100.integrable_centered_weighted_tail _ _), ?_⟩
  rw [integral_sub (Mri_100.integrable_centered_weighted_tail _ _) (Mri_100.integrable_centered_weighted_tail _ _), ← Mri_100.integrable_and_pairing_eq_integral, ← Mri_100.integrable_and_pairing_eq_integral,
    matrix_family_pairing_comm, matrix_family_pairing_comm (subspace_complexity_filtration 0 q)]

theorem FixedPairDecomposition.normalized_weight_tendsto (c : FixedPairDecomposition M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) :
    Tendsto (fun q : ℕ => ∫ a, ((c.step a).matrix_weight g z q - if a ≤ 0 then z.mul_volume_ball_le_lintegral_of_circle_average * q else 0) / q) atTop
      (𝓝 (c.estimate_of_single_depth_weight g z)) := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  have e : c.estimate_of_single_depth_weight g z = ∫ a, ((c.step a).estimate_of_single_depth_weight g z - if a ≤ 0 then z.mul_volume_ball_le_lintegral_of_circle_average else 0) := by
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
    simp only [le_iff_lt_or_eq, show ¬ a = 0 from ha, or_false]
  have div : ∀ q : ℕ, 0 < q → ∀ a, ((c.step a).matrix_weight g z q - if a ≤ 0 then z.mul_volume_ball_le_lintegral_of_circle_average * q else 0) / q =
      (c.step a).matrix_weight g z q / q - if a ≤ 0 then z.mul_volume_ball_le_lintegral_of_circle_average else 0 := fun q hq a => by
    rw [sub_div, ite_div, zero_div, mul_div_cancel_right₀ _ (by positivity)]
  rw [e]
  refine tendsto_integral_filter_of_dominated_convergence
    ((Set.Icc (min lo 0) (max hi 1)).indicator fun _ => √M.paired_integrals_eq_diagonal * isi_100 z + |z.mul_volume_ball_le_lintegral_of_circle_average|)
    (.of_forall fun q => ((c.glued_residue_error hg z q).1.div_const _).aestronglyMeasurable) ?_
    ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc) (.of_forall fun a => ?_)
  · filter_upwards [eventually_gt_atTop 0] with q hq
    refine .of_forall fun a => ?_
    by_cases ha : a ∈ Set.Icc (min lo 0) (max hi 1)
    · have exists_eval_growth_lipschitz := (c.step a).normalized_matrix_weight_lipschitz hg z 0 q
      rw [SaturatedSiegelFamilyData.matrix_weight_zero, zero_div, sub_zero] at exists_eval_growth_lipschitz
      rw [div q hq, Set.indicator_of_mem ha]
      refine (abs_sub _ _).trans (add_le_add (exists_eval_growth_lipschitz.trans ?_) (by split_ifs <;> simp))
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (c.step a).minor_rank_le_diagonal) dist_nonneg
    rw [Set.indicator_of_notMem ha, norm_le_zero_iff, div_eq_zero_iff]
    left
    rcases not_and_or.1 ha with h | h
    · rw [not_le, lt_min_iff] at h
      have top : c.step a = SaturatedSiegelFamilyData.const ⊤ :=
        le_antisymm (fun e => le_top.trans (SaturatedSiegelFamilyData.const_top_apply e).ge) (hlo ▸ c.anti h.1.le)
      rw [top, SaturatedSiegelFamilyData.bilinear_form_factor hg, ite_eq_left h.2.le, Mri_100.residual_top, Mri_100.bilinear_form_const_left, one_mul, sub_self]
    · rw [not_le, max_lt_iff] at h
      have bot : c.step a = SaturatedSiegelFamilyData.const ⊥ := le_antisymm (hhi ▸ c.anti h.1.le) fun e => (SaturatedSiegelFamilyData.const_bot_apply e).le.trans bot_le
      rw [bot, SaturatedSiegelFamilyData.bilinear_form_factor hg, ite_eq_right (by linarith [h.2]), Mri_100.residual_bot, bilinear_form_zero_left, zero_mul, sub_self]
  · refine (((c.step a).tendsto_normalized_depth_weight hg z).sub_const _).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with q hq using (div q hq a).symm

end weighted_atlas_transform
end Ari_102

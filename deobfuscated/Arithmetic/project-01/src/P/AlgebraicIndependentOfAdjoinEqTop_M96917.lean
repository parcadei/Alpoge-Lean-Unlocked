module

public import P.PlaneInterpolationBound_M20904
public import P.IntegrableStepSubIndicator_M80717

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.ContinuousIntegration_3
universe u
open MetricCone Mri_100

section One
variable {L : Type*} [CompleteValuedLattice L]

theorem integral_first_marginal (x : Mri_100 L) {f : ℝ → ℝ} (hf : Continuous f) : ∫ a, f a ∂x.exists_computable_theta_level = ∫ p, f p.1 ∂theta_add_two_smul x x := by
  rw [← map_fst_joint_measure x x, integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]

theorem polynomial_backward_orbit_id : ThresholdIndexedPath id := ⟨monotone_id, 1, fun a => by simp⟩

theorem weighted_norm_smul_2 (t : ℝ≥0) : ThresholdIndexedPath fun a => t * a :=
  ⟨monotone_id.const_mul t.coe_nonneg, t, fun a => by
    rw [abs_mul, NNReal.abs_eq]; exact mul_le_mul_of_nonneg_left (by linarith) t.coe_nonneg⟩

theorem clamp_orbit (A : ℝ≥0) : ThresholdIndexedPath fun a => max (-A) (min A a) :=
  ⟨monotone_const.max (monotone_const.min monotone_id), A, fun a => by
    have h : |max (-(A : ℝ)) (min A a)| ≤ A :=
      abs_le.2 ⟨le_max_left _ _, max_le (neg_le_self A.coe_nonneg) (min_le_left _ _)⟩
    nlinarith [mul_nonneg A.coe_nonneg (abs_nonneg a)]⟩

theorem distance_sq_eq_integral_composed {φ : ℝ → ℝ} (h : ThresholdIndexedPath φ) (x y : Mri_100 L) :
    dist (comp φ h x) y ^ 2 = ∫ p, (φ p.1 - p.2) ^ 2 ∂theta_add_two_smul x y := by
  have hm := h.mono.measurable
  conv_lhs => rw [← comp_id_1 polynomial_backward_orbit_id y]
  rw [frame_dist_sq_eq_integral, joint_measure_comp, integral_map (by fun_prop) (by fun_prop)]
  rfl

theorem dist_scalar_action_le (x : Mri_100 L) (c d : ℝ) : dist (x.represents_ultralimit_scalar_action c) (x.represents_ultralimit_scalar_action d) ≤ |c - d| * √(paired_integrals_eq_diagonal L) :=
  dist_le_of_mutual_shift (abs_nonneg _) (fun a => x.anti (by linarith [le_abs_self (c - d)]))
    fun a => x.anti (by linarith [neg_abs_le (c - d)])

theorem norm_add_sq_eq_sum_pairings (x y : Mri_100 L) : isi_100 (x ⊞₂ y) ^ 2 = matrix_family_bilinear_form (x ⊞₂ y) x + matrix_family_bilinear_form (x ⊞₂ y) y := by
  have h₁ := dist_add_right_1 x y
  have h₂ := dist_add_right_1 y x
  rw [binary_sum_comm y x] at h₂
  rw [matrix_family_bilinear_form, matrix_family_bilinear_form, dist_comm _ x, dist_comm _ y, h₁, h₂]
  ring
end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteValuedLattice (L i)] {N : Type u} [CompleteValuedLattice N]
  {U : CompleteValuedLattice.UltraproductQuotient 𝒰 L N} {x y : ∀ i, Mri_100 (L i)} {z w : Mri_100 N}

namespace represents_ultralimit

theorem tendsto_filtration_integral (hx : represents_ultralimit U x z) {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ a, |f a| ≤ C * (1 + a ^ 2)) :
    Tendsto (fun i => ∫ a, f a ∂(x i).exists_computable_theta_level) 𝒰 (𝓝 (∫ a, f a ∂z.exists_computable_theta_level)) := by
  have analytic_geometry : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  simp only [integral_first_marginal _ hf]
  exact hx.tendsto_integral_along_ultrafilter hx (hf.comp continuous_fst) (C := C) fun p =>
    (hC p.1).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) analytic_geometry)

theorem tendsto_bilinear_form_1 (hx : represents_ultralimit U x z) (hy : represents_ultralimit U y w) : Tendsto (fun i => matrix_family_bilinear_form (x i) (y i)) 𝒰 (𝓝 (matrix_family_bilinear_form z w)) := by
  simp only [independent_sum_matrix_estimate]
  refine hx.tendsto_integral_along_ultrafilter hy (by fun_prop) (C := 1) fun p => abs_le.2 ⟨?_, ?_⟩
  · nlinarith [sq_nonneg (p.1 + p.2), sq_nonneg p.1, sq_nonneg p.2]
  · nlinarith [sq_nonneg (p.1 - p.2), sq_nonneg p.1, sq_nonneg p.2]

theorem tendsto_scaled_values_of_submodule_limit (hx : represents_ultralimit U x z) : Tendsto (fun i => isi_100 (x i)) 𝒰 (𝓝 (isi_100 z)) := by
  simpa only [pairing_self_eq_norm_sq, Real.sqrt_sq (matrix_norm_nonneg _)] using (hx.tendsto_bilinear_form_1 hx).sqrt

theorem tendsto_dist_lift (hx : represents_ultralimit U x z) (hy : represents_ultralimit U y w) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist z w)) := by
  simpa only [pairing_self_eq_norm_sq, ← dist_sq_eq_symm_integral, Real.sqrt_sq dist_nonneg] using
    (((hx.tendsto_bilinear_form_1 hx).add (hy.tendsto_bilinear_form_1 hy)).sub ((hx.tendsto_bilinear_form_1 hy).const_mul 2)).sqrt

theorem tendsto_projective_generators (hx : represents_ultralimit U x z) : Tendsto (fun i => (x i).mul_volume_ball_le_lintegral_of_circle_average) 𝒰 (𝓝 z.mul_volume_ball_le_lintegral_of_circle_average) :=
  hx.tendsto_filtration_integral continuous_id' (C := 1) fun a => by
    rw [← sq_abs a]; nlinarith [sq_nonneg (|a| - 1)]

theorem congr (hx : represents_ultralimit U x z) (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : represents_ultralimit U y z :=
  ⟨hx.small_range_measure_transfer.congr h, fun a => (hx.step a).trans <| iInf_congr fun b => iInf_congr fun _ =>
    U.cls_eq_of_eventually_eq (h.mono fun i hi => by rw [hi])⟩

theorem relation_of_same_cycle (hx : ultrafilter_family_condition 𝒰 x) (h : ∀ a, family_step U x a = z.step a) : represents_ultralimit U x z :=
  ⟨hx, fun a => by simp only [filtration_level_element, h, ← z.left]⟩

theorem indexed_presentation_of_dist_le (hx : represents_ultralimit U x z) (h : Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 0)) : represents_ultralimit U y z := by
  obtain ⟨w, hy⟩ := exists_ultralimit_representative U (x := y) <| ultrafilter_family_condition.limit_model_of_dist_div_tendsto_zero fun ε hε =>
    ⟨x, hx.small_range_measure_transfer, (h.eventually (ge_mem_nhds hε)).mono fun i hi => dist_comm (x i) _ ▸ hi⟩
  rwa [dist_eq_zero.1 (tendsto_nhds_unique (hx.tendsto_dist_lift hy) h)]

theorem algebraic_independent_of_adjoin_eq_top (U : CompleteValuedLattice.UltraproductQuotient 𝒰 L N) (S : ∀ i, L i) : represents_ultralimit U (fun i => algebraic_independent_of_adjoin_eq_top (S i)) (algebraic_independent_of_adjoin_eq_top (U.cls S)) := by
  refine relation_of_same_cycle (ultrafilter_family_condition.scale_radius_of_rounded_steps (R := 1) (.of_forall fun i => ⟨fun a ha => step_eq_top_of_nonpos _ (by linarith),
    fun a ha => step_eq_bot_of_one_lt _ ha⟩)) fun a => ?_
  simp only [family_step, single_step_apply]
  split_ifs
  exacts [U.class_top, rfl, U.closure_bot]

theorem const (U : CompleteValuedLattice.UltraproductQuotient 𝒰 L N) (c : ℝ) : represents_ultralimit U (fun _ => const c) (const c) := by
  refine relation_of_same_cycle (ultrafilter_family_condition.scale_radius_of_rounded_steps (R := |c|) (.of_forall fun i =>
    ⟨fun a ha => const_step_eq_top (ha.trans (neg_abs_le c)),
      fun a ha => const_step_eq_bot_of_lt ((le_abs_self c).trans_lt ha)⟩)) fun a => ?_
  simp only [family_step, const_step]
  split_ifs
  exacts [U.class_top, U.closure_bot]

theorem box (hx : represents_ultralimit U x z) (hy : represents_ultralimit U y w) : represents_ultralimit U (fun i => x i ⊞₂ y i) (z ⊞₂ w) := by
  obtain ⟨v, wed_100⟩ := exists_ultralimit_representative U (hx.small_range_measure_transfer.box hy.small_range_measure_transfer)
  have norm : isi_100 v ^ 2 = isi_100 (z ⊞₂ w) ^ 2 := by
    refine tendsto_nhds_unique (wed_100.tendsto_scaled_values_of_submodule_limit.pow 2) ?_
    simp only [norm_add_sq_1]
    exact ((hx.tendsto_scaled_values_of_submodule_limit.pow 2).add (hy.tendsto_scaled_values_of_submodule_limit.pow 2)).add ((hx.tendsto_bilinear_form_1 hy).const_mul 2)
  have prod : isi_100 v ^ 2 = matrix_family_bilinear_form v z + matrix_family_bilinear_form v w := by
    refine tendsto_nhds_unique (wed_100.tendsto_scaled_values_of_submodule_limit.pow 2) ?_
    simp only [norm_add_sq_eq_sum_pairings]
    exact (wed_100.tendsto_bilinear_form_1 hx).add (wed_100.tendsto_bilinear_form_1 hy)
  rwa [← add_of_eventual_residue_model ((sq_le_sq₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _)).1 norm.le) (norm.symm.trans prod).le]

theorem comp (hx : represents_ultralimit U x z) {φ : ℝ → ℝ} (h : ThresholdIndexedPath φ) (hc : Continuous φ) :
    represents_ultralimit U (fun i => (x i).comp φ h) (z.comp φ h) := by
  obtain ⟨v, wed_100⟩ := exists_ultralimit_representative U (hx.small_range_measure_transfer.comp h)
  obtain ⟨C, hC⟩ := h.finrank_span_aeval_le
  have lim := hx.tendsto_integral_along_ultrafilter wed_100 (f := fun p => (φ p.1 - p.2) ^ 2) (by fun_prop) (C := 4 * C ^ 2 + 2) fun p => by
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) (hC p.1) 2
    have h₂ : (1 + |p.1|) ^ 2 ≤ 2 * (1 + p.1 ^ 2) := by rw [← sq_abs p.1]; nlinarith [sq_nonneg (|p.1| - 1)]
    have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg C)
    rw [sq_abs, mul_pow] at h₁
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (φ p.1 + p.2), sq_nonneg p.1, mul_nonneg (sq_nonneg C) (sq_nonneg p.2)]
  simp only [← distance_sq_eq_integral_composed h, dist_self] at lim
  rwa [dist_eq_zero.1 ((sq_eq_sq₀ dist_nonneg le_rfl).1 (tendsto_nhds_unique lim tendsto_const_nhds))]

theorem prime_weight_bound_of_uniform_estimate (hx : represents_ultralimit U x z) (A : ℝ≥0) : represents_ultralimit U (fun i => (x i).prime_weight_bound_of_uniform_estimate A) (z.prime_weight_bound_of_uniform_estimate A) := by
  simpa only [prime_weight_eq_comp A (clamp_orbit A)] using hx.comp (clamp_orbit A) (by fun_prop)

theorem smul (hx : represents_ultralimit U x z) {t : I → ℝ≥0} {τ : ℝ≥0} (ht : Tendsto t 𝒰 (𝓝 τ)) :
    represents_ultralimit U (fun i => t i • x i) (τ • z) := by
  have fixed : represents_ultralimit U (fun i => τ • x i) (τ • z) := by
    simpa only [smul_eq_comp τ (weighted_norm_smul_2 τ)] using hx.comp (weighted_norm_smul_2 τ) (by fun_prop)
  refine fixed.indexed_presentation_of_dist_le ?_
  simpa only [MetricCone.measure_lower_bound, sub_self, abs_zero, zero_mul, isi_100] using
    ((NNReal.tendsto_coe.2 ht).const_sub (τ : ℝ)).abs.mul hx.tendsto_scaled_values_of_submodule_limit

theorem represents_ultralimit_scalar_action (hx : represents_ultralimit U x z) {c : I → ℝ} {γ : ℝ} (hc : Tendsto c 𝒰 (𝓝 γ)) :
    represents_ultralimit U (fun i => (x i).represents_ultralimit_scalar_action (c i)) (z.represents_ultralimit_scalar_action γ) := by
  have fixed : represents_ultralimit U (fun i => (x i).represents_ultralimit_scalar_action γ) (z.represents_ultralimit_scalar_action γ) := by
    simpa only [add_const_eq_scalar_action] using hx.box (const U γ)
  refine fixed.indexed_presentation_of_dist_le (squeeze_zero (fun _ => dist_nonneg) (fun i => dist_scalar_action_le _ _ _) ?_)
  simpa only [sub_self, abs_zero, zero_mul] using (hc.const_sub γ).abs.mul U.tendsto_scaled_residue_pairing.sqrt

theorem ultraproduct_order_hom_transfer {L' : I → Type u} [∀ i, CompleteValuedLattice (L' i)] {N' : Type u} [CompleteValuedLattice N'] (U' : CompleteValuedLattice.UltraproductQuotient 𝒰 L' N')
    (f : ∀ i, L i →o L' i) (wed_100 : ∀ i a, val (f i a) = val a) (ht : ∀ i, f i ⊤ = ⊤) (F : N →o N')
    (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤) (hF : ∀ a, F (U.cls a) = U'.cls fun i => f i (a i))
    (hx : represents_ultralimit U x z) : represents_ultralimit U' (fun i => ultraproduct_order_hom_transfer (f i) (wed_100 i) (ht i) (x i)) (ultraproduct_order_hom_transfer F hV hT z) := by
  refine ⟨hx.small_range_measure_transfer.ultrafilter_family_condition_congr (.of_forall fun i => filtration_map_level _ _ _ _), fun a => ?_⟩
  have dir : Directed (· ≥ ·) fun b : Iio a => family_step U x b :=
    Antitone.directed_ge fun _ _ h => family_step_antitone U x h
  rw [map_filtration_step, hx.step, filtration_level_element, filtration_level_element, iInf_subtype', iInf_subtype',
    CompleteValuedLattice.map_directed_infimum F.mono (C := 1) (fun a b _ => by rw [hV, hV, one_mul]) dir]
  exact iInf_congr fun b => hF _

theorem matrix_bound_of_split_map {L₀ : Type*} [CompleteValuedLattice L₀] (f : ∀ i, L₀ →o L i) (wed_100 : ∀ i a, val (f i a) = val a)
    (ht : ∀ i, f i ⊤ = ⊤) (F : L₀ →o N) (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤)
    (hF : ∀ a, F a = U.cls fun i => f i a) (z : Mri_100 L₀) :
    represents_ultralimit U (fun i => Mri_100.ultraproduct_order_hom_transfer (f i) (wed_100 i) (ht i) z) (Mri_100.ultraproduct_order_hom_transfer F hV hT z) :=
  relation_of_same_cycle (ultrafilter_family_condition.ultrafilter_condition_of_eventually_eq (.of_forall fun _ => filtration_map_level _ _ _ _)) fun _ => (hF _).symm

end represents_ultralimit
end Ari_102.ContinuousIntegration_3

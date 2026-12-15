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

theorem integral_first_marginal (x : Mri_100 L) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ a, f a ∂x.exists_computable_theta_level = ∫ p, f p.1 ∂theta_add_two_smul x x := by
  rw [← Mri_100.map_fst_joint_measure x x, integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]

theorem polynomial_backward_orbit_id : ThresholdIndexedPath id :=
  ⟨monotone_id, 1, fun a => by simp⟩

theorem weighted_norm_smul_2 (t : ℝ≥0) : ThresholdIndexedPath fun a => t * a :=
  ⟨fun _ _ h => mul_le_mul_of_nonneg_left h t.2, t, fun a => by
    rw [abs_mul, NNReal.abs_eq]
    gcongr
    linarith⟩

theorem clamp_orbit (A : ℝ≥0) : ThresholdIndexedPath fun a => max (-A) (min A a) :=
  ⟨fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h), A, fun a =>
    (abs_le.2 ⟨le_max_left _ _, max_le (by linarith [A.2]) (min_le_left _ _)⟩).trans
      (le_mul_of_one_le_right A.2 (by linarith [abs_nonneg a]))⟩

theorem distance_sq_eq_integral_composed {φ : ℝ → ℝ} (h : ThresholdIndexedPath φ) (x y : Mri_100 L) :
    dist (comp φ h x) y ^ 2 = ∫ p, (φ p.1 - p.2) ^ 2 ∂theta_add_two_smul x y := by
  have hφ : Measurable φ := h.mono.measurable
  have e := Mri_100.joint_measure_comp φ id h polynomial_backward_orbit_id x y
  simp only [Mri_100.comp_id_1, id_eq] at e
  rw [Mri_100.frame_dist_sq_eq_integral, e, integral_map (by fun_prop) (by fun_prop)]

theorem dist_scalar_action_le (x : Mri_100 L) (c d : ℝ) :
    dist (x.represents_ultralimit_scalar_action c) (x.represents_ultralimit_scalar_action d) ≤ |c - d| * √(paired_integrals_eq_diagonal L) := by
  refine Mri_100.dist_le_of_mutual_shift (abs_nonneg _) ?_ ?_ <;> intro a <;>
    simp only [Mri_100.shift_step] <;> apply x.anti <;>
    linarith [le_abs_self (c - d), neg_abs_le (c - d)]

theorem norm_add_sq_eq_sum_pairings (x y : Mri_100 L) : isi_100 (x ⊞₂ y) ^ 2 = matrix_family_bilinear_form (x ⊞₂ y) x + matrix_family_bilinear_form (x ⊞₂ y) y := by
  have h1 := dist_sq_eq_symm_integral x (x ⊞₂ y)
  have h2 := dist_sq_eq_symm_integral y (y ⊞₂ x)
  rw [dist_add_right_1] at h1 h2
  rw [binary_sum_comm] at h2
  linarith [matrix_family_pairing_comm (x ⊞₂ y) x, matrix_family_pairing_comm (x ⊞₂ y) y]
end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteValuedLattice (L i)] {N : Type u} [CompleteValuedLattice N]
  {U : CompleteValuedLattice.UltraproductQuotient 𝒰 L N} {x y : ∀ i, Mri_100 (L i)} {z w : Mri_100 N}

namespace represents_ultralimit

theorem tendsto_filtration_integral (hx : represents_ultralimit U x z) {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ a, |f a| ≤ C * (1 + a ^ 2)) :
    Tendsto (fun i => ∫ a, f a ∂(x i).exists_computable_theta_level) 𝒰 (𝓝 (∫ a, f a ∂z.exists_computable_theta_level)) := by
  simp only [integral_first_marginal _ hf]
  exact hx.tendsto_integral_along_ultrafilter hx (f := fun p => f p.1) (hf.comp continuous_fst) (C := C) fun p => by
    nlinarith [hC p.1, (abs_nonneg _).trans (hC 0), sq_nonneg p.2]

theorem tendsto_bilinear_form_1 (hx : represents_ultralimit U x z) (hy : represents_ultralimit U y w) :
    Tendsto (fun i => matrix_family_bilinear_form (x i) (y i)) 𝒰 (𝓝 (matrix_family_bilinear_form z w)) := by
  simp only [Mri_100.independent_sum_matrix_estimate]
  exact hx.tendsto_integral_along_ultrafilter hy (f := fun p => p.1 * p.2) (by fun_prop) (C := 1) fun p => by
    rw [abs_mul]; nlinarith [abs_mul_abs_self p.1, abs_mul_abs_self p.2, sq_nonneg (|p.1| - |p.2|)]

theorem tendsto_scaled_values_of_submodule_limit (hx : represents_ultralimit U x z) : Tendsto (fun i => isi_100 (x i)) 𝒰 (𝓝 (isi_100 z)) := by
  simpa only [pairing_self_eq_norm_sq, Real.sqrt_sq (matrix_norm_nonneg _)] using (hx.tendsto_bilinear_form_1 hx).sqrt

theorem tendsto_dist_lift (hx : represents_ultralimit U x z) (hy : represents_ultralimit U y w) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist z w)) := by
  simpa only [← dist_sq_eq_symm_integral, Real.sqrt_sq dist_nonneg] using (((hx.tendsto_scaled_values_of_submodule_limit.pow 2).add
    (hy.tendsto_scaled_values_of_submodule_limit.pow 2)).sub ((hx.tendsto_bilinear_form_1 hy).const_mul 2)).sqrt

theorem tendsto_projective_generators (hx : represents_ultralimit U x z) : Tendsto (fun i => (x i).mul_volume_ball_le_lintegral_of_circle_average) 𝒰 (𝓝 z.mul_volume_ball_le_lintegral_of_circle_average) := by
  simp only [Mri_100.mul_volume_ball_le_lintegral_of_circle_average]
  exact hx.tendsto_filtration_integral (f := fun a => a) continuous_id (C := 1) fun a => by
    nlinarith [abs_mul_abs_self a, sq_nonneg (|a| - 1)]

theorem congr (hx : represents_ultralimit U x z) (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : represents_ultralimit U y z := by
  have hc : family_step U x = family_step U y :=
    funext fun b => U.cls_eq_of_eventually_eq (h.mono fun i hi => congrArg (·.step b) hi)
  exact ⟨hx.small_range_measure_transfer.congr h, fun a => by rw [hx.step a, filtration_level_element, filtration_level_element, hc]⟩

theorem relation_of_same_cycle (hx : ultrafilter_family_condition 𝒰 x) (h : ∀ a, family_step U x a = z.step a) : represents_ultralimit U x z :=
  ⟨hx, fun a => by rw [z.left a, filtration_level_element]; simp only [h]⟩

theorem indexed_presentation_of_dist_le (hx : represents_ultralimit U x z) (h : Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 0)) :
    represents_ultralimit U y z := by
  have hy : ultrafilter_family_condition 𝒰 y := ultrafilter_family_condition.limit_model_of_dist_div_tendsto_zero fun ε hε =>
    ⟨x, hx.small_range_measure_transfer, (h.eventually (ge_mem_nhds hε)).mono fun i hi => by rwa [dist_comm]⟩
  obtain ⟨v, wed_100⟩ := exists_ultralimit_representative U hy
  have e : dist z v = 0 := tendsto_nhds_unique (hx.tendsto_dist_lift wed_100) h
  rwa [dist_eq_zero.1 e]

theorem algebraic_independent_of_adjoin_eq_top (U : CompleteValuedLattice.UltraproductQuotient 𝒰 L N) (S : ∀ i, L i) :
    represents_ultralimit U (fun i => algebraic_independent_of_adjoin_eq_top (S i)) (algebraic_independent_of_adjoin_eq_top (U.cls S)) := by
  refine relation_of_same_cycle (ultrafilter_family_condition.scale_radius_of_rounded_steps (R := 1) (.of_forall fun i => ?_)) fun a => ?_
  · refine filtered_submodule_coordinate_bound ?_ ?_ <;> intro a <;> simp only [Mri_100.const_step, Mri_100.single_step_apply] <;>
      split_ifs <;> simp <;> linarith
  simp only [family_step, Mri_100.single_step_apply]
  split_ifs <;> first | exact U.class_top | exact U.closure_bot | rfl

theorem const (U : CompleteValuedLattice.UltraproductQuotient 𝒰 L N) (c : ℝ) : represents_ultralimit U (fun _ => const c) (const c) := by
  refine relation_of_same_cycle (ultrafilter_family_condition.scale_radius_of_rounded_steps (R := |c|) (.of_forall fun i => ?_)) fun a => ?_
  · refine filtered_submodule_coordinate_bound ?_ ?_ <;> intro a <;> simp only [Mri_100.const_step] <;> split_ifs <;>
      simp <;> linarith [neg_abs_le c, le_abs_self c]
  simp only [family_step, Mri_100.const_step]
  split_ifs <;> first | exact U.class_top | exact U.closure_bot

theorem box (hx : represents_ultralimit U x z) (hy : represents_ultralimit U y w) : represents_ultralimit U (fun i => x i ⊞₂ y i) (z ⊞₂ w) := by
  obtain ⟨v, wed_100⟩ := exists_ultralimit_representative U (hx.small_range_measure_transfer.box hy.small_range_measure_transfer)
  have e1 : isi_100 v ^ 2 = isi_100 (z ⊞₂ w) ^ 2 := tendsto_nhds_unique (wed_100.tendsto_scaled_values_of_submodule_limit.pow 2) (by
    simpa only [norm_add_sq_1] using
      ((hx.tendsto_scaled_values_of_submodule_limit.pow 2).add (hy.tendsto_scaled_values_of_submodule_limit.pow 2)).add ((hx.tendsto_bilinear_form_1 hy).const_mul 2))
  have e2 : matrix_family_bilinear_form v z + matrix_family_bilinear_form v w = isi_100 v ^ 2 :=
    tendsto_nhds_unique ((wed_100.tendsto_bilinear_form_1 hx).add (wed_100.tendsto_bilinear_form_1 hy))
      (Tendsto.congr (fun i => norm_add_sq_eq_sum_pairings (x i) (y i)) (wed_100.tendsto_scaled_values_of_submodule_limit.pow 2))
  have hn := (pow_left_inj₀ (matrix_norm_nonneg v) (matrix_norm_nonneg _) two_ne_zero).1 e1
  exact (add_of_eventual_residue_model hn.le (e1.symm.trans e2.symm).le) ▸ wed_100

theorem comp (hx : represents_ultralimit U x z) {φ : ℝ → ℝ} (h : ThresholdIndexedPath φ) (hc : Continuous φ) :
    represents_ultralimit U (fun i => (x i).comp φ h) (z.comp φ h) := by
  obtain ⟨v, wed_100⟩ := exists_ultralimit_representative U (hx.small_range_measure_transfer.comp h)
  obtain ⟨K, hK⟩ := h.finrank_span_aeval_le
  have hb : ∀ p : ℝ × ℝ, |(φ p.1 - p.2) ^ 2| ≤ (4 * K ^ 2 + 2) * (1 + p.1 ^ 2 + p.2 ^ 2) :=
      fun p => by
    have := sq_le_sq' (abs_le.1 (hK p.1)).1 (abs_le.1 (hK p.1)).2
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (φ p.1 + p.2), mul_nonneg (sq_nonneg K) (sq_nonneg (|p.1| - 1)),
      abs_mul_abs_self p.1, mul_nonneg (sq_nonneg K) (sq_nonneg p.2), sq_nonneg p.1]
  have lim := hx.tendsto_integral_along_ultrafilter wed_100 (f := fun p => (φ p.1 - p.2) ^ 2) (by fun_prop) hb
  simp only [← distance_sq_eq_integral_composed h, dist_self] at lim
  have e : dist (z.comp φ h) v ^ 2 = 0 ^ 2 := tendsto_nhds_unique lim tendsto_const_nhds
  rwa [dist_eq_zero.1 ((pow_left_inj₀ dist_nonneg le_rfl two_ne_zero).1 e)]

theorem prime_weight_bound_of_uniform_estimate (hx : represents_ultralimit U x z) (A : ℝ≥0) : represents_ultralimit U (fun i => (x i).prime_weight_bound_of_uniform_estimate A) (z.prime_weight_bound_of_uniform_estimate A) := by
  simp only [Mri_100.prime_weight_eq_comp A (clamp_orbit A)]
  exact hx.comp (clamp_orbit A) (by fun_prop)

theorem smul (hx : represents_ultralimit U x z) {t : I → ℝ≥0} {τ : ℝ≥0} (ht : Tendsto t 𝒰 (𝓝 τ)) :
    represents_ultralimit U (fun i => t i • x i) (τ • z) := by
  have h1 : represents_ultralimit U (fun i => τ • x i) (τ • z) := by
    simp only [Mri_100.smul_eq_comp τ (weighted_norm_smul_2 τ)]
    exact hx.comp (weighted_norm_smul_2 τ) (by fun_prop)
  refine h1.indexed_presentation_of_dist_le ?_
  have e : ∀ i, dist (τ • x i) (t i • x i) = |(τ : ℝ) - t i| * isi_100 (x i) :=
    fun i => MetricCone.measure_lower_bound _ _ _
  simp only [e]
  simpa using
    ((tendsto_const_nhds (x := (τ : ℝ))).sub (NNReal.tendsto_coe.2 ht)).abs.mul hx.tendsto_scaled_values_of_submodule_limit

theorem represents_ultralimit_scalar_action (hx : represents_ultralimit U x z) {c : I → ℝ} {γ : ℝ} (hc : Tendsto c 𝒰 (𝓝 γ)) :
    represents_ultralimit U (fun i => (x i).represents_ultralimit_scalar_action (c i)) (z.represents_ultralimit_scalar_action γ) := by
  have h1 : represents_ultralimit U (fun i => (x i).represents_ultralimit_scalar_action γ) (z.represents_ultralimit_scalar_action γ) := by
    simpa only [Mri_100.add_const_eq_scalar_action] using hx.box (represents_ultralimit.const U γ)
  refine h1.indexed_presentation_of_dist_le
    (squeeze_zero (fun i => dist_nonneg) (fun i => dist_scalar_action_le (x i) γ (c i)) ?_)
  simpa using ((tendsto_const_nhds (x := γ)).sub hc).abs.mul U.tendsto_scaled_residue_pairing.sqrt

private theorem hei_100 {M : I → Type u} [∀ i, CompleteValuedLattice (M i)] {N' : Type u} [CompleteValuedLattice N']
    {U' : CompleteValuedLattice.UltraproductQuotient 𝒰 M N'} {x' : ∀ i, Mri_100 (M i)} {u v : Mri_100 N'} (wed_100 : represents_ultralimit U' x' v)
    (hm : Tendsto (fun i => (x' i).mul_volume_ball_le_lintegral_of_circle_average) 𝒰 (𝓝 u.mul_volume_ball_le_lintegral_of_circle_average)) (hle : ∀ a, u.step a ≤ v.step a) :
    represents_ultralimit U' x' u := by
  have h_loc_11455 := theta_level_eq_2 hle (tendsto_nhds_unique wed_100.tendsto_projective_generators hm).le
  exact Mri_100.ext (funext fun a => eq_of_le_of_not_lt (hle a) fun hlt =>
    (Con_101.strict hlt).ne (by rw [← Mri_100.measure_ici_eq_step, ← Mri_100.measure_ici_eq_step, h_loc_11455])) ▸ wed_100

theorem ultraproduct_order_hom_transfer {L' : I → Type u} [∀ i, CompleteValuedLattice (L' i)] {N' : Type u} [CompleteValuedLattice N']
    (U' : CompleteValuedLattice.UltraproductQuotient 𝒰 L' N')
    (f : ∀ i, L i →o L' i) (wed_100 : ∀ i a, val (f i a) = val a) (ht : ∀ i, f i ⊤ = ⊤) (F : N →o N')
    (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤) (hF : ∀ a, F (U.cls a) = U'.cls fun i => f i (a i))
    (hx : represents_ultralimit U x z) :
    represents_ultralimit U' (fun i => ultraproduct_order_hom_transfer (f i) (wed_100 i) (ht i) (x i)) (ultraproduct_order_hom_transfer F hV hT z) := by
  obtain ⟨v, h_ne_zero_17⟩ :=
    exists_ultralimit_representative U' (hx.small_range_measure_transfer.ultrafilter_family_condition_congr (Eventually.of_forall fun i => Mri_100.filtration_map_level _ _ _ _))
  refine h_ne_zero_17.hei_100 (by simpa only [Mri_100.map_filtration_value] using hx.tendsto_projective_generators) fun a => ?_
  rw [Mri_100.map_filtration_step, h_ne_zero_17.step a, hx.step a, filtration_level_element]
  exact le_iInf₂ fun b hb => (F.monotone (filtration_level_le_step U x hb)).trans_eq (hF _)

theorem matrix_bound_of_split_map {L₀ : Type*} [CompleteValuedLattice L₀] (f : ∀ i, L₀ →o L i) (wed_100 : ∀ i a, val (f i a) = val a)
    (ht : ∀ i, f i ⊤ = ⊤) (F : L₀ →o N) (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤)
    (hF : ∀ a, F a = U.cls fun i => f i a) (z : Mri_100 L₀) :
    represents_ultralimit U (fun i => Mri_100.ultraproduct_order_hom_transfer (f i) (wed_100 i) (ht i) z) (Mri_100.ultraproduct_order_hom_transfer F hV hT z) := by
  obtain ⟨v, h_ne_zero_17⟩ := exists_ultralimit_representative U (ultrafilter_family_condition.ultrafilter_condition_of_eventually_eq (μ := z.exists_computable_theta_level)
    (Eventually.of_forall fun i => Mri_100.filtration_map_level (f i) (wed_100 i) (ht i) z))
  refine h_ne_zero_17.hei_100 (by simp only [Mri_100.map_filtration_value]; exact tendsto_const_nhds) fun a => ?_
  rw [Mri_100.map_filtration_step, h_ne_zero_17.step a, filtration_level_element]
  exact le_iInf₂ fun b hb => (F.monotone (z.anti (le_of_lt hb))).trans_eq (hF _)

end represents_ultralimit
end Ari_102.ContinuousIntegration_3

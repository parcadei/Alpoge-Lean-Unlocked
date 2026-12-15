module

public import P.InfStepLeSumStep_M77897
public import P.BoundedFiltration_M26432
public import P.IntegrableStepSubIndicator_M80717

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
namespace Mri_100
open MetricCone Con_101
variable {L : Type*} [CompleteValuedLattice L] {x x' n n' y : Mri_100 L} {S T : L}

private theorem controlled_product_eq_rel_add (a b : L) : is_term_conditional_prod a b = rel a b + rel b a := by
  have := Con_101.sym_101 a b
  simp only [Con_101.is_term_conditional_prod, Con_101.rel, inf_comm b a]; linarith

theorem compatible_ring_filtrations.weighted_matrix_conditions_1 (hx : compatible_ring_filtrations x x') (hn : compatible_ring_filtrations n n') (h : weighted_witt_matrix_condition n n' x) (h' : weighted_witt_matrix_condition n n' x') :
    weighted_witt_matrix_condition x x' n ∧ weighted_witt_matrix_condition x x' n' := by
  constructor <;> refine (hx.filtration_split_iff _).2 ?_ <;> linarith [(hn.filtration_split_iff x).1 h,
    (hn.filtration_split_iff x').1 h', hx.bilinear_le_adjoint_transform n, hx.bilinear_le_adjoint_transform n', matrix_family_pairing_comm x n, matrix_family_pairing_comm x n', matrix_family_pairing_comm x' n,
    matrix_family_pairing_comm x' n']

theorem compatible_ring_filtrations.filtration_compatible_sup_inf (h : compatible_ring_filtrations x x') (hS : filtration_pair_compatible_1 x x' S) (hT : filtration_pair_compatible_1 x x' T) :
    filtration_pair_compatible_1 x x' (S ⊔ T) ∧ filtration_pair_compatible_1 x x' (S ⊓ T) :=
  ⟨h.compatible_pair_lattice_closure.2.2.1 hS hT, h.compatible_pair_lattice_closure.2.2.2.1 hS hT⟩

theorem filtration_pair_compatible_bot (x x' : Mri_100 L) : filtration_pair_compatible_1 x x' ⊥ := by
  simp [filtration_pair_compatible_1, residual_bot]

theorem compatible_ring_filtrations.projection_action_add_1 (h : compatible_ring_filtrations x x') : x.mul_volume_ball_le_lintegral_of_circle_average + x'.mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  rw [h.mul_volume_ball_le_lintegral_of_circle_average]; ring

theorem compatible_ring_filtrations.filtration_pair_compatible_top (h : compatible_ring_filtrations x x') : filtration_pair_compatible_1 x x' ⊤ := h.compatible_pair_lattice_closure.2.1

theorem compatible_ring_filtrations.filtration_pair_compatible_finset_sup (h : compatible_ring_filtrations x x') {J : Type*} (s : Finset J) {A : J → L}
    (hA : ∀ j ∈ s, filtration_pair_compatible_1 x x' (A j)) : filtration_pair_compatible_1 x x' (s.sup A) :=
  Finset.sup_induction (filtration_pair_compatible_bot x x')
    (fun _ ha _ hb => h.compatible_pair_lattice_closure.2.2.1 ha hb) hA

theorem filtration_pair_compatible_1.smul (h : filtration_pair_compatible_1 x x' S) (c : ℝ≥0) : filtration_pair_compatible_1 (c • x) (c • x') S := by
  simp_all [filtration_pair_compatible_1, matrix_family_bilinear_form_smul_right, ← mul_add]

theorem compatible_ring_filtrations.eq_of_compatible_weighted_pair (h : compatible_ring_filtrations x x') (h' : compatible_ring_filtrations x y) (hy : weighted_witt_matrix_condition x x' y) : y = x' :=
  h.presentation_support_restriction hy h.weighted_matrix_self
    ((h'.symm : y ⊞₂ x = 0).trans (Eq.symm h.symm))

theorem compatible_ring_filtrations.step_inf_eq_bot_of_positive_sum (h : compatible_ring_filtrations x x') {a b : ℝ} (hab : 0 < a + b) : x.step a ⊓ x'.step b = ⊥ := by
  refine disjoint_iff.1 ((h.is_compl_step_of_compatible a).disjoint.mono_right ?_)
  exact le_biSup _ (mem_Ioi.2 (by linarith))

theorem compatible_pair_of_norm_add (h : ∀ a b, 0 < a + b → x.step a ⊓ x'.step b = ⊥)
    (hm : 0 ≤ x.mul_volume_ball_le_lintegral_of_circle_average + x'.mul_volume_ball_le_lintegral_of_circle_average) : compatible_ring_filtrations x x' := by
  refine sum_eq_of_projection_add (fun a b => ?_) (by rwa [projection_eq_zero_of_galois])
  rw [zero_step]; split_ifs with hab
  exacts [le_top, (h a b (not_le.1 hab)).le]

theorem compatible_ring_filtrations.represents_ultralimit_scalar_action (h : compatible_ring_filtrations x x') (c : ℝ) : compatible_ring_filtrations (x.represents_ultralimit_scalar_action c) (x'.represents_ultralimit_scalar_action (-c)) := by
  refine compatible_pair_of_norm_add (fun a b hab => ?_) ?_
  · simp only [shift_step, sub_neg_eq_add]; exact h.step_inf_eq_bot_of_positive_sum (by linarith)
  · rw [first_moment_translate, first_moment_translate]; linarith [h.projection_action_add_1]

theorem compatible_ring_filtrations.galois_family_estimate (hx : compatible_ring_filtrations x x') (hn : compatible_ring_filtrations n n') (h : weighted_witt_matrix_condition n n' x') (h' : weighted_witt_matrix_condition x x' n) :
    dist x' n' = dist x n := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq_symm_integral x' n', dist_sq_eq_symm_integral x n, (norm_pairing_dist_of_sum_eq_zero hx).1,
    (norm_pairing_dist_of_sum_eq_zero hn).1]
  linarith [(hn.filtration_split_iff x').1 h, (hx.filtration_split_iff n).1 h', matrix_family_pairing_comm x' n, matrix_family_pairing_comm n x]

theorem prime_weight_mul_1 {c : ℝ≥0} (hc : c ≠ 0) (A : ℝ≥0) (x : Mri_100 L) :
    (c • x).prime_weight_bound_of_uniform_estimate (c * A) = c • x.prime_weight_bound_of_uniform_estimate A := by
  refine Mri_100.ext (funext fun a => ?_)
  simp only [truncated_filtration_step, smul_step_bounds hc, NNReal.coe_mul, div_le_iff₀ (NNReal.coe_pos.2 hc.bot_lt),
    neg_mul, mul_comm (A : ℝ)]

private theorem controlled_product_eq_integral (x y : Mri_100 L) :
    ∫ p, |p.1 - p.2| ∂theta_add_two_smul x y = ∫ a, is_term_conditional_prod (x.step a) (y.step a) := by
  have hyx := integral_positive_gap_eq_step_integral y x
  rw [joint_measure_swap x y, integral_map measurable_swap.aemeasurable (by fun_prop)] at hyx
  simp only [← max_zero_add_max_neg_zero_eq_abs_self, neg_sub, controlled_product_eq_rel_add]
  rw [integral_add (integrable_rel_step x y) (integrable_rel_step y x), ← integral_positive_gap_eq_step_integral,
    ← hyx]
  exact integral_add ((integrable_fst_joint_measure x y).sub (integrable_snd_1 x y)).pos_part
    ((integrable_snd_1 x y).sub (integrable_fst_joint_measure x y)).pos_part

theorem distance_bound_of_step_error {R η : ℝ} (hR : 0 ≤ R) (hx : BoundedFiltration x R) (hy : BoundedFiltration y R)
    (h : ∀ a, is_term_conditional_prod (x.step a) (y.step a) ≤ η) : dist x y ≤ 2 * R * √η := by
  have hη : 0 ≤ η := (controlled_product_nonneg_1 _ _).trans (h 0)
  have exists_normalized_moment_derivative : ∀ a, a ∉ Ioc (-R) R → is_term_conditional_prod (x.step a) (y.step a) = 0 := fun a ha => by
    rw [mem_Ioc, not_and_or, not_lt, not_le] at ha
    rcases ha with h | h
    · simp [hx.low a h, hy.low a h, Con_101.is_term_conditional_prod]
    · simp [hx.high a h, hy.high a h, Con_101.is_term_conditional_prod]
  have hI : ∫ a, is_term_conditional_prod (x.step a) (y.step a) ≤ 2 * R * η := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero exists_normalized_moment_derivative]
    refine (Real.le_norm_self _).trans
      ((norm_setIntegral_le_of_norm_le_const (C := η) measure_Ioc_lt_top fun a _ => ?_).trans_eq ?_)
    · exact (Real.norm_of_nonneg (controlled_product_nonneg_1 _ _)).trans_le (h a)
    · rw [Real.volume_real_Ioc_of_le (by linarith)]; ring
  have hsq := controlled_product_eq_integral x y ▸ (second_moment_sub_le_integral_dist hx hy).1
  rw [← sq_le_sq₀ dist_nonneg (by positivity), mul_pow, Real.sq_sqrt hη]; nlinarith

theorem dist_le_truncation_errors {η : ℝ} (h : ∀ a, is_term_conditional_prod (x.step a) (y.step a) ≤ η) (A : ℝ≥0) :
    dist x y ≤ dist x (x.prime_weight_bound_of_uniform_estimate A) + dist y (y.prime_weight_bound_of_uniform_estimate A) + 2 * A * √η := by
  have hc : dist (x.prime_weight_bound_of_uniform_estimate A) (y.prime_weight_bound_of_uniform_estimate A) ≤ 2 * A * √η := by
    refine distance_bound_of_step_error A.2 (bounded_filtration_truncate x A) (bounded_filtration_truncate y A) (fun a => ?_)
    rw [truncated_filtration_step, truncated_filtration_step]
    split_ifs <;> first | exact h a | simpa [Con_101.is_term_conditional_prod] using (controlled_product_nonneg_1 _ _).trans (h 0)
  linarith [dist_triangle4 x (x.prime_weight_bound_of_uniform_estimate A) (y.prime_weight_bound_of_uniform_estimate A) y, dist_comm (y.prime_weight_bound_of_uniform_estimate A) y]

theorem distance_to_transform_independent_of_base {L' : Type*} [CompleteValuedLattice L'] {y : Mri_100 L'} (h : x.exists_computable_theta_level = y.exists_computable_theta_level) (A : ℝ≥0) :
    dist x (x.prime_weight_bound_of_uniform_estimate A) = dist y (y.prime_weight_bound_of_uniform_estimate A) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_truncate_sq, dist_truncate_sq, h]

private theorem continuous_pairing_left (w : Mri_100 L) : Continuous fun z : Mri_100 L => matrix_family_bilinear_form z w := by
  simp only [MetricCone.matrix_family_bilinear_form, MetricCone.isi_100]
  fun_prop

private theorem eq_zero_of_ae_zero_left_limit {g : ℝ → ℝ} (ae : g =ᵐ[volume] 0) {a : ℝ}
    (hg : Tendsto g (𝓝[<] a) (𝓝 (g a))) : g a = 0 := by
  by_contra eva_108
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (hg.eventually_ne eva_108)
  have h0 : volume (Ioo l a) = 0 := measure_mono_null hsub (ae_iff.1 ae)
  simp at h0; linarith [mem_Iio.1 hl]

section Map
variable {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (wed_100 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

theorem pullback_preserves_step_pairing {V : Mri_100 L}
    (h : matrix_family_bilinear_form (ultraproduct_order_hom_transfer f wed_100 ht V) (ultraproduct_order_hom_transfer f wed_100 ht y) ≤ matrix_family_bilinear_form V y) (a : ℝ) :
    matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (f (V.step a))) (ultraproduct_order_hom_transfer f wed_100 ht y) = matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (V.step a)) y := by
  set g : ℝ → ℝ := fun b => matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (f (V.step b))) (ultraproduct_order_hom_transfer f wed_100 ht y) - matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (V.step b)) y
  have symmetric_shear_conjugation : ∀ b, 0 ≤ g b := fun b =>
    sub_nonneg.2 (by simpa [residual_map_apply] using (pairing_le_and_norm_eq f wed_100 ht (algebraic_independent_of_adjoin_eq_top (V.step b)) y).1)
  have hA := integrable_centered_weighted_tail (ultraproduct_order_hom_transfer f wed_100 ht V) (ultraproduct_order_hom_transfer f wed_100 ht y)
  have hB := integrable_centered_weighted_tail V y
  have equivariant_projection_property : Integrable g :=
    (hA.sub hB).congr (ae_of_all _ fun b => by simp [g, map_filtration_step, map_filtration_value])
  have h_loc_3088 : g =ᵐ[volume] 0 := by
    refine (integral_eq_zero_iff_of_nonneg symmetric_shear_conjugation equivariant_projection_property).1 (le_antisymm ?_ (integral_nonneg symmetric_shear_conjugation))
    have := sub_nonpos.2 h
    rw [integrable_and_pairing_eq_integral (ultraproduct_order_hom_transfer f wed_100 ht V), integrable_and_pairing_eq_integral V y, ← integral_sub hA hB] at this
    simpa [g, map_filtration_step, map_filtration_value] using this
  have gc : Tendsto g (𝓝[<] a) (𝓝 (g a)) := by
    simpa only [Function.comp_def, map_filtration_step, g] using
      (((continuous_pairing_left _).tendsto _).comp (tendsto_step_left (ultraproduct_order_hom_transfer f wed_100 ht V) a)).sub
        (((continuous_pairing_left y).tendsto _).comp (tendsto_step_left V a))
  exact sub_eq_zero.1 (eq_zero_of_ae_zero_left_limit h_loc_3088 gc)

theorem ultraproduct_preserves_pairing {V : Mri_100 L}
    (h : matrix_family_bilinear_form (ultraproduct_order_hom_transfer f wed_100 ht V) (ultraproduct_order_hom_transfer f wed_100 ht y) ≤ matrix_family_bilinear_form V y)
    (hx : ∀ a, x.step a = ⊤ ∨ x.step a = ⊥ ∨ ∃ b, x.step a = V.step b) :
    matrix_family_bilinear_form (ultraproduct_order_hom_transfer f wed_100 ht x) (ultraproduct_order_hom_transfer f wed_100 ht y) = matrix_family_bilinear_form x y := by
  rw [integrable_and_pairing_eq_integral (ultraproduct_order_hom_transfer f wed_100 ht x), integrable_and_pairing_eq_integral x y]
  simp only [map_filtration_step, map_filtration_value]
  congr 1; funext a; congr 1
  rcases hx a with e | e | ⟨b, e⟩
  · simp [e, ht, pairing_top_eq, map_filtration_value]
  · simp [e, map_bot_eq_bot f wed_100, residual_bot]
  · rw [e]; exact pullback_preserves_step_pairing f wed_100 ht h b
end Map

end Mri_100
end Ari_102

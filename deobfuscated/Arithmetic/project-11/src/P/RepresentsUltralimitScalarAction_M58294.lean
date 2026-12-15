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

theorem compatible_ring_filtrations.weighted_matrix_conditions_1 (hx : compatible_ring_filtrations x x') (hn : compatible_ring_filtrations n n') (h : weighted_witt_matrix_condition n n' x) (h' : weighted_witt_matrix_condition n n' x') :
    weighted_witt_matrix_condition x x' n ∧ weighted_witt_matrix_condition x x' n' := by
  rw [hn.filtration_split_iff, matrix_family_pairing_comm x, matrix_family_pairing_comm x] at h
  rw [hn.filtration_split_iff, matrix_family_pairing_comm x', matrix_family_pairing_comm x'] at h'
  rw [hx.filtration_split_iff, hx.filtration_split_iff]
  constructor <;> linarith [hx.bilinear_le_adjoint_transform n, hx.bilinear_le_adjoint_transform n']

theorem compatible_ring_filtrations.filtration_compatible_sup_inf (h : compatible_ring_filtrations x x') (hS : filtration_pair_compatible_1 x x' S) (hT : filtration_pair_compatible_1 x x' T) :
    filtration_pair_compatible_1 x x' (S ⊔ T) ∧ filtration_pair_compatible_1 x x' (S ⊓ T) := by
  unfold filtration_pair_compatible_1 at *
  constructor <;> linarith [h.bilinear_le_adjoint_transform (algebraic_independent_of_adjoin_eq_top (S ⊔ T)), h.bilinear_le_adjoint_transform (algebraic_independent_of_adjoin_eq_top (S ⊓ T)), pairing_sup_inf_relation x S T,
    pairing_sup_inf_relation x' S T]

theorem filtration_pair_compatible_bot (x x' : Mri_100 L) : filtration_pair_compatible_1 x x' ⊥ := by simp [filtration_pair_compatible_1, residual_bot]

theorem compatible_ring_filtrations.projection_action_add_1 (h : compatible_ring_filtrations x x') : x.mul_volume_ball_le_lintegral_of_circle_average + x'.mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [← filtration_sum_projection, h, projection_eq_zero_of_galois]

theorem compatible_ring_filtrations.filtration_pair_compatible_top (h : compatible_ring_filtrations x x') : filtration_pair_compatible_1 x x' ⊤ := by
  simpa [filtration_pair_compatible_1, residual_top, bilinear_form_const_left] using h.projection_action_add_1

theorem compatible_ring_filtrations.filtration_pair_compatible_finset_sup (h : compatible_ring_filtrations x x') {J : Type*} (s : Finset J) {A : J → L}
    (hA : ∀ j ∈ s, filtration_pair_compatible_1 x x' (A j)) : filtration_pair_compatible_1 x x' (s.sup A) :=
  Finset.sup_induction (filtration_pair_compatible_bot x x') (fun _ a _ b => (h.filtration_compatible_sup_inf a b).1) hA

theorem filtration_pair_compatible_1.smul (h : filtration_pair_compatible_1 x x' S) (c : ℝ≥0) : filtration_pair_compatible_1 (c • x) (c • x') S := by
  rw [filtration_pair_compatible_1, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, ← mul_add, h, mul_zero]

theorem compatible_ring_filtrations.eq_of_compatible_weighted_pair (h : compatible_ring_filtrations x x') (h' : compatible_ring_filtrations x y) (hy : weighted_witt_matrix_condition x x' y) : y = x' :=
  h.presentation_support_restriction hy h.weighted_matrix_self (Eq.trans h'.symm (Eq.symm h.symm))

theorem compatible_ring_filtrations.step_inf_eq_bot_of_positive_sum (h : compatible_ring_filtrations x x') {a b : ℝ} (hab : 0 < a + b) : x.step a ⊓ x'.step b = ⊥ := by
  have := inf_step_le_sum_step_1 x x' a b
  rwa [h, zero_eq_mk_zero, const_step_eq_bot_of_lt hab, le_bot_iff] at this

theorem compatible_pair_of_norm_add (h : ∀ a b, 0 < a + b → x.step a ⊓ x'.step b = ⊥) (hm : 0 ≤ x.mul_volume_ball_le_lintegral_of_circle_average + x'.mul_volume_ball_le_lintegral_of_circle_average) : compatible_ring_filtrations x x' := by
  refine sum_eq_of_projection_add (fun a b => ?_) (by rwa [projection_eq_zero_of_galois])
  rcases le_or_gt (a + b) 0 with hab | hab
  · rw [zero_eq_mk_zero, const_step_eq_top hab]; exact le_top
  · rw [h a b hab]; exact bot_le

theorem compatible_ring_filtrations.represents_ultralimit_scalar_action (h : compatible_ring_filtrations x x') (c : ℝ) : compatible_ring_filtrations (x.represents_ultralimit_scalar_action c) (x'.represents_ultralimit_scalar_action (-c)) :=
  compatible_pair_of_norm_add (fun a b hab => h.step_inf_eq_bot_of_positive_sum (by linarith))
    (by rw [first_moment_translate, first_moment_translate]; linarith [h.projection_action_add_1])

theorem compatible_ring_filtrations.galois_family_estimate (hx : compatible_ring_filtrations x x') (hn : compatible_ring_filtrations n n') (h : weighted_witt_matrix_condition n n' x') (h' : weighted_witt_matrix_condition x x' n) :
    dist x' n' = dist x n := by
  rw [hn.filtration_split_iff] at h
  rw [hx.filtration_split_iff, matrix_family_pairing_comm n, matrix_family_pairing_comm n] at h'
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq_symm_integral, dist_sq_eq_symm_integral, (norm_pairing_dist_of_sum_eq_zero hx).1, (norm_pairing_dist_of_sum_eq_zero hn).1]
  linarith

theorem prime_weight_mul_1 {c : ℝ≥0} (hc : c ≠ 0) (A : ℝ≥0) (x : Mri_100 L) : (c • x).prime_weight_bound_of_uniform_estimate (c * A) = c • x.prime_weight_bound_of_uniform_estimate A := by
  have hc' : (0 : ℝ) < c := by positivity
  ext a
  rw [truncated_filtration_step, smul_step_bounds hc, smul_step_bounds hc, truncated_filtration_step]
  refine if_congr ?_ rfl (if_congr ?_ rfl rfl) <;> rw [div_le_iff₀' hc', NNReal.coe_mul]
  rw [mul_neg]

theorem distance_bound_of_step_error {R η : ℝ} (hR : 0 ≤ R) (hx : BoundedFiltration x R) (hy : BoundedFiltration y R)
    (h : ∀ a, is_term_conditional_prod (x.step a) (y.step a) ≤ η) : dist x y ≤ 2 * R * √η := by
  have hη : 0 ≤ η := (controlled_product_nonneg_1 _ _).trans (h 0)
  have int : Integrable (fun p : ℝ × ℝ => p.1 - p.2) (theta_add_two_smul x y) := (integrable_fst_joint_measure x y).sub (integrable_snd_1 x y)
  have is_integral_of_jet_coordinates : Integrable (fun p : ℝ × ℝ => p.2 - p.1) (theta_add_two_smul x y) := (integrable_snd_1 x y).sub (integrable_fst_joint_measure x y)
  have swap : ∫ p, max (p.2 - p.1) 0 ∂theta_add_two_smul x y = ∫ a, rel (y.step a) (x.step a) := by
    rw [← integral_positive_gap_eq_step_integral, joint_measure_swap x y, integral_map measurable_swap.aemeasurable (by fun_prop)]
    rfl
  have abs : ∫ p, |p.1 - p.2| ∂theta_add_two_smul x y = ∫ a, is_term_conditional_prod (x.step a) (y.step a) := by
    simp only [derivation_correction_formula]
    rw [integral_add (integrable_rel_step x y) (integrable_rel_step y x), ← swap, ← integral_positive_gap_eq_step_integral,
      ← integral_add int.pos_part is_integral_of_jet_coordinates.pos_part]
    congr 1
    ext p
    rw [← neg_sub p.1 p.2, max_zero_add_max_neg_zero_eq_abs_self]
  have bound : ∫ a, is_term_conditional_prod (x.step a) (y.step a) ≤ 2 * R * η := by
    have e : ∫ a, (Ioc (-R) R).indicator (fun _ => η) a = 2 * R * η := by
      rw [integral_indicator measurableSet_Ioc, setIntegral_const, Real.volume_real_Ioc_of_le (by linarith),
        smul_eq_mul]
      ring
    rw [← e]
    refine integral_mono_of_nonneg (ae_of_all _ fun a => controlled_product_nonneg_1 _ _)
      ((integrable_indicator_iff measurableSet_Ioc).2 (by simp)) (ae_of_all _ fun a => ?_)
    by_cases ha : a ∈ Ioc (-R) R
    · simpa only [indicator_of_mem ha] using h a
    · simp only [indicator_of_notMem ha]
      rcases not_and_or.1 ha with l | l
      · rw [hx.low a (not_lt.1 l), hy.low a (not_lt.1 l), controlled_product_self]
      · rw [hx.high a (not_le.1 l), hy.high a (not_le.1 l), controlled_product_self]
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ((second_moment_sub_le_integral_dist hx hy).1.trans ?_)
  rw [abs, mul_pow, Real.sq_sqrt hη, sq, mul_assoc (2 * R)]
  exact mul_le_mul_of_nonneg_left bound (by positivity)

theorem dist_le_truncation_errors {η : ℝ} (h : ∀ a, is_term_conditional_prod (x.step a) (y.step a) ≤ η) (A : ℝ≥0) :
    dist x y ≤ dist x (x.prime_weight_bound_of_uniform_estimate A) + dist y (y.prime_weight_bound_of_uniform_estimate A) + 2 * A * √η := by
  have mab_100 : dist (x.prime_weight_bound_of_uniform_estimate A) (y.prime_weight_bound_of_uniform_estimate A) ≤ 2 * A * √η :=
    distance_bound_of_step_error A.2 (bounded_filtration_truncate x A) (bounded_filtration_truncate y A) fun a => by
      rw [truncated_filtration_step, truncated_filtration_step]
      split_ifs
      exacts [(controlled_product_self _).trans_le ((controlled_product_nonneg_1 _ _).trans (h a)), h a,
        (controlled_product_self _).trans_le ((controlled_product_nonneg_1 _ _).trans (h a))]
  linarith [dist_triangle4 x (x.prime_weight_bound_of_uniform_estimate A) (y.prime_weight_bound_of_uniform_estimate A) y, dist_comm y (y.prime_weight_bound_of_uniform_estimate A)]

theorem distance_to_transform_independent_of_base {L' : Type*} [CompleteValuedLattice L'] {y : Mri_100 L'} (h : x.exists_computable_theta_level = y.exists_computable_theta_level) (A : ℝ≥0) :
    dist x (x.prime_weight_bound_of_uniform_estimate A) = dist y (y.prime_weight_bound_of_uniform_estimate A) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_truncate_sq, dist_truncate_sq, h]

section Map
variable {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (wed_100 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

theorem pullback_preserves_step_pairing {V : Mri_100 L} (h : matrix_family_bilinear_form (ultraproduct_order_hom_transfer f wed_100 ht V) (ultraproduct_order_hom_transfer f wed_100 ht y) ≤ matrix_family_bilinear_form V y) (a : ℝ) :
    matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (f (V.step a))) (ultraproduct_order_hom_transfer f wed_100 ht y) = matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (V.step a)) y := by
  rw [← map_filtration_step f wed_100 ht, transition_eq_integral_threshold, transition_eq_integral_threshold, transfer_map_add f wed_100 ht h]

theorem ultraproduct_preserves_pairing {V : Mri_100 L} (h : matrix_family_bilinear_form (ultraproduct_order_hom_transfer f wed_100 ht V) (ultraproduct_order_hom_transfer f wed_100 ht y) ≤ matrix_family_bilinear_form V y)
    (hx : ∀ a, x.step a = ⊤ ∨ x.step a = ⊥ ∨ ∃ b, x.step a = V.step b) :
    matrix_family_bilinear_form (ultraproduct_order_hom_transfer f wed_100 ht x) (ultraproduct_order_hom_transfer f wed_100 ht y) = matrix_family_bilinear_form x y := by
  rw [integrable_and_pairing_eq_integral, integrable_and_pairing_eq_integral x y, map_filtration_value]
  congr 1
  ext a
  congr 1
  rcases hx a with e | e | ⟨b, e⟩ <;> rw [map_filtration_step, e]
  · rw [ht, residual_top, residual_top, bilinear_form_const_left, bilinear_form_const_left, map_filtration_value]
  · rw [map_bot_eq_bot f wed_100, residual_bot, residual_bot, bilinear_form_zero_left, bilinear_form_zero_left]
  · exact pullback_preserves_step_pairing f wed_100 ht h b
end Map

end Mri_100
end Ari_102

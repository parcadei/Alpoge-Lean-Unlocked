module

public import P.PairingSupInfRelation_M81167

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.Mri_100.IntegrableFunctions_2
open MetricCone
variable {L : Type*} [CompleteValuedLattice L]

section h_arg_8252
variable {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (wed_100 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

include wed_100 in
private theorem val_inf_le_add_of_compl (S T : L) : val (S ⊓ T) ≤ val (f S ⊓ f T) :=
  (wed_100 _).ge.trans (val_mono (f.mono.map_inf_le S T))

include wed_100 in
private theorem normalized_intersection_le_map (S : L) (y : Mri_100 L) (b : ℝ) : val (S ⊓ y.step b) - (if b ≤ 0 then val S else 0) ≤
    val (f S ⊓ f (y.step b)) - if b ≤ 0 then val (f S) else 0 := by
  rw [wed_100 S]
  exact sub_le_sub_right (val_inf_le_add_of_compl f wed_100 _ _) _

private theorem bilinear_form_le_transfer (S : L) (y : Mri_100 L) : matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) y ≤ matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (f S)) (ultraproduct_order_hom_transfer f wed_100 ht y) := by
  rw [step_pairing_eq_integral, step_pairing_eq_integral]
  exact integral_mono (integrable_meet_step_sub _ _) (integrable_meet_step_sub _ _) (normalized_intersection_le_map f wed_100 S y)

private theorem transfer_projection_eq (x y : Mri_100 L) (a : ℝ) : matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step a)) y - (if a ≤ 0 then y.mul_volume_ball_le_lintegral_of_circle_average else 0) ≤
    matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (f (x.step a))) (ultraproduct_order_hom_transfer f wed_100 ht y) - if a ≤ 0 then (ultraproduct_order_hom_transfer f wed_100 ht y).mul_volume_ball_le_lintegral_of_circle_average else 0 := by
  rw [map_filtration_value]
  exact sub_le_sub_right (bilinear_form_le_transfer f wed_100 ht _ y) _

theorem pairing_le_and_norm_eq (x y : Mri_100 L) :
    matrix_family_bilinear_form x y ≤ matrix_family_bilinear_form (ultraproduct_order_hom_transfer f wed_100 ht x) (ultraproduct_order_hom_transfer f wed_100 ht y) ∧ isi_100 (ultraproduct_order_hom_transfer f wed_100 ht x) = isi_100 x := by
  refine ⟨?_, (sq_eq_sq₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _)).1 (by rw [norm_sq_eq_integral_sq, norm_sq_eq_integral_sq, filtration_map_level])⟩
  rw [integrable_and_pairing_eq_integral, integrable_and_pairing_eq_integral]
  exact integral_mono (integrable_centered_weighted_tail _ _) (integrable_centered_weighted_tail _ _) (transfer_projection_eq f wed_100 ht x y)

private theorem val_inf_step_map {S : L} {y : Mri_100 L} (h : matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (f S)) (ultraproduct_order_hom_transfer f wed_100 ht y) ≤ matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) y) (b : ℝ) :
    val (S ⊓ y.step b) = val (f S ⊓ f (y.step b)) := by
  rw [step_pairing_eq_integral, step_pairing_eq_integral] at h
  have ae := ae_eq_of_integral_le (integrable_meet_step_sub S y) (integrable_meet_step_sub (f S) (ultraproduct_order_hom_transfer f wed_100 ht y))
    (.of_forall (normalized_intersection_le_map f wed_100 S y)) h
  refine eq_of_tendsto_left (ae.mono fun c hc => ?_) (tendsto_inf_step_value_left S y b)
    (tendsto_inf_step_value_left (f S) (ultraproduct_order_hom_transfer f wed_100 ht y) b)
  simpa only [wed_100 S, sub_left_inj] using hc

theorem transfer_map_add {x y : Mri_100 L} (h : matrix_family_bilinear_form (ultraproduct_order_hom_transfer f wed_100 ht x) (ultraproduct_order_hom_transfer f wed_100 ht y) ≤ matrix_family_bilinear_form x y) :
    theta_add_two_smul (ultraproduct_order_hom_transfer f wed_100 ht x) (ultraproduct_order_hom_transfer f wed_100 ht y) = theta_add_two_smul x y := by
  rw [integrable_and_pairing_eq_integral, integrable_and_pairing_eq_integral] at h
  have ae := ae_eq_of_integral_le (integrable_centered_weighted_tail x y) (integrable_centered_weighted_tail (ultraproduct_order_hom_transfer f wed_100 ht x) (ultraproduct_order_hom_transfer f wed_100 ht y))
    (.of_forall (transfer_projection_eq f wed_100 ht x y)) h
  refine joint_measure_eq_of_upper_rectangles _ _ fun a b => ?_
  rw [measure_upper_rectangle_eq_inf]
  refine val_inf_step_map f wed_100 ht (eq_of_tendsto_left (ae.mono fun c hc => ?_) (tendsto_step_pairing_left x y a)
    (tendsto_step_pairing_left (ultraproduct_order_hom_transfer f wed_100 ht x) (ultraproduct_order_hom_transfer f wed_100 ht y) a)).ge b
  simpa only [map_filtration_value, sub_left_inj] using hc

variable (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
include wed_100 hi in
private theorem le_of_map_le_map {a b : L} (h : f a ≤ f b) : a ≤ b :=
  Con_101.le_of_rel_nonpos (by rw [Con_101.rel, ← wed_100, ← wed_100 (a ⊓ b), hi, inf_eq_left.2 h, sub_self])

include hi in
theorem range_filtration_transfer : range (ultraproduct_order_hom_transfer f wed_100 ht) = {y | ∀ a, y.step a ∈ range f} := by
  refine Subset.antisymm (by rintro _ ⟨x, rfl⟩ a; exact ⟨_, rfl⟩) fun y hy => ?_
  choose s hs using hy
  have inj : Function.Injective f := fun a b e => (le_of_map_le_map f wed_100 hi e.le).antisymm (le_of_map_le_map f wed_100 hi e.ge)
  have anti : Antitone s := fun a b hab => le_of_map_le_map f wed_100 hi (by rw [hs, hs]; exact y.anti hab)
  have exists_eval_growth_lipschitz : ∀ A B : L, B ≤ A → val (f A) - val (f B) ≤ 1 * (val A - val B) :=
    fun A B _ => by rw [wed_100, wed_100, one_mul]
  have h_loc_22320 : ∀ a, val (s a) = val (y.step a) := fun a => by rw [← hs, wed_100]
  have weight_integral_eq_double_sum : paired_integrals_eq_diagonal L = paired_integrals_eq_diagonal L' := by rw [paired_integrals_eq_diagonal, paired_integrals_eq_diagonal, ← wed_100, ht]
  refine ⟨⟨s, anti, fun a => inj ?_, inj ?_, inj ?_, ?_, ?_⟩, Mri_100.ext (funext hs)⟩
  · have : Nonempty (Iio a) := ⟨⟨a - 1, by simp⟩⟩
    have dir : Directed (· ≥ ·) fun b : Iio a => s b := (anti.comp_monotone (Subtype.mono_coe _)).directed_ge
    rw [hs, y.left, iInf_subtype', iInf_subtype', CompleteValuedLattice.map_directed_infimum f.mono exists_eval_growth_lipschitz dir]
    simp only [hs]
  · rw [CompleteValuedLattice.map_directed_sup f.mono exists_eval_growth_lipschitz anti.directed_le, ht]
    simpa only [hs] using y.top
  · rw [CompleteValuedLattice.map_directed_infimum f.mono exists_eval_growth_lipschitz anti.directed_ge, map_bot_eq_bot f wed_100]
    simpa only [hs] using y.bot
  · simpa only [h_loc_22320] using y.integrable_of_antitone
  · simpa only [h_loc_22320, weight_integral_eq_double_sum] using y.integral_difference_integrable
end h_arg_8252

section h_arg_1384
variable {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (C : ℝ)
  (wed_100 : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤) (hb : f ⊥ = ⊥)

private theorem measure_transfer_le (x y : Mri_100 L) {r : ℝ} (hr : 0 ≤ r) :
    exists_monic_annihilator_of_commute (map_filtration f C wed_100 ht hb x) (map_filtration f C wed_100 ht hb y) r ≤ C * exists_monic_annihilator_of_commute x y r := by
  rw [exists_monic_annihilator_of_commute, exists_monic_annihilator_of_commute, ← integral_const_mul]
  refine integral_mono (integrable_shifted_step_pairing _ _ r hr) ((integrable_shifted_step_pairing x y r hr).const_mul C) fun a => ?_
  exact (sub_le_sub_left (val_mono (f.mono.map_inf_le _ _)) _).trans (wed_100 _ _ inf_le_left)

theorem dist_transfer_le_sqrt_mul (x y : Mri_100 L) : dist (map_filtration f C wed_100 ht hb x) (map_filtration f C wed_100 ht hb y) ≤ √C * dist x y := by
  have pos : 0 ≤ 2 * ∫ r in Ioi (0 : ℝ), (exists_monic_annihilator_of_commute x y r + exists_monic_annihilator_of_commute y x r) :=
    mul_nonneg zero_le_two (integral_nonneg fun r => add_nonneg
      (integral_nonneg fun _ => Con_101.rel_nonneg _ _) (integral_nonneg fun _ => Con_101.rel_nonneg _ _))
  rw [dist_eq_sqrt_integral, dist_eq_sqrt_integral, ← Real.sqrt_mul' _ pos, mul_left_comm, ← integral_const_mul C]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  refine setIntegral_mono_on ((integrable_on_positive_ray _ _).add (integrable_on_positive_ray _ _))
    (((integrable_on_positive_ray x y).add (integrable_on_positive_ray y x)).const_mul C) measurableSet_Ioi fun r hr => ?_
  rw [mul_add]
  exact add_le_add (measure_transfer_le f C wed_100 ht hb x y (le_of_lt hr)) (measure_transfer_le f C wed_100 ht hb y x (le_of_lt hr))

end h_arg_1384

end Ari_102.Mri_100.IntegrableFunctions_2

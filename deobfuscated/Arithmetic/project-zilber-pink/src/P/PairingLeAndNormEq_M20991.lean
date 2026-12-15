module

public import P.PairingSupInfRelation_M81167

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.Mri_100.IntegrableFunctions_2
open MetricCone
variable {L : Type*} [CompleteValuedLattice L]

private theorem valuation_mono {M : Type*} [Lattice M] [Con_101 M] {a b : M} (h : a ≤ b) : val a ≤ val b :=
  Con_101.strict.monotone h

section h_arg_8252
variable {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (wed_100 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

include wed_100 in
private theorem normalized_intersection_le_map (S : L) (y : Mri_100 L) (b : ℝ) :
    val (S ⊓ y.step b) - (if b ≤ 0 then val S else 0) ≤
    val (f S ⊓ f (y.step b)) - if b ≤ 0 then val (f S) else 0 := by
  have := valuation_mono (le_inf (f.mono inf_le_left) (f.mono inf_le_right) : f (S ⊓ y.step b) ≤ _)
  split_ifs <;> linarith [wed_100 S, wed_100 (S ⊓ y.step b)]

private theorem map_filtration_value (y : Mri_100 L) : (ultraproduct_order_hom_transfer f wed_100 ht y).mul_volume_ball_le_lintegral_of_circle_average = y.mul_volume_ball_le_lintegral_of_circle_average := by
  have htop : val (⊤ : L') = val (⊤ : L) := by rw [← ht, wed_100]
  rw [← pairing_top_eq, ← pairing_top_eq, step_pairing_eq_integral, step_pairing_eq_integral]
  simp only [map_filtration_step, top_inf_eq, wed_100, htop]

private theorem transfer_projection_eq (x y : Mri_100 L) (a : ℝ) :
    matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step a)) y - (if a ≤ 0 then y.mul_volume_ball_le_lintegral_of_circle_average else 0) ≤
    matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (f (x.step a))) (ultraproduct_order_hom_transfer f wed_100 ht y) - if a ≤ 0 then (ultraproduct_order_hom_transfer f wed_100 ht y).mul_volume_ball_le_lintegral_of_circle_average else 0 := by
  have : matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step a)) y ≤ matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (f (x.step a))) (ultraproduct_order_hom_transfer f wed_100 ht y) := by
    rw [step_pairing_eq_integral, step_pairing_eq_integral]
    refine integral_mono (integrable_meet_step_sub _ _) (integrable_meet_step_sub _ _) fun b => ?_
    exact normalized_intersection_le_map f wed_100 _ y b
  rw [map_filtration_value]
  split_ifs <;> linarith

include wed_100 in
private theorem val_inf_map_step (x : Mri_100 L) (a b : ℝ) :
    val (f (x.step a) ⊓ f (x.step b)) = val (x.step a ⊓ x.step b) := by
  rcases le_total a b with h | h <;> simp [x.anti h, f.mono (x.anti h), wed_100]

theorem pairing_le_and_norm_eq (x y : Mri_100 L) :
    matrix_family_bilinear_form x y ≤ matrix_family_bilinear_form (ultraproduct_order_hom_transfer f wed_100 ht x) (ultraproduct_order_hom_transfer f wed_100 ht y) ∧ isi_100 (ultraproduct_order_hom_transfer f wed_100 ht x) = isi_100 x := by
  refine ⟨?_, ?_⟩
  · rw [integrable_and_pairing_eq_integral x y, integrable_and_pairing_eq_integral (ultraproduct_order_hom_transfer f wed_100 ht x)]
    refine integral_mono (integrable_centered_weighted_tail _ _) (integrable_centered_weighted_tail _ _) fun a => ?_
    exact transfer_projection_eq f wed_100 ht x y a
  · have homogeneous_component_eq_self_1 : matrix_family_bilinear_form (ultraproduct_order_hom_transfer f wed_100 ht x) (ultraproduct_order_hom_transfer f wed_100 ht x) = matrix_family_bilinear_form x x := by
      rw [integrable_and_pairing_eq_integral, integrable_and_pairing_eq_integral x x]
      simp only [step_pairing_eq_integral, map_filtration_step, map_filtration_value, val_inf_map_step f wed_100 x, wed_100]
    simpa [pairing_self_eq_norm_sq, matrix_norm_nonneg] using homogeneous_component_eq_self_1

private theorem val_inf_step_map {S : L} {y : Mri_100 L}
    (h : matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (f S)) (ultraproduct_order_hom_transfer f wed_100 ht y) ≤ matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) y) (b : ℝ) :
    val (S ⊓ y.step b) = val (f S ⊓ f (y.step b)) := by
  rw [step_pairing_eq_integral, step_pairing_eq_integral] at h
  have hae := ae_eq_of_integral_le (integrable_meet_step_sub S y)
    (integrable_meet_step_sub (f S) (ultraproduct_order_hom_transfer f wed_100 ht y))
    (Eventually.of_forall fun b => normalized_intersection_le_map f wed_100 S y b) h
  have h_loc_1162 : (fun b => val (S ⊓ y.step b)) =ᵐ[volume]
      fun b => val (f S ⊓ (ultraproduct_order_hom_transfer f wed_100 ht y).step b) := by
    filter_upwards [hae] with c hc
    rw [wed_100] at hc
    split_ifs at hc <;> linarith
  exact eq_of_tendsto_left h_loc_1162 (tendsto_inf_step_value_left S y b)
    (tendsto_inf_step_value_left (f S) (ultraproduct_order_hom_transfer f wed_100 ht y) b)

theorem transfer_map_add {x y : Mri_100 L} (h : matrix_family_bilinear_form (ultraproduct_order_hom_transfer f wed_100 ht x) (ultraproduct_order_hom_transfer f wed_100 ht y) ≤ matrix_family_bilinear_form x y) :
    theta_add_two_smul (ultraproduct_order_hom_transfer f wed_100 ht x) (ultraproduct_order_hom_transfer f wed_100 ht y) = theta_add_two_smul x y := by
  rw [integrable_and_pairing_eq_integral x y, integrable_and_pairing_eq_integral (ultraproduct_order_hom_transfer f wed_100 ht x)] at h
  have hae := ae_eq_of_integral_le (integrable_centered_weighted_tail x y) (integrable_centered_weighted_tail _ _)
    (Eventually.of_forall fun a => by simpa only [map_filtration_step] using transfer_projection_eq f wed_100 ht x y a) h
  have h_loc_1162 : (fun a => matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step a)) y) =ᵐ[volume]
      fun a => matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top ((ultraproduct_order_hom_transfer f wed_100 ht x).step a)) (ultraproduct_order_hom_transfer f wed_100 ht y) := by
    filter_upwards [hae] with a ha
    rw [map_filtration_value] at ha
    split_ifs at ha <;> linarith
  refine (joint_measure_eq_of_upper_rectangles x y fun a b => ?_).symm
  rw [measure_upper_rectangle_eq_inf]
  exact (val_inf_step_map f wed_100 ht (eq_of_tendsto_left h_loc_1162 (tendsto_step_pairing_left x y a)
    (tendsto_step_pairing_left _ _ a)).ge b).symm

variable (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
include hi in
theorem range_filtration_transfer : range (ultraproduct_order_hom_transfer f wed_100 ht) = {y | ∀ a, y.step a ∈ range f} := by
  refine Set.ext fun y => ⟨fun ⟨x, hx⟩ a => ⟨x.step a, by rw [← hx, map_filtration_step]⟩, fun hy => ?_⟩
  choose g hg using hy
  have com_102 : ∀ a, val (g a) = val (y.step a) := fun a => by rw [← hg, wed_100]
  have anti : Antitone g := fun a b hab => inf_eq_left.1 <| Con_101.eq_of_le_of_val_ge inf_le_left
    (by rw [com_102, ← wed_100 (g b ⊓ g a), hi, hg, hg, inf_eq_left.2 (y.anti hab)])
  have h_loc_18941 : paired_integrals_eq_diagonal L = paired_integrals_eq_diagonal L' := by rw [paired_integrals_eq_diagonal, paired_integrals_eq_diagonal, ← ht, wed_100]
  refine ⟨Mri_100.reindex_bounded_family g ⟨anti, fun a => ?_, ?_, ?_, ?_, ?_⟩, Mri_100.ext (funext hg)⟩
  · refine Con_101.eq_of_le_of_val_ge (le_iInf₂ fun b hb => anti hb.le) ?_
    rw [com_102]
    exact ge_of_tendsto (tendsto_step_val_left y a)
      (eventually_nhdsWithin_of_forall fun b hb => com_102 b ▸ valuation_mono (iInf₂_le b hb))
  · refine CompleteValuedLattice.eq_top_of_le_val (h_loc_18941 ▸ le_of_tendsto (tendsto_step_neg_nat y) (.of_forall fun n => ?_))
    exact com_102 (-n) ▸ valuation_mono (le_iSup g _)
  · have hlim := CompleteValuedLattice.tendsto_val_iinf y.anti
    rw [y.bot, CompleteValuedLattice.val_bot] at hlim
    exact CompleteValuedLattice.eq_bot_of_val_nonpos_1 <|
      ge_of_tendsto hlim (.of_forall fun c => com_102 c ▸ valuation_mono (iInf_le g c))
  · simpa only [com_102] using y.integrable_of_antitone
  · simpa only [com_102, h_loc_18941] using y.integral_difference_integrable
end h_arg_8252

section h_arg_1384
variable {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (C : ℝ)
  (wed_100 : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤) (hb : f ⊥ = ⊥)

include wed_100 in
private theorem rel_map_le (S T : L) : Con_101.rel (f S) (f T) ≤ C * Con_101.rel S T := by
  unfold Con_101.rel
  linarith [valuation_mono (le_inf (f.mono inf_le_left) (f.mono inf_le_right) : f (S ⊓ T) ≤ _),
    wed_100 S (S ⊓ T) inf_le_left]

private theorem measure_transfer_le (x y : Mri_100 L) {r : ℝ} (hr : 0 ≤ r) :
    exists_monic_annihilator_of_commute (map_filtration f C wed_100 ht hb x) (map_filtration f C wed_100 ht hb y) r ≤ C * exists_monic_annihilator_of_commute x y r := by
  unfold exists_monic_annihilator_of_commute
  rw [← integral_const_mul]
  exact integral_mono (Mri_100.integrable_shifted_step_pairing _ _ r hr) ((Mri_100.integrable_shifted_step_pairing x y r hr).const_mul C)
    fun a => rel_map_le f C wed_100 (x.step a) (y.step (a - r))

theorem dist_transfer_le_sqrt_mul (x y : Mri_100 L) :
    dist (map_filtration f C wed_100 ht hb x) (map_filtration f C wed_100 ht hb y) ≤ √C * dist x y := by
  have hI0 : 0 ≤ ∫ r in Ioi (0:ℝ), (exists_monic_annihilator_of_commute x y r + exists_monic_annihilator_of_commute y x r) :=
    setIntegral_nonneg measurableSet_Ioi fun r _ =>
      add_nonneg (integral_nonneg fun _ => Con_101.rel_nonneg _ _)
        (integral_nonneg fun _ => Con_101.rel_nonneg _ _)
  rw [dist_eq_sqrt_integral, dist_eq_sqrt_integral, ← Real.sqrt_mul' C (by positivity), mul_left_comm C,
    ← integral_const_mul C]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (setIntegral_mono_on
    ((integrable_on_positive_ray _ _).add (integrable_on_positive_ray _ _))
    (((integrable_on_positive_ray x y).add (integrable_on_positive_ray y x)).const_mul C) measurableSet_Ioi
    fun r hr => ?_) zero_le_two)
  linarith [measure_transfer_le f C wed_100 ht hb x y hr.le, measure_transfer_le f C wed_100 ht hb y x hr.le]

end h_arg_1384

end Ari_102.Mri_100.IntegrableFunctions_2

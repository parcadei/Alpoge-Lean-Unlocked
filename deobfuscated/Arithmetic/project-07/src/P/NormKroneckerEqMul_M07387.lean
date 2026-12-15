module

public import P.FiltrationSumProjection_M65838
public import P.DistNormalizeLeOfZero_M88122

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
namespace Mri_100
open MetricCone Con_101
variable {L : Type*} [CompleteValuedLattice L] {s s' : ℝ → L} {x y : Mri_100 L}

structure FiniteLeftStepFunction (s : ℝ → L) : Prop where
  anti : Antitone s
  low : ∃ a, s a = ⊤
  high : ∃ a, s a = ⊥

theorem BoundedFiltration.concatenate_intervals {R : ℝ} (h : BoundedFiltration x R) : FiniteLeftStepFunction x.step :=
  ⟨x.anti, ⟨_, h.low _ le_rfl⟩, ⟨R + 1, h.high _ (by simp)⟩⟩

theorem finite_left_step_of_finite_range (h : (range x.step).Finite) : FiniteLeftStepFunction x.step :=
  let ⟨_, hR⟩ := exists_bound_of_finite_step_range h
  hR.concatenate_intervals

theorem FiniteLeftStepFunction.exists_common_small_range_bound (h : FiniteLeftStepFunction s) : ∃ R, 0 ≤ R ∧ (∀ a ≤ -R, s a = ⊤) ∧ ∀ a ≥ R, s a = ⊥ := by
  obtain ⟨a, ha⟩ := h.low
  obtain ⟨b, hb⟩ := h.high
  refine ⟨|a| + |b|, by positivity, fun c hc => top_le_iff.1 (ha ▸ h.anti ?_),
    fun c hc => le_bot_iff.1 (hb ▸ h.anti ?_)⟩
  · linarith [neg_abs_le a, abs_nonneg b]
  · linarith [le_abs_self b, abs_nonneg a]

theorem FiniteLeftStepFunction.fg_adjoin_and_is_transcendence_basis (h : FiniteLeftStepFunction s) (c : ℝ) : FiniteLeftStepFunction fun a => s (a - c) := by
  obtain ⟨a, ha⟩ := h.low
  obtain ⟨b, hb⟩ := h.high
  exact ⟨fun _ _ e => h.anti (sub_le_sub_right e c), ⟨a + c, by simpa⟩, ⟨b + c, by simpa⟩⟩

theorem FiniteLeftStepFunction.log_quadratic_bound (h : FiniteLeftStepFunction s) (h' : FiniteLeftStepFunction s') : FiniteLeftStepFunction fun a => s a ⊓ s' a := by
  obtain ⟨R, -, low, high⟩ := h.exists_common_small_range_bound
  obtain ⟨R', -, relation_of_vanishing_specialization, -⟩ := h'.exists_common_small_range_bound
  refine ⟨h.anti.inf h'.anti, ⟨min (-R) (-R'), ?_⟩, ⟨R, by rw [high R le_rfl, bot_inf_eq]⟩⟩
  rw [low _ (min_le_left _ _), relation_of_vanishing_specialization _ (min_le_right _ _), inf_idem]

theorem FiniteLeftStepFunction.ana_100 (h : FiniteLeftStepFunction s) (h' : FiniteLeftStepFunction s') : FiniteLeftStepFunction fun a => s a ⊔ s' a := by
  obtain ⟨R, -, low, high⟩ := h.exists_common_small_range_bound
  obtain ⟨R', -, -, h_arg_10766⟩ := h'.exists_common_small_range_bound
  refine ⟨h.anti.sup h'.anti, ⟨-R, by rw [low _ le_rfl, top_sup_eq]⟩, ⟨max R R', ?_⟩⟩
  rw [high _ (le_max_left _ _), h_arg_10766 _ (le_max_right _ _), sup_idem]

def norm_kronecker_eq_mul (s : ℝ → L) (a : ℝ) : ℝ := val (s a) - if a < 0 then paired_integrals_eq_diagonal L else 0

theorem FiniteLeftStepFunction.integrable_of_polynomial_growth (h : FiniteLeftStepFunction s) : Integrable (norm_kronecker_eq_mul s) := by
  obtain ⟨R, hR, low, high⟩ := h.exists_common_small_range_bound
  have h₁ : Antitone fun a => val (s a) := fun a b e => Con_101.val_mono (h.anti e)
  have h₂ : Antitone fun a : ℝ => if a < 0 then paired_integrals_eq_diagonal L else 0 := fun a b e => by
    dsimp only
    split_ifs with hb ha ha
    exacts [le_rfl, absurd (e.trans_lt hb) ha, CompleteValuedLattice.paired_integrals_nonneg, le_rfl]
  have int : IntegrableOn (norm_kronecker_eq_mul s) (Icc (-R) R) := ((h₁.antitoneOn _).integrableOn_isCompact isCompact_Icc).sub
    ((h₂.antitoneOn _).integrableOn_isCompact isCompact_Icc)
  refine int.integrable_of_forall_notMem_eq_zero fun a ha => ?_
  rcases not_and_or.1 ha with h | h
  · rw [norm_kronecker_eq_mul, low a (not_le.1 h).le, ite_eq_left (by linarith), paired_integrals_eq_diagonal, sub_self]
  · rw [norm_kronecker_eq_mul, high a (not_le.1 h).le, ite_eq_right (by linarith), CompleteValuedLattice.val_bot, sub_self]

theorem rel_eq_sub_inf (s s' : ℝ → L) (a : ℝ) : rel (s a) (s' a) = norm_kronecker_eq_mul s a - norm_kronecker_eq_mul (fun a => s a ⊓ s' a) a := by
  rw [rel, norm_kronecker_eq_mul, norm_kronecker_eq_mul]; ring

theorem relative_norm_eq_sup_sub (s s' : ℝ → L) (a : ℝ) : rel (s a) (s' a) = norm_kronecker_eq_mul (fun a => s a ⊔ s' a) a - norm_kronecker_eq_mul s' a := by
  rw [rel_eq_val_sup_sub, norm_kronecker_eq_mul, norm_kronecker_eq_mul]; ring

theorem FiniteLeftStepFunction.integrable_shifted_step_pairing (h : FiniteLeftStepFunction s) (h' : FiniteLeftStepFunction s') : Integrable fun a => rel (s a) (s' a) := by
  simp only [rel_eq_sub_inf s s']
  exact h.integrable_of_polynomial_growth.sub (h.log_quadratic_bound h').integrable_of_polynomial_growth

theorem FiniteLeftStepFunction.integral_rel_eq_sub (h : FiniteLeftStepFunction s) (h' : FiniteLeftStepFunction s') :
    ∫ a, rel (s a) (s' a) = (∫ a, norm_kronecker_eq_mul s a) - ∫ a, norm_kronecker_eq_mul (fun a => s a ⊓ s' a) a := by
  simp only [rel_eq_sub_inf s s']
  exact integral_sub h.integrable_of_polynomial_growth (h.log_quadratic_bound h').integrable_of_polynomial_growth

theorem FiniteLeftStepFunction.integral_relative_norm_eq_sub (h : FiniteLeftStepFunction s) (h' : FiniteLeftStepFunction s') :
    ∫ a, rel (s a) (s' a) = (∫ a, norm_kronecker_eq_mul (fun a => s a ⊔ s' a) a) - ∫ a, norm_kronecker_eq_mul s' a := by
  simp only [relative_norm_eq_sup_sub s s']
  exact integral_sub (h.ana_100 h').integrable_of_polynomial_growth h'.integrable_of_polynomial_growth

theorem bounded_filtration_zero : BoundedFiltration (0 : Mri_100 L) 0 :=
  ⟨fun a ha => const_step_eq_top (by simpa using ha), fun _ ha => const_step_eq_bot_of_lt ha⟩

theorem integral_zero_step_eq_zero : ∫ a, norm_kronecker_eq_mul (0 : Mri_100 L).step a = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
  rcases lt_or_gt_of_ne (show a ≠ 0 from ha) with h | h
  · rw [norm_kronecker_eq_mul, zero_step, ite_eq_left h.le, ite_eq_left h, paired_integrals_eq_diagonal, sub_self, Pi.zero_apply]
  · rw [norm_kronecker_eq_mul, zero_step, ite_eq_right h.not_ge, ite_eq_right h.not_gt, CompleteValuedLattice.val_bot, sub_self, Pi.zero_apply]

theorem FiniteLeftStepFunction.projection_coloring_eq (h : FiniteLeftStepFunction x.step) : x.mul_volume_ball_le_lintegral_of_circle_average = ∫ a, norm_kronecker_eq_mul x.step a := by
  have h₀ : FiniteLeftStepFunction (0 : Mri_100 L).step := bounded_filtration_zero.concatenate_intervals
  have int : Integrable (fun p : ℝ × ℝ => p.1 - p.2) (theta_add_two_smul x 0) := (integrable_fst_joint_measure x 0).sub (integrable_snd_1 x 0)
  have pos := integral_positive_gap_eq_step_integral x 0
  have neg := integral_positive_gap_eq_step_integral 0 x
  rw [joint_measure_swap x 0, integral_map measurable_swap.aemeasurable (by fun_prop), h₀.integral_rel_eq_sub h,
    integral_zero_step_eq_zero] at neg
  rw [h.integral_rel_eq_sub h₀] at pos
  have diff : ∫ p, (max (p.1 - p.2) 0 - max (-(p.1 - p.2)) 0) ∂theta_add_two_smul x 0 = x.mul_volume_ball_le_lintegral_of_circle_average := by
    simp only [max_zero_sub_max_neg_zero_eq_self]
    rw [integral_sub (integrable_fst_joint_measure x 0) (integrable_snd_1 x 0), ← eq_integral_fst, ← integral_snd_eq, projection_eq_zero_of_galois, sub_zero]
  have is_integral_of_jet_coordinates : Integrable (fun p : ℝ × ℝ => max (-(p.1 - p.2)) 0) (theta_add_two_smul x 0) := int.neg.pos_part
  rw [integral_sub int.pos_part is_integral_of_jet_coordinates, pos] at diff
  simp only [Prod.fst_swap, Prod.snd_swap, inf_comm ((0 : Mri_100 L).step _)] at neg
  simp only [neg_sub, neg] at diff
  linarith

theorem FiniteLeftStepFunction.integrable_on_positive_ray (hx : FiniteLeftStepFunction x.step) (hy : FiniteLeftStepFunction y.step) : IntegrableOn (exists_monic_annihilator_of_commute x y) (Ioi 0) := by
  obtain ⟨R, hR, low, high⟩ := hx.exists_common_small_range_bound
  obtain ⟨R', hR', relation_of_vanishing_specialization, h_arg_10766⟩ := hy.exists_common_small_range_bound
  have differential_lie_comparison_sigma : BoundedFiltration x (R + R') := ⟨fun a ha => low a (by linarith), fun a ha => high a (by linarith)⟩
  have coordinate_exponent_2 : BoundedFiltration y (R + R') := ⟨fun a ha => relation_of_vanishing_specialization a (by linarith), fun a ha => h_arg_10766 a (by linarith)⟩
  have anti : Antitone (exists_monic_annihilator_of_commute x y) := fun r r' e =>
    integral_mono (hx.integrable_shifted_step_pairing (hy.fg_adjoin_and_is_transcendence_basis r')) (hx.integrable_shifted_step_pairing (hy.fg_adjoin_and_is_transcendence_basis r)) fun a =>
      rel_antitone_right_1 _ (y.anti (sub_le_sub_left e a))
  refine Integrable.mono' (g := (Ioc 0 (2 * (R + R'))).indicator fun _ => 2 * (R + R') * paired_integrals_eq_diagonal L)
    ((integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc).integrableOn
    anti.measurable.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)
  rw [Real.norm_of_nonneg (filtration_comparison_nonneg x y r)]
  refine filtration_error_le_indicator differential_lie_comparison_sigma coordinate_exponent_2 (fun a => ?_) hr
  rw [rel]
  linarith [CompleteValuedLattice.val_le_total (x.step a), CompleteValuedLattice.padic_val_rat_nonneg_of_abs_le_one (x.step a ⊓ y.step a)]

theorem step_ae_locally_constant (hx : (range x.step).Finite) : ∀ᵐ a, ∀ᶠ b in 𝓝 a, x.step b = x.step a := by
  have anti : Antitone fun a => val (x.step a) := fun a b e => Con_101.val_mono (x.anti e)
  filter_upwards [compl_mem_ae_iff.2 (anti.countable_not_continuousAt.measure_zero volume)] with a ha
  have cont : ContinuousAt (fun a => val (x.step a)) a := not_not.1 ha
  have fin : ((val '' range x.step) \ {val (x.step a)}).Finite := (hx.image _).sdiff
  filter_upwards [cont.eventually (fin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)] with b hb
  have e : val (x.step b) = val (x.step a) := by
    by_contra ne
    exact hb ⟨mem_image_of_mem _ (mem_range_self b), ne⟩
  rcases le_total a b with h | h
  · exact eq_of_le_of_val_ge (x.anti h) e.ge
  · exact (eq_of_le_of_val_ge (x.anti h) e.le).symm

theorem dense_finite_range_steps : Dense {y : Mri_100 L | (range y.step).Finite} :=
  Metric.dense_iff.2 fun x _ hε =>
    let ⟨y, _, hy, _, h⟩ := exists_finite_step_approximation x hε
    ⟨y, by rwa [Metric.mem_ball, dist_comm], hy⟩

theorem finite_range_scaled_steps (hx : (range x.step).Finite) (c : ℝ) : (range (x.represents_ultralimit_scalar_action c).step).Finite :=
  hx.subset (range_subset_iff.2 fun a => mem_range_self (a - c))

theorem finite_valuation_ne_one : (range (0 : Mri_100 L).step).Finite :=
  (toFinite {⊤, ⊥}).subset (range_subset_iff.2 fun a => by rw [zero_step]; split_ifs <;> simp)

theorem finite_range_step_smul (hx : (range x.step).Finite) (t : ℝ≥0) : (range (t • x).step).Finite := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [MetricCone.nnreal_zero_smul]; exact finite_valuation_ne_one
  · exact hx.subset (range_subset_iff.2 fun a => ⟨a / t, (smul_step_bounds ht x a).symm⟩)

theorem isometry_scalar_action (c : ℝ) : Isometry fun x : Mri_100 L => x.represents_ultralimit_scalar_action c :=
  Isometry.of_dist_eq fun x y => dist_scalar_action_1 x y c

theorem continuous_projection_action : Continuous (mul_volume_ball_le_lintegral_of_circle_average : Mri_100 L → ℝ) := by
  have e : (mul_volume_ball_le_lintegral_of_circle_average : Mri_100 L → ℝ) = fun x => matrix_family_bilinear_form (const 1) x := funext fun x => by rw [bilinear_form_const_left, one_mul]
  rw [e]
  exact continuous_bilinear_form_1.comp (Continuous.prodMk_right _)

theorem valuation_zero_2 : (0 : Mri_100 L).exists_maximal_ideal_of_valuation = 0 := by rw [exists_maximal_ideal_of_valuation, projection_eq_zero_of_galois, neg_zero, scalar_action_zero]

theorem filtration_value_smul (t : ℝ≥0) (x : Mri_100 L) : (t • x).exists_maximal_ideal_of_valuation = t • x.exists_maximal_ideal_of_valuation := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [MetricCone.nnreal_zero_smul, MetricCone.nnreal_zero_smul, valuation_zero_2]
  · ext a
    rw [exists_maximal_ideal_of_valuation, exists_maximal_ideal_of_valuation, shift_step, smul_step_bounds ht, smul_step_bounds ht, shift_step, residue_weight_eq_succ]
    congr 1
    field_simp

end Mri_100
end Ari_102

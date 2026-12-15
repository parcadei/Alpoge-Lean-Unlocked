module

public import P.PrimeWeightBoundOfUniformEstimate_M26905

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Mri_100 Con_101

variable {L : Type*} [CompleteValuedLattice L]

structure IsLowerSemicontinuousSubmodular (D : L → ℝ≥0∞) : Prop where
  bot : D ⊥ = 0
  top : D ⊤ = 0
  sub : ∀ x y, D (x ⊔ y) + D (x ⊓ y) ≤ D x + D y
  eventually_rank_ge : ∀ (x : ℕ → L) (y : L) (c : ℝ≥0∞), Tendsto (fun i => is_term_conditional_prod (x i) y) atTop (𝓝 0) → (∀ i, D (x i) ≤ c) → D y ≤ c

structure IsControlledSubmodular (N : ℝ) (f : L → ℝ) : Prop where
  bot : f ⊥ = 0
  top : f ⊤ = 0
  sub : ∀ x y, f (x ⊔ y) + f (x ⊓ y) ≤ f x + f y
  exists_eval_growth_lipschitz : ∀ x y, f x - f y ≤ N * is_term_conditional_prod x y

namespace IsControlledSubmodular
variable {N : ℝ} {f : L → ℝ} {x y : Mri_100 L} {R : ℝ}

private theorem antitone_step_penalized_value (hf : IsControlledSubmodular N f) (x : Mri_100 L) : Antitone fun a => f (x.step a) + N * val (x.step a) := by
  intro a b hab
  have h := hf.exists_eval_growth_lipschitz (x.step b) (x.step a)
  rw [relative_value_eq_sub_of_le (x.anti hab)] at h
  dsimp only
  linarith

private theorem filtration_step_antitone (x : Mri_100 L) : Antitone fun a => val (x.step a) := fun _ _ h =>
  Con_101.val_mono (x.anti h)

theorem measurable_step_comp (hf : IsControlledSubmodular N f) (x : Mri_100 L) : Measurable fun a => f (x.step a) := by
  simpa using (hf.antitone_step_penalized_value x).measurable.fun_sub ((filtration_step_antitone x).measurable.const_mul N)

theorem step_composition_interval_integrable (hf : IsControlledSubmodular N f) (x : Mri_100 L) (a b : ℝ) :
    IntervalIntegrable (fun c => f (x.step c)) volume a b := by
  simpa using (hf.antitone_step_penalized_value x).intervalIntegrable.sub ((interval_integrable_step_value x a b).const_mul N)

theorem support_step_subset (hf : IsControlledSubmodular N f) (hx : filtration_level_condition x R) : (Function.support fun a => f (x.step a)) ⊆ Ioc (-R) R := by
  intro a ha
  refine ⟨lt_of_not_ge fun h => ha ?_, le_of_not_gt fun h => ha ?_⟩
  · simp only [hx.siegel_generator_step_of_le h, hf.top]
  · simp only [hx.2 a h, hf.bot]

theorem integrable_step_sub_indicator_2 (hf : IsControlledSubmodular N f) (hx : filtration_level_condition x R) : Integrable fun a => f (x.step a) :=
  (integrableOn_iff_integrable_of_support_subset (hf.support_step_subset hx)).1 (hf.step_composition_interval_integrable x (-R) R).1

private theorem filtration_degree_neg_eq_neg_integral (hf : IsControlledSubmodular N f) (hx : filtration_level_condition x R) :
    filtration_degree (fun S => -f S) x = -∫ a, f (x.step a) := by
  simp only [filtration_degree, hf.top, neg_zero, sub_zero, integral_neg]
  rw [← neg_add, add_comm, intervalIntegral.integral_Iic_add_Ioi (hf.integrable_step_sub_indicator_2 hx).integrableOn
    (hf.integrable_step_sub_indicator_2 hx).integrableOn]

private theorem integral_step_sub_le_dist (hf : IsControlledSubmodular N f) (hN : 0 ≤ N) (hm : paired_integrals_eq_diagonal L = 1) (hx : filtration_level_condition x R)
    (hy : filtration_level_condition y R) (h : ∀ a, x.step a ≤ y.step a) :
    |(∫ a, f (x.step a)) - ∫ a, f (y.step a)| ≤ N * dist y x := by
  have hR : -R ≤ R := by linarith [hx.nonneg_of_invariant_approximation hm]
  have hi := (interval_integrable_step_value y (-R) R).sub (interval_integrable_step_value x (-R) R)
  rw [← intervalIntegral.integral_eq_integral_of_support_subset (hf.support_step_subset hx),
    ← intervalIntegral.integral_eq_integral_of_support_subset (hf.support_step_subset hy),
    ← intervalIntegral.integral_sub (hf.step_composition_interval_integrable x _ _) (hf.step_composition_interval_integrable y _ _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (integral_step_difference_le_dist hm (hx.nonneg_of_invariant_approximation hm) hx hy) hN)
  rw [← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le hR (ae_of_all _ fun a _ => ?_) (hi.const_mul N)
  have h₁ := hf.exists_eval_growth_lipschitz (x.step a) (y.step a)
  have h₂ := hf.exists_eval_growth_lipschitz (y.step a) (x.step a)
  rw [controlled_product_with_indicator_comm] at h₂
  rw [relative_value_eq_sub_of_le (h a)] at h₁ h₂
  exact abs_le.2 ⟨by linarith, h₁⟩

theorem step_sum_integral_subadditive (hf : IsControlledSubmodular N f) (hN : 0 ≤ N) (hm : paired_integrals_eq_diagonal L = 1) (hx : filtration_level_condition x R) (hy : filtration_level_condition y R) :
    ∫ a, f ((x ⊞₂ y).step a) ≤ (∫ a, f (x.step a)) + ∫ a, f (y.step a) := by
  have hR := hx.nonneg_of_invariant_approximation hm
  have key : ∀ δ > 0, ∫ a, f ((x ⊞₂ y).step a) ≤ (∫ a, f (x.step a)) + (∫ a, f (y.step a)) + 4 * N * δ := by
    intro δ hδ
    have hx' := hx.modular_transition hδ
    have hy' := hy.modular_transition hδ
    have fin := filtration_degree_supermodular (fun S => -f S) (by simp [hf.bot]) (fun a b => by linarith [hf.sub a b])
      (hx.finite_range_modular_transition hδ) (hy.finite_range_modular_transition hδ)
    rw [hf.filtration_degree_neg_eq_neg_integral hx', hf.filtration_degree_neg_eq_neg_integral hy', hf.filtration_degree_neg_eq_neg_integral (hx'.filtration_sum_level_bound hy')] at fin
    have has_deriv_at_linear_exp_action : dist x (x.modular_transition δ 0 hδ) ≤ δ := by simpa [hm] using dist_discretization_le (θ := 0) hδ x
    have exists_gl_of_dyadic_inverse : dist y (y.modular_transition δ 0 hδ) ≤ δ := by simpa [hm] using dist_discretization_le (θ := 0) hδ y
    have pulled_back_operator_condition := (dist_translate_scaled_sum x y _ _).trans (add_le_add has_deriv_at_linear_exp_action exists_gl_of_dyadic_inverse)
    have ex := hf.integral_step_sub_le_dist hN hm hx' (hx.indexed_presentation_estimate (by linarith)) (transition_step_zero_le hδ x)
    have specialize_coefficients := hf.integral_step_sub_le_dist hN hm hy' (hy.indexed_presentation_estimate (by linarith)) (transition_step_zero_le hδ y)
    have antilinear_part_eq := hf.integral_step_sub_le_dist hN hm (hx'.filtration_sum_level_bound hy') ((hx.filtration_sum_level_bound hy).indexed_presentation_estimate (by linarith))
      (convolution_step_mono (transition_step_zero_le hδ x) (transition_step_zero_le hδ y))
    linarith [(abs_le.1 ex).2, (abs_le.1 specialize_coefficients).2, (abs_le.1 antilinear_part_eq).1, mul_le_mul_of_nonneg_left has_deriv_at_linear_exp_action hN,
      mul_le_mul_of_nonneg_left exists_gl_of_dyadic_inverse hN, mul_le_mul_of_nonneg_left pulled_back_operator_condition hN]
  refine le_of_forall_pos_le_add fun ε hε => (key (ε / (4 * N + 1)) (by positivity)).trans ?_
  gcongr
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith

end IsControlledSubmodular

def truncated_density (D : L → ℝ≥0∞) (N : ℕ) (x : L) : ℝ≥0∞ := ⨅ y, D y + ENNReal.ofReal (N * is_term_conditional_prod x y)

theorem truncated_density_le (D : L → ℝ≥0∞) (N : ℕ) (x : L) : truncated_density D N x ≤ D x :=
  iInf_le_of_le x (by simp [controlled_product_self])

theorem truncated_density_monotone (D : L → ℝ≥0∞) (x : L) : Monotone fun N => truncated_density D N x := fun _ _ h =>
  iInf_mono fun y => by gcongr; exact controlled_product_nonneg x y

private theorem truncated_density_pair_estimate (N : ℕ) (x y x' y' : L) : ENNReal.ofReal (N * is_term_conditional_prod x y + N * is_term_conditional_prod x' y') =
    ENNReal.ofReal (N * is_term_conditional_prod x y) + ENNReal.ofReal (N * is_term_conditional_prod x' y') :=
  ENNReal.ofReal_add (mul_nonneg N.cast_nonneg (controlled_product_nonneg _ _)) (mul_nonneg N.cast_nonneg (controlled_product_nonneg _ _))

theorem truncated_density_lipschitz (D : L → ℝ≥0∞) (N : ℕ) (x x' : L) :
    truncated_density D N x ≤ truncated_density D N x' + ENNReal.ofReal (N * is_term_conditional_prod x x') := by
  rw [truncated_density, truncated_density, ENNReal.iInf_add]
  refine iInf_mono fun y => ?_
  rw [add_assoc, ← truncated_density_pair_estimate, ← mul_add, add_comm (is_term_conditional_prod x' y)]
  gcongr
  exact symm_rel_triangle x x' y

namespace IsLowerSemicontinuousSubmodular
variable {D : L → ℝ≥0∞}

theorem truncated_density_ne_top (hD : IsLowerSemicontinuousSubmodular D) (N : ℕ) (x : L) : truncated_density D N x ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [hD.bot, zero_add]; exact ENNReal.ofReal_ne_top)
    (iInf_le (fun y => D y + ENNReal.ofReal (N * is_term_conditional_prod x y)) ⊥)

private theorem truncated_density_submodular (hD : IsLowerSemicontinuousSubmodular D) (N : ℕ) (x x' : L) :
    truncated_density D N (x ⊔ x') + truncated_density D N (x ⊓ x') ≤ truncated_density D N x + truncated_density D N x' := by
  refine ENNReal.le_iInf_add_iInf fun y y' => ?_
  refine (add_le_add (iInf_le _ (y ⊔ y')) (iInf_le _ (y ⊓ y'))).trans ?_
  rw [add_add_add_comm, add_add_add_comm (D y), ← truncated_density_pair_estimate, ← truncated_density_pair_estimate, ← mul_add, ← mul_add]
  exact add_le_add (hD.sub y y') (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (indicator_product_subadditivity x y x' y') N.cast_nonneg))

theorem truncated_density_controlled_submodular (hD : IsLowerSemicontinuousSubmodular D) (N : ℕ) : IsControlledSubmodular N fun x => (truncated_density D N x).toReal where
  bot := by rw [le_zero_iff.1 ((truncated_density_le D N ⊥).trans hD.bot.le), ENNReal.toReal_zero]
  top := by rw [le_zero_iff.1 ((truncated_density_le D N ⊤).trans hD.top.le), ENNReal.toReal_zero]
  sub x y := by
    rw [← ENNReal.toReal_add (hD.truncated_density_ne_top N _) (hD.truncated_density_ne_top N _),
      ← ENNReal.toReal_add (hD.truncated_density_ne_top N _) (hD.truncated_density_ne_top N _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hD.truncated_density_ne_top N _, hD.truncated_density_ne_top N _⟩) (hD.truncated_density_submodular N x y)
  exists_eval_growth_lipschitz x y := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hD.truncated_density_ne_top N _, ENNReal.ofReal_ne_top⟩)
      (truncated_density_lipschitz D N x y)
    rw [ENNReal.toReal_add (hD.truncated_density_ne_top N _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg N.cast_nonneg (controlled_product_nonneg _ _))] at h
    linarith

theorem sup_truncated_density_eq_density (hD : IsLowerSemicontinuousSubmodular D) (x : L) : ⨆ N, truncated_density D N x = D x := by
  refine le_antisymm (iSup_le fun N => truncated_density_le D N x) (le_of_forall_gt_imp_ge_of_dense fun c hc => ?_)
  rcases eq_or_ne c ∞ with rfl | hc'
  · exact le_top
  choose y hy using fun N => iInf_lt_iff.1 ((le_iSup (fun N => truncated_density D N x) N).trans_lt hc)
  refine hD.eventually_rank_ge y x c ?_ fun N => le_self_add.trans (hy N).le
  refine squeeze_zero' (Eventually.of_forall fun N => controlled_product_nonneg _ _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat c.toReal)
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [le_div_iff₀ (Nat.cast_pos.2 hN), mul_comm, controlled_product_with_indicator_comm]
  exact (ENNReal.ofReal_le_iff_le_toReal hc').1 (le_add_self.trans (hy N).le)

private theorem measurable_truncated_density_step (hD : IsLowerSemicontinuousSubmodular D) (N : ℕ) (x : Mri_100 L) :
    Measurable fun a => truncated_density D N (x.step a) := by
  simpa [ENNReal.ofReal_toReal (hD.truncated_density_ne_top N _)] using ((hD.truncated_density_controlled_submodular N).measurable_step_comp x).ennreal_ofReal

theorem measurable_step_comp (hD : IsLowerSemicontinuousSubmodular D) (x : Mri_100 L) : Measurable fun a => D (x.step a) := by
  simpa [hD.sup_truncated_density_eq_density] using Measurable.iSup fun N => hD.measurable_truncated_density_step N x

private theorem lintegral_truncated_density_eq_of_real (hD : IsLowerSemicontinuousSubmodular D) (N : ℕ) {x : Mri_100 L} {R : ℝ} (hx : filtration_level_condition x R) :
    ∫⁻ a, truncated_density D N (x.step a) = ENNReal.ofReal (∫ a, (truncated_density D N (x.step a)).toReal) := by
  rw [ofReal_integral_eq_lintegral_ofReal ((hD.truncated_density_controlled_submodular N).integrable_step_sub_indicator_2 hx)
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
  simp only [ENNReal.ofReal_toReal (hD.truncated_density_ne_top N _)]

theorem lintegral_step_subadditive (hD : IsLowerSemicontinuousSubmodular D) (hm : paired_integrals_eq_diagonal L = 1) {x y : Mri_100 L} {R : ℝ} (hx : filtration_level_condition x R)
    (hy : filtration_level_condition y R) : ∫⁻ a, D ((x ⊞₂ y).step a) ≤ (∫⁻ a, D (x.step a)) + ∫⁻ a, D (y.step a) := by
  have sup : ∫⁻ a, D ((x ⊞₂ y).step a) = ⨆ N, ∫⁻ a, truncated_density D N ((x ⊞₂ y).step a) := by
    rw [← lintegral_iSup (fun N => hD.measurable_truncated_density_step N _) fun _ _ h a => truncated_density_monotone D _ h]
    simp only [hD.sup_truncated_density_eq_density]
  rw [sup]
  refine iSup_le fun N => le_trans ?_
    (add_le_add (lintegral_mono fun a => truncated_density_le D N _) (lintegral_mono fun a => truncated_density_le D N _))
  rw [hD.lintegral_truncated_density_eq_of_real N hx, hD.lintegral_truncated_density_eq_of_real N hy, hD.lintegral_truncated_density_eq_of_real N (hx.filtration_sum_level_bound hy)]
  exact (ENNReal.ofReal_le_ofReal ((hD.truncated_density_controlled_submodular N).step_sum_integral_subadditive N.cast_nonneg hm hx hy)).trans
    ENNReal.ofReal_add_le

end IsLowerSemicontinuousSubmodular

end Ari_102.PrimeLocalAnalysis

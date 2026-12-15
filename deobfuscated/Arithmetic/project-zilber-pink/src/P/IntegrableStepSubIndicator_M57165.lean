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
  eventually_rank_ge : ∀ (x : ℕ → L) (y : L) (c : ℝ≥0∞), Tendsto (fun i => is_term_conditional_prod (x i) y) atTop (𝓝 0) →
    (∀ i, D (x i) ≤ c) → D y ≤ c
structure IsControlledSubmodular (N : ℝ) (f : L → ℝ) : Prop where
  bot : f ⊥ = 0
  top : f ⊤ = 0
  sub : ∀ x y, f (x ⊔ y) + f (x ⊓ y) ≤ f x + f y
  exists_eval_growth_lipschitz : ∀ x y, f x - f y ≤ N * is_term_conditional_prod x y
namespace IsControlledSubmodular
variable {N : ℝ} {f : L → ℝ} {x y : Mri_100 L} {R : ℝ}
private theorem antitone_step_penalized_value (hf : IsControlledSubmodular N f) (x : Mri_100 L) :
    Antitone fun a => f (x.step a) + N * val (x.step a) := fun a b h => by
  have := hf.exists_eval_growth_lipschitz (x.step b) (x.step a)
  rw [relative_value_eq_sub_of_le (x.anti h)] at this
  linarith
theorem measurable_step_comp (hf : IsControlledSubmodular N f) (x : Mri_100 L) : Measurable fun a => f (x.step a) := by
  convert (hf.antitone_step_penalized_value x).measurable.sub
    ((Antitone.measurable fun _ _ h => Con_101.val_mono (x.anti h)).const_mul N) using 1
  ext; simp
theorem step_composition_interval_integrable (hf : IsControlledSubmodular N f) (x : Mri_100 L) (a b : ℝ) :
    IntervalIntegrable (fun c => f (x.step c)) volume a b := by
  convert ((hf.antitone_step_penalized_value x).intervalIntegrable (a := a) (b := b)).sub
    ((interval_integrable_step_value x a b).const_mul N) using 1
  ext; simp
theorem support_step_subset (hf : IsControlledSubmodular N f) (hx : filtration_level_condition x R) :
    (Function.support fun a => f (x.step a)) ⊆ Ioc (-R) R := fun a ha =>
  ⟨lt_of_not_ge fun h => ha (by simp [hx.siegel_generator_step_of_le h, hf.top]),
    le_of_not_gt fun h => ha (by simp [hx.2 a h, hf.bot])⟩
theorem integrable_step_sub_indicator_2 (hf : IsControlledSubmodular N f) (hx : filtration_level_condition x R) : Integrable fun a => f (x.step a) :=
  (integrableOn_iff_integrable_of_support_subset (hf.support_step_subset hx)).1
    (hf.step_composition_interval_integrable x (-R) R).1
private theorem filtration_degree_neg_eq_neg_integral (hf : IsControlledSubmodular N f) (hx : filtration_level_condition x R) :
    filtration_degree (fun S => -f S) x = -∫ a, f (x.step a) := by
  have hi := hf.integrable_step_sub_indicator_2 hx
  rw [filtration_degree, ← intervalIntegral.integral_Iic_add_Ioi (b := 0) hi.integrableOn hi.integrableOn]
  simp [hf.top, integral_neg, add_comm]
private theorem integral_step_sub_le_dist (hf : IsControlledSubmodular N f) (hN : 0 ≤ N) (hm : paired_integrals_eq_diagonal L = 1)
    (hx : filtration_level_condition x R) (hy : filtration_level_condition y R) (h : ∀ a, x.step a ≤ y.step a) :
    |(∫ a, f (x.step a)) - ∫ a, f (y.step a)| ≤ N * dist y x := by
  have hR := hx.nonneg_of_invariant_approximation hm
  have e : ∀ z : Mri_100 L, filtration_level_condition z R → ∫ a, f (z.step a) = ∫ a in -R..R, f (z.step a) := by
    intro z hz
    rw [intervalIntegral.integral_of_le (by linarith),
      setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha =>
        Function.notMem_support.1 fun h' => ha (hf.support_step_subset hz h')]
  rw [e x hx, e y hy, ← intervalIntegral.integral_sub (hf.step_composition_interval_integrable x _ _)
    (hf.step_composition_interval_integrable y _ _)]
  have hI := (hf.step_composition_interval_integrable x (-R) R).sub (hf.step_composition_interval_integrable y (-R) R)
  have hV := ((interval_integrable_step_value y (-R) R).sub
    (interval_integrable_step_value x _ _)).const_mul N
  calc _ ≤ ∫ a in -R..R, N * (val (y.step a) - val (x.step a)) := by
        refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans
          (intervalIntegral.integral_mono_on (by linarith) hI.abs hV fun a _ => ?_)
        have h₂ := hf.exists_eval_growth_lipschitz (y.step a) (x.step a)
        rw [controlled_product_with_indicator_comm] at h₂
        rw [← relative_value_eq_sub_of_le (h a), abs_le]
        constructor <;> linarith [hf.exists_eval_growth_lipschitz (x.step a) (y.step a)]
    _ ≤ N * dist y x := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_step_difference_le_dist hm hR hx hy) hN
theorem step_sum_integral_subadditive (hf : IsControlledSubmodular N f) (hN : 0 ≤ N) (hm : paired_integrals_eq_diagonal L = 1) (hx : filtration_level_condition x R)
    (hy : filtration_level_condition y R) :
    ∫ a, f ((x ⊞₂ y).step a) ≤ (∫ a, f (x.step a)) + ∫ a, f (y.step a) := by
  have hR := hx.nonneg_of_invariant_approximation hm
  have key : ∀ δ (hδ : 0 < δ), ∫ a, f ((x ⊞₂ y).step a) ≤
      (∫ a, f (x.step a)) + (∫ a, f (y.step a)) + 4 * N * δ := fun δ hδ => by
    have differential_lie_comparison_sigma := hx.modular_transition hδ; have coordinate_exponent_2 := hy.modular_transition hδ
    have hc := filtration_degree_supermodular (fun S => -f S) (by simp [hf.bot])
      (fun a b => by linarith [hf.sub a b]) (hx.finite_range_modular_transition hδ) (hy.finite_range_modular_transition hδ)
    rw [filtration_degree_neg_eq_neg_integral hf differential_lie_comparison_sigma, filtration_degree_neg_eq_neg_integral hf coordinate_exponent_2, filtration_degree_neg_eq_neg_integral hf (differential_lie_comparison_sigma.filtration_sum_level_bound coordinate_exponent_2)] at hc
    have d : ∀ z : Mri_100 L, N * dist z (z.modular_transition δ 0 hδ) ≤ N * δ := fun z =>
      mul_le_mul_of_nonneg_left (by simpa [hm] using dist_discretization_le hδ z) hN
    have e₁ := hf.integral_step_sub_le_dist hN hm differential_lie_comparison_sigma (hx.indexed_presentation_estimate (by linarith)) (transition_step_zero_le hδ x)
    have e₂ := hf.integral_step_sub_le_dist hN hm coordinate_exponent_2 (hy.indexed_presentation_estimate (by linarith)) (transition_step_zero_le hδ y)
    have e₃ := hf.integral_step_sub_le_dist hN hm (differential_lie_comparison_sigma.filtration_sum_level_bound coordinate_exponent_2) ((hx.filtration_sum_level_bound hy).indexed_presentation_estimate (by linarith))
      (convolution_step_mono (transition_step_zero_le hδ x) (transition_step_zero_le hδ y))
    have d₃ := mul_le_mul_of_nonneg_left (dist_translate_scaled_sum x y (x.modular_transition δ 0 hδ) (y.modular_transition δ 0 hδ)) hN
    rw [abs_le] at e₁ e₂ e₃
    linarith [d x, d y]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := exists_pos_mul_lt hε (4 * N)
  linarith [key δ hδ]
end IsControlledSubmodular
def truncated_density (D : L → ℝ≥0∞) (N : ℕ) (x : L) : ℝ≥0∞ := ⨅ y, D y + ENNReal.ofReal (N * is_term_conditional_prod x y)
theorem truncated_density_le (D : L → ℝ≥0∞) (N : ℕ) (x : L) : truncated_density D N x ≤ D x :=
  (iInf_le (fun y => D y + ENNReal.ofReal (N * is_term_conditional_prod x y)) x).trans (by simp [controlled_product_self])
theorem truncated_density_monotone (D : L → ℝ≥0∞) (x : L) : Monotone fun N => truncated_density D N x := fun _ _ h =>
  iInf_mono fun y => add_le_add le_rfl
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) (controlled_product_nonneg_1 x y)))
theorem truncated_density_lipschitz (D : L → ℝ≥0∞) (N : ℕ) (x x' : L) :
    truncated_density D N x ≤ truncated_density D N x' + ENNReal.ofReal (N * is_term_conditional_prod x x') := by
  rw [truncated_density, truncated_density, ENNReal.iInf_add]
  refine iInf_mono fun y => ?_
  rw [add_assoc]
  refine add_le_add le_rfl ((ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le)
  rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith [symm_rel_triangle x x' y]) N.cast_nonneg
namespace IsLowerSemicontinuousSubmodular
variable {D : L → ℝ≥0∞}
theorem truncated_density_ne_top (hD : IsLowerSemicontinuousSubmodular D) (N : ℕ) (x : L) : truncated_density D N x ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [hD.bot, zero_add]; exact ENNReal.ofReal_ne_top)
    (iInf_le (fun y => D y + ENNReal.ofReal (N * is_term_conditional_prod x y)) ⊥)
private theorem truncated_density_submodular (hD : IsLowerSemicontinuousSubmodular D) (N : ℕ) (x x' : L) :
    truncated_density D N (x ⊔ x') + truncated_density D N (x ⊓ x') ≤ truncated_density D N x + truncated_density D N x' := by
  refine ENNReal.le_iInf_add_iInf fun y y' =>
    (add_le_add (iInf_le _ (y ⊔ y')) (iInf_le _ (y ⊓ y'))).trans ?_
  rw [add_add_add_comm, add_add_add_comm (D y), ← ENNReal.ofReal_add
    (mul_nonneg N.cast_nonneg (controlled_product_nonneg_1 _ _)) (mul_nonneg N.cast_nonneg (controlled_product_nonneg_1 _ _)),
    ← mul_add]
  refine add_le_add (hD.sub y y') ((ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (indicator_product_subadditivity x y x' y') N.cast_nonneg)).trans ?_)
  rw [mul_add]; exact ENNReal.ofReal_add_le
theorem truncated_density_controlled_submodular (hD : IsLowerSemicontinuousSubmodular D) (N : ℕ) : IsControlledSubmodular N fun x => (truncated_density D N x).toReal where
  bot := by simp only [le_zero_iff.1 ((truncated_density_le D N ⊥).trans_eq hD.bot), ENNReal.toReal_zero]
  top := by simp only [le_zero_iff.1 ((truncated_density_le D N ⊤).trans_eq hD.top), ENNReal.toReal_zero]
  sub a b := by
    have t := hD.truncated_density_ne_top N
    rw [← ENNReal.toReal_add (t _) (t _)]
    exact ENNReal.toReal_le_add (hD.truncated_density_submodular N a b) (t _) (t _)
  exists_eval_growth_lipschitz a b := by
    have h := ENNReal.toReal_le_add (truncated_density_lipschitz D N a b) (hD.truncated_density_ne_top N b)
      ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (mul_nonneg N.cast_nonneg (controlled_product_nonneg_1 a b))] at h
    linarith
theorem sup_truncated_density_eq_density (hD : IsLowerSemicontinuousSubmodular D) (x : L) : ⨆ N, truncated_density D N x = D x := by
  set c := ⨆ N, truncated_density D N x
  refine le_antisymm (iSup_le fun N => truncated_density_le D N x)
    (ENNReal.le_of_forall_pos_le_add fun ε hε hc => ?_)
  have := fun N : ℕ => iInf_lt_iff.1 ((le_iSup (fun N => truncated_density D N x) N).trans_lt
    (ENNReal.lt_add_right hc.ne (ENNReal.coe_ne_zero.2 hε.ne')))
  choose y hy using this
  refine hD.eventually_rank_ge y x _ ?_ fun N => le_self_add.trans (hy N).le
  refine squeeze_zero' (Eventually.of_forall fun N => controlled_product_nonneg_1 _ _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (c + ε).toReal)
  filter_upwards [eventually_gt_atTop 0] with N hN
  have h := (ENNReal.ofReal_lt_iff_lt_toReal (mul_nonneg N.cast_nonneg (controlled_product_nonneg_1 _ _))
    (ENNReal.add_ne_top.2 ⟨hc.ne, ENNReal.coe_ne_top⟩)).1
    (le_add_self.trans_lt (hy N))
  rw [controlled_product_with_indicator_comm, le_div_iff₀ (by positivity)]
  linarith
private theorem measurable_truncated_density_step (hD : IsLowerSemicontinuousSubmodular D) (N : ℕ) (x : Mri_100 L) :
    Measurable fun a => truncated_density D N (x.step a) := by
  simpa [ENNReal.ofReal_toReal, hD.truncated_density_ne_top] using
    ((hD.truncated_density_controlled_submodular N).measurable_step_comp x).ennreal_ofReal
theorem measurable_step_comp (hD : IsLowerSemicontinuousSubmodular D) (x : Mri_100 L) : Measurable fun a => D (x.step a) := by
  simpa only [hD.sup_truncated_density_eq_density] using Measurable.iSup fun N => hD.measurable_truncated_density_step N x
private theorem lintegral_truncated_density_eq_of_real (hD : IsLowerSemicontinuousSubmodular D) (N : ℕ) {x : Mri_100 L} {R : ℝ} (hx : filtration_level_condition x R) :
    ∫⁻ a, truncated_density D N (x.step a) = ENNReal.ofReal (∫ a, (truncated_density D N (x.step a)).toReal) := by
  rw [ofReal_integral_eq_lintegral_ofReal ((hD.truncated_density_controlled_submodular N).integrable_step_sub_indicator_2 hx)
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
  simp [ENNReal.ofReal_toReal, hD.truncated_density_ne_top]
theorem lintegral_step_subadditive (hD : IsLowerSemicontinuousSubmodular D) (hm : paired_integrals_eq_diagonal L = 1) {x y : Mri_100 L} {R : ℝ}
    (hx : filtration_level_condition x R) (hy : filtration_level_condition y R) :
    ∫⁻ a, D ((x ⊞₂ y).step a) ≤ (∫⁻ a, D (x.step a)) + ∫⁻ a, D (y.step a) := by
  have e : ∀ z : Mri_100 L, ∫⁻ a, D (z.step a) = ⨆ N, ∫⁻ a, truncated_density D N (z.step a) := fun z => by
    simp_rw [← hD.sup_truncated_density_eq_density]
    exact lintegral_iSup (fun N => hD.measurable_truncated_density_step N z) fun N M h a => truncated_density_monotone D _ h
  rw [e, e, e]
  refine iSup_le fun N => le_trans ?_ (add_le_add (le_iSup _ N) (le_iSup _ N))
  rw [hD.lintegral_truncated_density_eq_of_real N (hx.filtration_sum_level_bound hy), hD.lintegral_truncated_density_eq_of_real N hx, hD.lintegral_truncated_density_eq_of_real N hy]
  exact (ENNReal.ofReal_le_ofReal
    ((hD.truncated_density_controlled_submodular N).step_sum_integral_subadditive (Nat.cast_nonneg N) hm hx hy)).trans ENNReal.ofReal_add_le
end IsLowerSemicontinuousSubmodular

end Ari_102.PrimeLocalAnalysis

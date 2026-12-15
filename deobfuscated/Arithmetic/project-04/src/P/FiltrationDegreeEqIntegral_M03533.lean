module

public import P.FiltrationDegreeEqIntegral_M45105
public import P.FiltrationDegreeResidual_M68759

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
namespace Mri_100
open MetricCone Con_101
variable {L : Type*} [CompleteValuedLattice L] {χ ψ : L → ℝ} {x y : Mri_100 L}

def cell_scale_weight (χ : L → ℝ) (x : Mri_100 L) (a : ℝ) : ℝ := χ (x.step a) - if a ≤ 0 then χ ⊤ else 0

theorem filtration_degree_eq_integral (int : Integrable (cell_scale_weight χ x)) : filtration_degree χ x = ∫ a, cell_scale_weight χ x a :=
  filtration_degree_eq_integral_2 int

theorem filtration_degree_zero (h₀ : χ ⊥ = 0) : filtration_degree χ (0 : Mri_100 L) = 0 := by rw [← residual_bot, filtration_degree_residual h₀, h₀]

theorem filtration_degree_const_mul (c : ℝ) (χ : L → ℝ) (x : Mri_100 L) : filtration_degree (fun S => c * χ S) x = c * filtration_degree χ x := by
  simp only [filtration_degree, ← mul_sub, integral_const_mul, mul_add]

private theorem integral_div_of_scale_invariant {s : Set ℝ} (hs : MeasurableSet s) {t : ℝ} (ht : 0 < t)
    (der_100 : ∀ a, a / t ∈ s ↔ a ∈ s) (f : ℝ → ℝ) : ∫ a in s, f (a / t) = t * ∫ a in s, f a := by
  classical
  rw [← integral_indicator hs, ← integral_indicator hs, ← smul_eq_mul, ← abs_of_pos ht,
    ← Measure.integral_comp_div, abs_of_pos ht]
  exact integral_congr_ae (.of_forall fun a => by simp only [indicator_apply, der_100])

theorem filtration_degree_smul (h₀ : χ ⊥ = 0) (t : ℝ≥0) (x : Mri_100 L) : filtration_degree χ (t • x) = t * filtration_degree χ x := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [MetricCone.nnreal_zero_smul, filtration_degree_zero h₀, NNReal.coe_zero, zero_mul]
  have pos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
  simp only [filtration_degree, smul_step_bounds ht, mul_add]
  rw [integral_div_of_scale_invariant measurableSet_Ioi pos (fun a => by simp [div_pos_iff_of_pos_right pos])
      fun a => χ (x.step a),
    integral_div_of_scale_invariant measurableSet_Iic pos (fun a => by simp [div_le_iff₀ pos]) fun a => χ (x.step a) - χ ⊤]

theorem lintegral_step_smul {ε : L → ℝ≥0∞} (h₀ : ε ⊥ = 0) (h₁ : ε ⊤ = 0) (t : ℝ≥0) (x : Mri_100 L) :
    ∫⁻ a, ε ((t • x).step a) = t * ∫⁻ a, ε (x.step a) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [zero_step, apply_ite ε, h₀, h₁]
  have ht' : (t : ℝ)⁻¹ ≠ 0 := by simpa
  have := lintegral_map_equiv (μ := volume) (fun a => ε (x.step a)) (MeasurableEquiv.mulRight₀ _ ht')
  rw [MeasurableEquiv.coe_mulRight₀, Real.map_volume_mul_right ht', lintegral_smul_measure, inv_inv,
    abs_of_nonneg t.coe_nonneg, ENNReal.ofReal_coe_nnreal, smul_eq_mul] at this
  simp only [smul_step_bounds ht, div_eq_mul_inv, this]

theorem filtration_degree_sub_le {C : ℝ} (hC : 0 ≤ C) (exists_eval_growth_lipschitz : ∀ S T, χ S - χ T ≤ C * is_term_conditional_prod S T)
    (hx : Integrable (cell_scale_weight χ x)) (hy : Integrable (cell_scale_weight χ y)) :
    filtration_degree χ x - filtration_degree χ y ≤ C * √(paired_integrals_eq_diagonal L) * dist x y := by
  rw [filtration_degree_eq_integral hx, filtration_degree_eq_integral hy, ← integral_sub hx hy, mul_assoc]
  refine (integral_mono (hx.sub hy) ((integrable_step_distance_bound x y).1.const_mul C) fun a => ?_).trans ?_
  · simpa only [Pi.sub_apply, cell_scale_weight, sub_sub_sub_cancel_right] using exists_eval_growth_lipschitz _ _
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integrable_step_distance_bound x y).2 hC

theorem _root_.Ari_102.Con_101.sub_le_controlled_product {C : ℝ} (pairing_bound_of_filtration_level : ∀ S T, T ≤ S → |χ S - χ T| ≤ C * (val S - val T))
    (S T : L) : χ S - χ T ≤ C * is_term_conditional_prod S T := by
  have h₁ := (abs_le.1 (pairing_bound_of_filtration_level S (S ⊓ T) inf_le_left)).2
  have h₂ := (abs_le.1 (pairing_bound_of_filtration_level T (S ⊓ T) inf_le_right)).1
  rw [distance_eq_val_sub_meet]
  linarith

theorem filtration_degree_of_step_bounds {lo hi : ℝ → ℝ} (mea_102 : Measurable fun a => χ (x.step a))
    (hlo : Integrable fun a => lo a - if a ≤ 0 then χ ⊤ else 0)
    (hhi : Integrable fun a => hi a - if a ≤ 0 then χ ⊤ else 0)
    (le : ∀ a, lo a ≤ χ (x.step a) ∧ χ (x.step a) ≤ hi a) : Integrable (cell_scale_weight χ x) :=
  integrable_of_le_of_le (mea_102.sub (Measurable.ite measurableSet_Iic measurable_const
    measurable_const)).aestronglyMeasurable (.of_forall fun a => sub_le_sub_right (le a).1 _)
    (.of_forall fun a => sub_le_sub_right (le a).2 _) hlo hhi

theorem prime_weight_mem_interval (A : ℝ≥0) (x : Mri_100 L) : x.prime_weight_bound_of_uniform_estimate A ∈ Icc (x ⊓ 0) (x ⊔ 0) := by
  refine ⟨fun a => ?_, fun a => ?_⟩
  · rw [truncated_filtration_step, step_inf_eq_bot_of_positive_sum, zero_step]
    split_ifs <;> first | exact le_top | exact inf_le_left | exact inf_le_right | linarith [A.coe_nonneg]
  · rw [truncated_filtration_step, sup_step, zero_step]
    split_ifs <;> first | exact bot_le | exact le_sup_left | exact le_sup_right | linarith [A.coe_nonneg]

end Mri_100
end Ari_102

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

theorem filtration_degree_eq_integral (int : Integrable (cell_scale_weight χ x)) :
    filtration_degree χ x = ∫ a, cell_scale_weight χ x a :=
  filtration_degree_eq_integral_2 int

theorem filtration_degree_zero (h₀ : χ ⊥ = 0) : filtration_degree χ (0 : Mri_100 L) = 0 := by
  rw [filtration_degree, setIntegral_eq_zero_of_forall_eq_zero fun a ha => ?_,
    setIntegral_eq_zero_of_forall_eq_zero fun a ha => ?_, add_zero]
  · simp [zero_step, mem_Iic.1 ha]
  · simp [zero_step, not_le.2 (mem_Ioi.1 ha), h₀]

theorem filtration_degree_const_mul (c : ℝ) (χ : L → ℝ) (x : Mri_100 L) :
    filtration_degree (fun S => c * χ S) x = c * filtration_degree χ x := by
  simp only [filtration_degree, ← mul_sub, integral_const_mul, mul_add]

private theorem integral_div_of_scale_invariant {s : Set ℝ} (hs : MeasurableSet s) {t : ℝ} (ht : 0 < t)
    (der_100 : ∀ a, a / t ∈ s ↔ a ∈ s) (f : ℝ → ℝ) : ∫ a in s, f (a / t) = t * ∫ a in s, f a := by
  have e : (s.indicator fun a => f (a / t)) = fun a => s.indicator f (a / t) := by
    ext a
    by_cases h : a ∈ s <;> simp [indicator, h, der_100]
  rw [← integral_indicator hs, ← integral_indicator hs, e, Measure.integral_comp_div, abs_of_pos ht,
    smul_eq_mul]

theorem filtration_degree_smul (h₀ : χ ⊥ = 0) (t : ℝ≥0) (x : Mri_100 L) :
    filtration_degree χ (t • x) = t * filtration_degree χ x := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [filtration_degree_zero h₀]
  have ht' : (0 : ℝ) < t := by positivity
  simp only [filtration_degree, smul_step_bounds ht]
  rw [integral_div_of_scale_invariant measurableSet_Ioi ht'
      (fun a => by simp [lt_div_iff₀ ht']) (fun a => χ (x.step a)),
    integral_div_of_scale_invariant measurableSet_Iic ht'
      (fun a => by simp [div_le_iff₀ ht']) (fun a => χ (x.step a) - χ ⊤),
    mul_add]

theorem lintegral_step_smul {ε : L → ℝ≥0∞} (h₀ : ε ⊥ = 0) (h₁ : ε ⊤ = 0) (t : ℝ≥0) (x : Mri_100 L) :
    ∫⁻ a, ε ((t • x).step a) = t * ∫⁻ a, ε (x.step a) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [zero_step, apply_ite ε, h₀, h₁]
  have ht' : (t : ℝ)⁻¹ ≠ 0 := inv_ne_zero (NNReal.coe_ne_zero.2 ht)
  have e := lintegral_map_equiv (fun a => ε (x.step a)) (MeasurableEquiv.mulRight₀ _ ht')
    (μ := volume)
  rw [show ⇑(MeasurableEquiv.mulRight₀ _ ht') = (· * (t : ℝ)⁻¹) from rfl,
    Real.map_volume_mul_right ht', lintegral_smul_measure, inv_inv] at e
  simpa [smul_step_bounds ht, div_eq_mul_inv] using e.symm

theorem filtration_degree_sub_le {C : ℝ} (hC : 0 ≤ C) (exists_eval_growth_lipschitz : ∀ S T, χ S - χ T ≤ C * is_term_conditional_prod S T)
    (hx : Integrable (cell_scale_weight χ x)) (hy : Integrable (cell_scale_weight χ y)) :
    filtration_degree χ x - filtration_degree χ y ≤ C * √(paired_integrals_eq_diagonal L) * dist x y := by
  rw [filtration_degree_eq_integral hx, filtration_degree_eq_integral hy, ← integral_sub hx hy]
  have hd := integrable_step_distance_bound x y
  calc _ ≤ ∫ a, C * is_term_conditional_prod (x.step a) (y.step a) :=
        integral_mono (hx.sub hy) (hd.1.const_mul C) fun a => by
          simp only [cell_scale_weight, Pi.sub_apply]; linarith [exists_eval_growth_lipschitz (x.step a) (y.step a)]
    _ ≤ _ := by rw [integral_const_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left hd.2 hC

theorem _root_.Ari_102.Con_101.sub_le_controlled_product {C : ℝ}
    (pairing_bound_of_filtration_level : ∀ S T, T ≤ S → |χ S - χ T| ≤ C * (val S - val T)) (S T : L) :
    χ S - χ T ≤ C * is_term_conditional_prod S T := by
  have hm : C * _ = C * _ := congrArg (C * ·) (Con_101.sym_101 S T)
  rw [is_term_conditional_prod]
  linarith [pairing_bound_of_filtration_level S (S ⊓ T) inf_le_left, pairing_bound_of_filtration_level T (S ⊓ T) inf_le_right,
    le_abs_self (χ S - χ (S ⊓ T)), neg_abs_le (χ T - χ (S ⊓ T))]

theorem filtration_degree_of_step_bounds {lo hi : ℝ → ℝ} (mea_102 : Measurable fun a => χ (x.step a))
    (hlo : Integrable fun a => lo a - if a ≤ 0 then χ ⊤ else 0)
    (hhi : Integrable fun a => hi a - if a ≤ 0 then χ ⊤ else 0)
    (le : ∀ a, lo a ≤ χ (x.step a) ∧ χ (x.step a) ≤ hi a) : Integrable (cell_scale_weight χ x) := by
  refine integrable_of_le_of_le (mea_102.sub (Measurable.ite measurableSet_Iic measurable_const
    measurable_const)).aestronglyMeasurable (.of_forall fun a => ?_) (.of_forall fun a => ?_)
    hlo hhi
  all_goals simp only [cell_scale_weight]; linarith [le a]

theorem prime_weight_mem_interval (A : ℝ≥0) (x : Mri_100 L) : x.prime_weight_bound_of_uniform_estimate A ∈ Icc (x ⊓ 0) (x ⊔ 0) := by
  refine ⟨fun a => ?_, fun a => ?_⟩ <;> simp only [step_inf_eq_bot_of_positive_sum, sup_step, zero_step, truncated_filtration_step] <;>
    split_ifs <;> first
      | exact le_top | exact bot_le | exact inf_le_left | exact le_sup_left
      | (exfalso; linarith [A.coe_nonneg]) | simp

end Mri_100
end Ari_102

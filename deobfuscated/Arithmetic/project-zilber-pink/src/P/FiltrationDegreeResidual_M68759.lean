module

public import P.FiltrationSumProjection_M65838

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
namespace Mri_100
variable {L : Type*} [CompleteValuedLattice L] {x : Mri_100 L}

theorem filtration_degree_residual {χ : L → ℝ} (h₀ : χ ⊥ = 0) (S : L) : filtration_degree χ (algebraic_independent_of_adjoin_eq_top S) = χ S := by
  have e1 : EqOn (fun a => χ ((algebraic_independent_of_adjoin_eq_top S).step a)) ((Ioc 0 1).indicator fun _ => χ S) (Ioi 0) :=
    fun a (ha : 0 < a) => by by_cases h : a ≤ 1 <;> simp [single_step_apply, indicator, ha, ha.not_ge, h, h₀]
  have e2 : ∫ a in Iic (0:ℝ), (χ ((algebraic_independent_of_adjoin_eq_top S).step a) - χ ⊤) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun a ha => by rw [step_eq_top_of_nonpos S ha, sub_self]
  rw [filtration_degree, e2, setIntegral_congr_fun measurableSet_Ioi e1,
    setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self]
  simp

theorem filtration_degree_pullback {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (wed_100 : ∀ a, val (f a) = val a)
    (ht : f ⊤ = ⊤) (χ : L' → ℝ) (x : Mri_100 L) :
    filtration_degree χ (ultraproduct_order_hom_transfer f wed_100 ht x) = filtration_degree (fun S => χ (f S)) x := by
  simp only [filtration_degree, map_filtration_step, ht]

theorem finite_step_range_of_transfer {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (wed_100 : ∀ a, val (f a) = val a)
    (ht : f ⊤ = ⊤) (hx : (range x.step).Finite) : (range (ultraproduct_order_hom_transfer f wed_100 ht x).step).Finite :=
  (hx.image f).subset <| range_subset_iff.2 fun a =>
    ⟨_, mem_range_self a, (map_filtration_step f wed_100 ht x a).symm⟩

variable (hx : (range x.step).Finite)
include hx

private theorem measurable_comp_finite_step (χ : L → ℝ) : Measurable fun a => χ (x.step a) := by
  intro t _
  have e : (fun a => χ (x.step a)) ⁻¹' t = ⋃ v ∈ {v ∈ range x.step | χ v ∈ t}, x.step ⁻¹' {v} := by
    ext a
    simp
  exact e ▸ (hx.subset (sep_subset _ _)).measurableSet_biUnion fun v _ =>
    (ordConnected_singleton.preimage_anti x.anti).measurableSet

theorem integrable_on_step (χ : L → ℝ) {s : Set ℝ} (hs : volume s ≠ ∞) :
    IntegrableOn (fun a => χ (x.step a)) s := by
  obtain ⟨M, hM⟩ := (hx.image fun v => ‖χ v‖).bddAbove
  exact Measure.integrableOn_of_bounded hs (measurable_comp_finite_step hx χ).aestronglyMeasurable
    (M := M) (Eventually.of_forall fun a => hM ⟨_, mem_range_self a, rfl⟩)

theorem step_integrable_on_positive_ray {χ : L → ℝ} (h₀ : χ ⊥ = 0) :
    IntegrableOn (fun a => χ (x.step a)) (Ioi 0) := by
  obtain ⟨R, hR⟩ := exists_bound_of_finite_step_range hx
  exact (integrable_on_step hx χ (s := Ioc 0 R) measure_Ioc_lt_top.ne)
    |>.of_forall_sdiff_eq_zero measurableSet_Ioi fun a ⟨ha, h⟩ => by
      rw [hR.high a (not_le.1 fun h' => h ⟨ha, h'⟩), h₀]

theorem centered_step_integrable_on_negative_ray (χ : L → ℝ) : IntegrableOn (fun a => χ (x.step a) - χ ⊤) (Iic 0) := by
  obtain ⟨R, hR⟩ := exists_bound_of_finite_step_range hx
  exact (integrable_on_step hx (fun S => χ S - χ ⊤) (s := Ioc (-(R:ℝ)) 0)
    measure_Ioc_lt_top.ne).of_forall_sdiff_eq_zero measurableSet_Iic fun a ⟨ha, h⟩ => by
      rw [hR.low a (not_lt.1 fun h' => h ⟨h', ha⟩), sub_self]

private theorem filtration_degree_add {χ ψ : L → ℝ} (h₀ : χ ⊥ = 0) (h₀' : ψ ⊥ = 0) :
    filtration_degree (fun S => χ S + ψ S) x = filtration_degree χ x + filtration_degree ψ x := by
  simp only [filtration_degree, add_sub_add_comm]
  rw [integral_add (step_integrable_on_positive_ray hx h₀) (step_integrable_on_positive_ray hx h₀'),
    integral_add (centered_step_integrable_on_negative_ray hx χ) (centered_step_integrable_on_negative_ray hx ψ)]
  ring

theorem filtration_degree_sub {χ ψ : L → ℝ} (h₀ : χ ⊥ = 0) (h₀' : ψ ⊥ = 0) :
    filtration_degree (fun S => χ S - ψ S) x = filtration_degree χ x - filtration_degree ψ x := by
  rw [eq_sub_iff_add_eq, ← filtration_degree_add hx (by simp [h₀, h₀']) h₀']
  simp

theorem filtration_degree_sum {ι : Type*} (s : Finset ι) {χ : ι → L → ℝ} (h₀ : ∀ i, χ i ⊥ = 0) :
    filtration_degree (fun S => ∑ i ∈ s, χ i S) x = ∑ i ∈ s, filtration_degree (χ i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [filtration_degree]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, ← ih]
    exact filtration_degree_add hx (h₀ i) (by simp [h₀])

theorem filtration_degree_eq_integral_1 {χ : L → ℝ} (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    filtration_degree χ x = ∫ a, χ (x.step a) := by
  simp only [filtration_degree, h₁, sub_zero]
  rw [add_comm]
  exact intervalIntegral.integral_Iic_add_Ioi (by simpa [h₁] using centered_step_integrable_on_negative_ray hx χ)
    (step_integrable_on_positive_ray hx h₀)

theorem filtration_degree_mono {χ ψ : L → ℝ} (h₀ : χ ⊥ = 0) (h₀' : ψ ⊥ = 0) (h₁ : χ ⊤ = ψ ⊤)
    (le : ∀ a, χ (x.step a) ≤ ψ (x.step a)) : filtration_degree χ x ≤ filtration_degree ψ x := by
  simp only [filtration_degree, ← h₁]
  exact add_le_add
    (setIntegral_mono (step_integrable_on_positive_ray hx h₀) (step_integrable_on_positive_ray hx h₀') le)
    (setIntegral_mono (centered_step_integrable_on_negative_ray hx χ) (h₁ ▸ centered_step_integrable_on_negative_ray hx ψ)
      fun a => sub_le_sub_right (le a) _)

end Mri_100
end Ari_102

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
  have pos : ∫ a in Ioi (0 : ℝ), χ ((algebraic_independent_of_adjoin_eq_top S).step a) = ∫ _ in Ioc (0 : ℝ) 1, χ S := by
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      fun a ha => ?_).trans (setIntegral_congr_fun measurableSet_Ioc fun a ha => ?_)
    · rw [step_eq_bot_of_one_lt S (not_le.1 fun h => ha.2 ⟨ha.1, h⟩), h₀]
    · rw [step_indicator S ha.1 ha.2]
  have neg : ∫ a in Iic (0 : ℝ), (χ ((algebraic_independent_of_adjoin_eq_top S).step a) - χ ⊤) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun a ha => by rw [step_eq_top_of_nonpos S ha, sub_self]
  rw [filtration_degree, pos, neg]
  simp

theorem filtration_degree_pullback {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (wed_100 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
    (χ : L' → ℝ) (x : Mri_100 L) : filtration_degree χ (ultraproduct_order_hom_transfer f wed_100 ht x) = filtration_degree (fun S => χ (f S)) x := by
  simp only [filtration_degree, map_filtration_step, ht]

theorem finite_step_range_of_transfer {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (wed_100 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
    (hx : (range x.step).Finite) : (range (ultraproduct_order_hom_transfer f wed_100 ht x).step).Finite :=
  (hx.image f).subset (range_subset_iff.2 fun a => mem_image_of_mem f (mem_range_self a))

variable (hx : (range x.step).Finite)
include hx

theorem integrable_on_step (χ : L → ℝ) {s : Set ℝ} (hs : volume s ≠ ∞) :
    IntegrableOn (fun a => χ (x.step a)) s := by
  classical
  have split : (fun a => χ (x.step a)) = fun a => ∑ S ∈ hx.toFinset, (x.step ⁻¹' {S}).indicator (fun _ => χ S) a := by
    funext a
    rw [Finset.sum_eq_single (x.step a) (fun S _ hS => indicator_of_notMem (fun h => hS h.symm) _) (by simp),
      indicator_of_mem (by exact rfl)]
  rw [split]
  exact integrable_finsetSum _ fun S _ => (integrableOn_const hs).indicator
    (ordConnected_singleton.preimage_anti x.anti).measurableSet

theorem step_integrable_on_positive_ray {χ : L → ℝ} (h₀ : χ ⊥ = 0) : IntegrableOn (fun a => χ (x.step a)) (Ioi 0) := by
  obtain ⟨R, hR⟩ := exists_bound_of_finite_step_range hx
  refine (integrable_on_step hx χ (s := Ioc 0 R) measure_Ioc_lt_top.ne).of_forall_sdiff_eq_zero
    measurableSet_Ioi fun a ha => ?_
  rw [hR.high a (not_le.1 fun h => ha.2 ⟨ha.1, h⟩), h₀]

theorem centered_step_integrable_on_negative_ray (χ : L → ℝ) : IntegrableOn (fun a => χ (x.step a) - χ ⊤) (Iic 0) := by
  obtain ⟨R, hR⟩ := exists_bound_of_finite_step_range hx
  refine (integrable_on_step hx (fun S => χ S - χ ⊤) (s := Ioc (-(R : ℝ)) 0)
    measure_Ioc_lt_top.ne).of_forall_sdiff_eq_zero measurableSet_Iic fun a ha => ?_
  rw [hR.low a (not_lt.1 fun h => ha.2 ⟨h, ha.1⟩), sub_self]

theorem filtration_degree_sub {χ ψ : L → ℝ} (h₀ : χ ⊥ = 0) (h₀' : ψ ⊥ = 0) :
    filtration_degree (fun S => χ S - ψ S) x = filtration_degree χ x - filtration_degree ψ x := by
  simp only [filtration_degree, sub_sub_sub_comm (χ _) (ψ _) (χ ⊤)]
  rw [integral_sub (step_integrable_on_positive_ray hx h₀) (step_integrable_on_positive_ray hx h₀'),
    integral_sub (centered_step_integrable_on_negative_ray hx χ) (centered_step_integrable_on_negative_ray hx ψ)]
  ring

theorem filtration_degree_sum {ι : Type*} (s : Finset ι) {χ : ι → L → ℝ} (h₀ : ∀ i, χ i ⊥ = 0) :
    filtration_degree (fun S => ∑ i ∈ s, χ i S) x = ∑ i ∈ s, filtration_degree (χ i) x := by
  simp only [filtration_degree, ← Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [integral_finsetSum _ fun i _ => step_integrable_on_positive_ray hx (h₀ i),
    integral_finsetSum _ fun i _ => centered_step_integrable_on_negative_ray hx (χ i)]

theorem filtration_degree_eq_integral_1 {χ : L → ℝ} (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) : filtration_degree χ x = ∫ a, χ (x.step a) := by
  rw [← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) (integrable_comp_step_1 hx χ h₀ h₁), compl_Ioi, filtration_degree]
  simp only [h₁, sub_zero]

theorem filtration_degree_mono {χ ψ : L → ℝ} (h₀ : χ ⊥ = 0) (h₀' : ψ ⊥ = 0) (h₁ : χ ⊤ = ψ ⊤)
    (le : ∀ a, χ (x.step a) ≤ ψ (x.step a)) : filtration_degree χ x ≤ filtration_degree ψ x := by
  rw [← sub_nonneg, ← filtration_degree_sub hx h₀' h₀, filtration_degree_eq_integral_1 hx (by rw [h₀, h₀', sub_zero]) (by rw [h₁, sub_self])]
  exact integral_nonneg fun a => sub_nonneg.2 (le a)

end Mri_100
end Ari_102

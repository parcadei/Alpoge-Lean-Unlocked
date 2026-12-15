module
public import P.SumFiberMass_M56912
public import P.ExistsSmallLogParameters_M76293

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1.FiniteLogSum_1
open Finset Real
open scoped Classical

variable {Ω β : Type}

theorem binary_cross_entropy_sum (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) (B : Ω → Prop) (Y : Ω → β) (q : β → ℝ)
    (hq : ∀ y, 0 < q y ∧ q y < 1) :
    μ.joint_information B Y ≤ ∑ y ∈ μ.supp.image Y, ((μ.analytic_component_size fun ω => B ω ∧ Y ω = y) * -Real.log (q y) +
      (μ.analytic_component_size fun ω => ¬ B ω ∧ Y ω = y) * -Real.log (1 - q y)) := by
  unfold AdicLiftingConditions.joint_information
  rw [FiniteEnumeration_11.binary_joint_entropy]
  unfold AdicLiftingConditions.exists_uniform_residue_bound
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  have hsplit := FiniteEnumeration_11.event_measure_partition μ B (fun ω => Y ω = y)
  have ha : 0 ≤ μ.analytic_component_size fun ω => B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  have hb : 0 ≤ μ.analytic_component_size fun ω => ¬ B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  rw [← hsplit]
  exact ExponentialEstimates.entropy_le_cross_entropy ha hb (hq y).1 (hq y).2

theorem sum_fiber_mass_mul (μ : AdicLiftingConditions Ω) (E : Ω → Prop) (Y : Ω → β) (f : β → ℝ) :
    ∑ y ∈ μ.supp.image Y, (μ.analytic_component_size fun ω => E ω ∧ Y ω = y) * f y = ∑ ω ∈ μ.supp with E ω, μ.w ω * f (Y ω) := by
  unfold AdicLiftingConditions.analytic_component_size
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (s := μ.supp.filter E) (t := μ.supp.image Y) (g := Y)
    (fun ω hω => Finset.mem_image_of_mem Y (Finset.mem_filter.mp hω).1)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.filter_filter]
  refine Finset.sum_congr rfl fun ω hω => ?_
  simp only [Finset.mem_filter] at hω
  rw [hω.2.2]

theorem joint_information_le_cross_entropy (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) (B : Ω → Prop) (Y : Ω → β) (q : β → ℝ)
    (hq : ∀ y, 0 < q y ∧ q y < 1) :
    μ.joint_information B Y ≤ μ.adic_integral fun ω => if B ω then -Real.log (q (Y ω)) else -Real.log (1 - q (Y ω)) := by
  refine (binary_cross_entropy_sum μ hμ B Y q hq).trans_eq ?_
  rw [Finset.sum_add_distrib, sum_fiber_mass_mul μ B Y (fun y => -Real.log (q y)),
    sum_fiber_mass_mul μ (fun ω => ¬ B ω) Y (fun y => -Real.log (1 - q y))]
  unfold AdicLiftingConditions.adic_integral
  rw [← Finset.sum_filter_add_sum_filter_not μ.supp B]
  congr 1 <;> refine Finset.sum_congr (by ext; simp) fun ω hω => ?_ <;> simp only [Finset.mem_filter] at hω <;> simp [hω.2]

end Corollaries_1.SumProduct_1.FiniteLogSum_1

module
public import P.ValuationPowDegreeLeOfTotalDegreeLe_M77800

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1.AdicLifting
open Finset
open scoped Classical

variable {Ω₁ Ω₂ : Type}

theorem product_probability_sum_right (μ₁ : AdicLiftingConditions Ω₁) (μ₂ : AdicLiftingConditions Ω₂) (E : Ω₁ × Ω₂ → Prop) :
    (μ₁.witt_filtration_finset_prod μ₂).analytic_component_size E = ∑ ω₂ ∈ μ₂.supp, μ₂.w ω₂ * μ₁.analytic_component_size fun ω₁ => E (ω₁, ω₂) := by
  unfold AdicLiftingConditions.analytic_component_size AdicLiftingConditions.witt_filtration_finset_prod
  simp only
  rw [sum_filter, sum_product_right]
  refine sum_congr rfl fun ω₂ _ => ?_
  rw [sum_filter, mul_sum]
  refine sum_congr rfl fun ω₁ _ => ?_
  split_ifs <;> ring

theorem exists_large_fiber_of_product (μ₁ : AdicLiftingConditions Ω₁) (μ₂ : AdicLiftingConditions Ω₂) (h₂ : μ₂.adic_lifting_property) (E : Ω₁ × Ω₂ → Prop) {κ : ℝ}
    (h : κ ≤ (μ₁.witt_filtration_finset_prod μ₂).analytic_component_size E) : ∃ ω₂ ∈ μ₂.supp, κ ≤ μ₁.analytic_component_size fun ω₁ => E (ω₁, ω₂) := by
  by_contra eva_108
  push Not at eva_108
  rw [product_probability_sum_right] at h
  have hsum : ∑ ω₂ ∈ μ₂.supp, μ₂.w ω₂ * ((μ₁.analytic_component_size fun ω₁ => E (ω₁, ω₂)) - κ) = 0 := by
    refine le_antisymm ?_ ?_
    · exact sum_nonpos fun ω₂ hω₂ => mul_nonpos_of_nonneg_of_nonpos (h₂.1 ω₂) (by linarith [eva_108 ω₂ hω₂])
    · have : ∑ ω₂ ∈ μ₂.supp, μ₂.w ω₂ * ((μ₁.analytic_component_size fun ω₁ => E (ω₁, ω₂)) - κ) =
          (∑ ω₂ ∈ μ₂.supp, μ₂.w ω₂ * μ₁.analytic_component_size fun ω₁ => E (ω₁, ω₂)) - κ * ∑ ω₂ ∈ μ₂.supp, μ₂.w ω₂ := by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun _ _ => by ring
      rw [this, h₂.2]
      linarith
  have house_zero_2 := (sum_eq_zero_iff_of_nonpos fun ω₂ hω₂ =>
    mul_nonpos_of_nonneg_of_nonpos (h₂.1 ω₂) (by linarith [eva_108 ω₂ hω₂])).1 hsum
  have hw : ∀ ω₂ ∈ μ₂.supp, μ₂.w ω₂ = 0 := fun ω₂ hω₂ => by
    rcases mul_eq_zero.1 (house_zero_2 ω₂ hω₂) with h0 | h0
    · exact h0
    · linarith [eva_108 ω₂ hω₂]
  have := h₂.2
  rw [sum_eq_zero hw] at this
  norm_num at this

end Corollaries_1.SumProduct_1.AdicLifting

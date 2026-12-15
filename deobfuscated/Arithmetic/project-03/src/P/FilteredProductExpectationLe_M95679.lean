module
public import P.ValuationPowDegreeLeOfTotalDegreeLe_M77800

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1.FinsetImage
open Finset
open scoped Classical

variable {Ω₁ Ω₂ h_arg_3901 : Type}

theorem filtered_product_expectation_le (A : Finset Ω₁) (B : Finset Ω₂) (C : Finset h_arg_3901) (hB : B.Nonempty)
    (E : Ω₁ → Ω₂ → h_arg_3901 → Prop) : ∃ b₀ ∈ B, (AdicLiftingConditions.exists_uniform_eventual_bound (A ×ˢ B ×ˢ C)).analytic_component_size (fun ω => E ω.1 ω.2.1 ω.2.2) ≤
      (AdicLiftingConditions.exists_uniform_eventual_bound (A ×ˢ B ×ˢ C)).analytic_component_size (fun ω => E ω.1 b₀ ω.2.2) := by
  set g : Ω₂ → ℝ := fun b => ∑ a ∈ A, ∑ c ∈ C, if E a b c then (1 : ℝ) else 0 with hg
  obtain ⟨b₀, hb₀, hmax⟩ := B.exists_max_image g hB
  refine ⟨b₀, hb₀, ?_⟩
  have key : ∀ F : Ω₁ → Ω₂ → h_arg_3901 → Prop, (AdicLiftingConditions.exists_uniform_eventual_bound (A ×ˢ B ×ˢ C)).analytic_component_size (fun ω => F ω.1 ω.2.1 ω.2.2) =
      (∑ b ∈ B, ∑ a ∈ A, ∑ c ∈ C, if F a b c then (1 : ℝ) else 0) * (1 / #(A ×ˢ B ×ˢ C)) := by
    intro F
    simp only [AdicLiftingConditions.analytic_component_size, AdicLiftingConditions.exists_uniform_eventual_bound, sum_filter, sum_product]
    rw [sum_comm, sum_mul]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun c _ => ?_
    split_ifs <;> simp
  rw [key E, key fun a _ c => E a b₀ c]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc ∑ b ∈ B, ∑ a ∈ A, ∑ c ∈ C, (if E a b c then (1 : ℝ) else 0) = ∑ b ∈ B, g b := rfl
    _ ≤ ∑ b ∈ B, g b₀ := sum_le_sum fun b hb => hmax b hb
    _ = ∑ b ∈ B, ∑ a ∈ A, ∑ c ∈ C, (if E a b₀ c then (1 : ℝ) else 0) := rfl

end Corollaries_1.SumProduct_1.FinsetImage

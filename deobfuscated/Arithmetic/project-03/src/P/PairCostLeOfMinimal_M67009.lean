module
public import P.ValuationPowDegreeLeOfTotalDegreeLe_M77800

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1.FinsetCardinality
open Finset
open scoped Classical

variable {Ω₁ Ω₂ h_arg_3901 γ : Type}

def pair_cost_le_of_minimal (x : (Ω₁ × Ω₂ × h_arg_3901) × (Ω₁ × Ω₂ × h_arg_3901)) : (Ω₁ × Ω₂ × h_arg_3901) × (Ω₁ × Ω₂ × h_arg_3901) :=
  ((x.2.1, x.2.2.1, x.1.2.2), (x.1.1, x.1.2.1, x.2.2.2))

theorem pair_swap_involutive_1 (x : (Ω₁ × Ω₂ × h_arg_3901) × (Ω₁ × Ω₂ × h_arg_3901)) : pair_cost_le_of_minimal (pair_cost_le_of_minimal x) = x := rfl

theorem product_event_reindex (A : Finset Ω₁) (B : Finset Ω₂) (C : Finset h_arg_3901) (W : Ω₁ × Ω₂ → γ)
    (E : (Ω₁ × Ω₂ × h_arg_3901) × (Ω₁ × Ω₂ × h_arg_3901) → Prop) :
    ((AdicLiftingConditions.exists_uniform_eventual_bound (A ×ˢ B ×ˢ C)).nonempty_limit_model_reindex fun ω => W (ω.1, ω.2.1)).analytic_component_size (fun x => E (pair_cost_le_of_minimal x)) =
      ((AdicLiftingConditions.exists_uniform_eventual_bound (A ×ˢ B ×ˢ C)).nonempty_limit_model_reindex fun ω => W (ω.1, ω.2.1)).analytic_component_size E := by
  unfold AdicLiftingConditions.analytic_component_size AdicLiftingConditions.nonempty_limit_model_reindex
  refine sum_nbij' pair_cost_le_of_minimal pair_cost_le_of_minimal ?_ ?_ (fun x _ => pair_swap_involutive_1 x) (fun x _ => pair_swap_involutive_1 x) ?_
  · intro x hx
    simp only [mem_filter, mem_product, AdicLiftingConditions.exists_uniform_eventual_bound, pair_cost_le_of_minimal] at hx ⊢
    exact ⟨⟨⟨⟨hx.1.1.2.1, hx.1.1.2.2.1, hx.1.1.1.2.2⟩, ⟨hx.1.1.1.1, hx.1.1.1.2.1, hx.1.1.2.2.2⟩⟩, hx.1.2.symm⟩, hx.2⟩
  · intro x hx
    simp only [mem_filter, mem_product, AdicLiftingConditions.exists_uniform_eventual_bound, pair_cost_le_of_minimal] at hx ⊢
    exact ⟨⟨⟨⟨hx.1.1.2.1, hx.1.1.2.2.1, hx.1.1.1.2.2⟩, ⟨hx.1.1.1.1, hx.1.1.1.2.1, hx.1.1.2.2.2⟩⟩, hx.1.2.symm⟩, hx.2⟩
  · intro x hx
    simp only [mem_filter, mem_product] at hx
    simp only [pair_cost_le_of_minimal, AdicLiftingConditions.exists_uniform_eventual_bound, hx.1.2]

end Corollaries_1.SumProduct_1.FinsetCardinality

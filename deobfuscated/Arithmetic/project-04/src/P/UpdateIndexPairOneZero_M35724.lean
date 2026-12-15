import P.ModelLiftingPrinciples_M74246
import P.PrimePowPos_M66878

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition w_arith.E

variable {B σ : Type} [Fintype B] [DecidableEq σ]

theorem incidence_update_zero (top bot : B → σ) (c : B → ℤ) (Z : σ → augmented_index_sum) (hc : ∀ β, c β = 0) :
    cont_diff_at_complex_linear_apply (incidence_update top bot c) Z = Z := by
  funext α ω
  simp [cont_diff_at_complex_linear_apply, incidence_update, hc]

theorem update_index_pair_one_zero (Z : σ → augmented_index_sum) (α γ : σ) : update_index_pair Z α γ 1 0 = Z := by
  funext β ω
  by_cases h : β = α
  · subst h
    simp [update_index_pair]
  · simp [update_index_pair, Function.update_apply, h]

theorem incidence_update_fixes_bottom (top bot : B → σ) (hs : FilteredValuationUnit top bot) (c : B → ℤ) (Z : σ → augmented_index_sum) (β : B) :
    cont_diff_at_complex_linear_apply (incidence_update top bot c) Z (bot β) = Z (bot β) := by
  funext ω
  simp only [cont_diff_at_complex_linear_apply, incidence_update]
  rw [Finset.sum_eq_zero fun β' _ => if_neg (hs.2 β' β), add_zero]

theorem incidence_update_insert [DecidableEq B] (top bot : B → σ) (hs : FilteredValuationUnit top bot) (c : B → ℤ) (Z : σ → augmented_index_sum) {b : B}
    {s : Finset B} (hb : b ∉ s) :
    cont_diff_at_complex_linear_apply (incidence_update top bot fun β => if β ∈ insert b s then c β else 0) Z =
      update_index_pair (cont_diff_at_complex_linear_apply (incidence_update top bot fun β => if β ∈ s then c β else 0) Z) (top b) (bot b) 1 (c b) := by
  funext α ω
  by_cases hα : α = top b
  · subst hα
    simp only [update_index_pair, Function.update_self]
    rw [incidence_update_fixes_bottom top bot hs]
    simp only [cont_diff_at_complex_linear_apply, incidence_update]
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b) fun β _ hβ => if_neg (hs.1.ne hβ),
      Finset.sum_eq_single_of_mem b (Finset.mem_univ b) fun β _ hβ => if_neg (hs.1.ne hβ)]
    simp [hb]
  · simp only [update_index_pair, Function.update_of_ne hα]
    simp only [cont_diff_at_complex_linear_apply, incidence_update]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases hβ : top β = α
    · have eva_108 : β ≠ b := fun h => hα (h ▸ hβ.symm)
      simp [hβ, eva_108]
    · simp [hβ]

theorem restrict_univ_eq_self [DecidableEq B] (c : B → ℤ) : (fun β => if β ∈ (Finset.univ : Finset B) then c β else 0) = c := by
  funext β
  simp

end w_arith.E.RationalUltrascale

import P.RationalUltrascale_M62789

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Loc

open Module IntermediateFieldIndependence_2 Val
open scoped NNReal Classical

theorem matrix_valuation_conclusion : matrix_valuation_bound_5 := by
  intro T h1 h2 h3 h4 L Ω F _ _ _ _ _ _ t₀ hB X β hg s b hb r u ξ S M P θ hθ hP hξ ho
  obtain ⟨l1, exists_square_decomposition_of_quartic⟩ := h3 L Ω F t₀ hB X β S M hP.model.pre P hP.sub
  refine h2 Ω F β.1 _ _ r ξ _ l1 fun q σ e he => ?_
  have m := fun j => (exists_square_decomposition_of_quartic _ (he j).1).mp (he j).2
  choose Λ a1 a2 using fun j => T.val.valuation_index_condition_1 Ω F X s b hb β.1 (e j) (he j).1
  have a3 : ∀ a j, ξ a (e j) = ∑ π, arithmetic_function_family_of_intertwining b (u a) π * Λ j π := fun a j => (hξ a _ (he j).1).trans (a2 j _)
  simp only [a3]
  refine h1 Ω β.1 s r q b u Λ θ hθ (fun j π => ?_) (fun a j => a3 a j ▸ ho _ (m j) a) q σ id
  exact_mod_cast ((a1 j π).trans_eq (h4 L Ω F t₀ hB X β hg s b hb 2 two_pos _ (he j).1)).trans
    (NNReal.coe_le_coe.mpr (m j).2.1)

end w_arith.ValuedFieldExtensions_5.Loc

module

public import P.PolynomialAtlasIndexCondition_M01166

@[expose] public section

namespace w_arith.scalar_extension_condition_1.FramePoleData

open Polynomial

theorem polynomial_list_absolute_value : place_comparison_condition_4 := by
  intro hb
  refine ⟨fun k A _ _ _ F L G n hL hG => ?_, fun A A' _ _ f L G => ?_⟩
  · induction L generalizing G with
    | nil => exact zero_mem _
    | cons b L ih =>
      have hb₁ : b ∈ F.level 1 := hL b List.mem_cons_self
      cases L with
      | nil => exact (hb k A F).2.2.2.1 n b G hb₁ hG
      | cons c L =>
        rw [divided_difference]
        exact ih _ (fun d hd => hL d (List.mem_cons_of_mem b hd))
          ((hb k A F).2.2.2.2 n b G hb₁ hG)
  · induction L generalizing G with
    | nil => simp [divided_difference]
    | cons b L ih =>
      cases L with
      | nil => simp [divided_difference, eval_map, eval₂_at_apply]
      | cons c L =>
        rw [divided_difference, ih]
        simp only [List.map_cons, divided_difference, map_divByMonic f (monic_X_sub_C b),
          Polynomial.map_sub, map_X, map_C]

end w_arith.scalar_extension_condition_1.FramePoleData

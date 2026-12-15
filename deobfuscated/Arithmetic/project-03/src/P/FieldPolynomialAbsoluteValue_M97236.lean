module

public import P.PolynomialAtlasIndexCondition_M01166

@[expose] public section

namespace w_arith.scalar_extension_condition_1.FramePoleData

open Polynomial

private lemma aeval_root_product {k K : Type} [Field k] [Field K] [Algebra k K] (x : K)
    (L : List k) : aeval x (polynomial_of_list L) = (L.map fun b => x - algebraMap k K b).prod := by
  simp [polynomial_of_list, map_list_prod, Function.comp_def]

theorem field_polynomial_absolute_value : absolute_value_extension_condition_27 := by
  intro hconst k K _ _ _ R x B hR L G hL
  induction L generalizing G with
  | nil => simpa [polynomial_of_list, divided_difference] using hR.reg G 1 (by simp)
  | cons b L ih =>
    have hxb : x - algebraMap k K b ≠ 0 :=
      sub_ne_zero.2 fun h => hR.transcendental (h ▸ isAlgebraic_algebraMap b)
    have hG : aeval x G = (x - algebraMap k K b) * aeval x (G /ₘ (X - C b)) +
        algebraMap k K (G.eval b) := by
      conv_lhs => rw [← modByMonic_add_div G (X - C b), modByMonic_X_sub_C_eq_C_eval]
      simp [add_comm]
    have hsplit : aeval x G / aeval x (polynomial_of_list (b :: L)) =
        aeval x (G /ₘ (X - C b)) / aeval x (polynomial_of_list L) +
          G.eval b • (aeval x (polynomial_of_list (b :: L)))⁻¹ := by
      rw [hG, add_div, Algebra.smul_def, ← div_eq_mul_inv, aeval_root_product, aeval_root_product,
        List.map_cons, List.prod_cons, mul_div_mul_left _ _ hxb]
    have bounded_field_representation_one := hconst k K R x B hR (b :: L) (List.cons_ne_nil _ _) hL
    rw [hsplit, map_add, map_smul, ih _ fun c hc => hL c (List.mem_cons_of_mem b hc),
      aeval_root_product, bounded_field_representation_one]
    cases L with
    | nil => simp [divided_difference]
    | cons c L => simp [divided_difference]

end w_arith.scalar_extension_condition_1.FramePoleData

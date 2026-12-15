import P.AbsoluteSizeEqSumOfSupportSubset_M22394

noncomputable section

namespace w_arith.SearchHeights_1

open MvPolynomial V.SchemeSetting_1 variable_degree_bound

theorem variable_degree_estimate : variable_degree_bound := by
  intro hC hE
  exact {
    comp := fun {_ _ _ _ _ f} ⟨c, hc, wed_100⟩ hf => ⟨fun a => c (f a), hc.comp hf, fun a => wed_100 (f a)⟩
    var := fun {_ _ f} hf => ⟨fun a => [(false, [f a])], by fun_prop, fun a => by simp [Sea_100.val]⟩
    int := fun {_ _ f} hf => ⟨fun a => List.replicate (f a).toNat (false, []) ++ List.replicate (-f a).toNat (true, []),
      by fun_prop, fun a => by
        rw [val_184]
        obtain ⟨n, h | h⟩ := Int.eq_nat_or_neg (f a) <;> simp [Sea_100.val, List.sum_replicate, h]⟩
    add := fun ⟨c, hc, h_le_1258⟩ ⟨d, hd, h_loc_17015⟩ => ⟨fun a => c a ++ d a, by fun_prop, fun a => by
      rw [eval_code_add hC, h_le_1258, h_loc_17015]⟩
    sub := fun ⟨c, hc, h_le_1258⟩ ⟨d, hd, h_loc_17015⟩ => ⟨fun a => Sea_100.fg_adjoin_and_is_transcendence_basis (c a) (d a), by fun_prop, fun a => by
      rw [eval_aeval_sum_option hC, h_le_1258, h_loc_17015]⟩
    mul := fun ⟨c, hc, h_le_1258⟩ ⟨d, hd, h_loc_17015⟩ => ⟨fun a => Sea_100.mul (c a) (d a), by fun_prop, fun a => by
      rw [ev_mul_congr hC, h_le_1258, h_loc_17015]⟩
    ite := fun {_ _ _ _ b _} hb ⟨c, hc, h_le_1258⟩ ⟨d, hd, h_loc_17015⟩ => ⟨fun a => if b a then c a else d a,
      ind_102.val_166.computable_ite hb hc hd, fun a => by dsimp only; split_ifs <;> simp [h_le_1258, h_loc_17015]⟩
    sum := fun {_ _ n _} hn ⟨c, hc, h_le_1258⟩ => ⟨fun a => (List.range (n a)).flatMap fun i => c (a, i), by fun_prop,
      fun a => by rw [sea_101, lis_100]; simp only [h_le_1258]⟩
    prod := fun {_ _ n _} hn ⟨c, hc, h_le_1258⟩ => ⟨fun a => list_search_procedure (List.range (n a)) fun i => c (a, i), by fun_prop,
      fun a => by rw [val_list_prod_1 hC, lis_101]; simp only [h_le_1258]⟩
    subst := fun ⟨c, hc, h_le_1258⟩ ⟨d, hd, h_loc_17015⟩ => ⟨fun a => compose_search (c a) fun i => d (a, i), by fun_prop,
      fun a => by rw [val_substitution hC]; simp only [h_loc_17015]; rw [val_174 hC, h_le_1258]; rfl⟩
    det := fun {_ _ n _} hn ⟨c, hc, h_le_1258⟩ => ⟨fun a => compose_search (recursive_search_procedure (n a))
      (fun k => c (a, (Nat.unpair k).1, (Nat.unpair k).2)), by fun_prop, fun a => by
        rw [val_substitution hC]
        simp only [h_le_1258]
        rw [val_174 hC, eval_determinant_code hC, tangent_finrank_eq_trdeg_of_adjoin_eq_top, AlgHom.map_det]
        congr 1
        ext i j
        simp [Nat.unpair_pair]⟩
    isZero := fun ⟨c, hc, h_le_1258⟩ => ComputablePred.computable_iff.2 ⟨fun a => Sea_100.search_accepts (c a),
      computable_search_accepts.comp hc, funext fun a => propext (by rw [search_accepts_iff_val_eq_zero hC, h_le_1258])⟩
    deriv := computable_derivative_code
    size := by
      show Computable fun c : Sea_100 => (c.map fun m => m.2.length + 1).sum
      fun_prop
    bounded := fun c v wed_100 => bounded_eval_variables c v wed_100
    enumerate := exists_computable_polynomial_enumeration hC hE }

end w_arith.SearchHeights_1

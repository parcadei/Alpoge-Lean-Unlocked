import P.ExistsIntegralDenominator_M92280

namespace w_arith.SearchHeights_1

namespace polynomial_lifting_of_computable_rules

open MvPolynomial V.SchemeSetting_1

theorem val_174 {R : Type} [CommRing R] (x : ℕ → R) (p : Sea_100) :
    p.val x = aeval x (p.val (X : ℕ → MvPolynomial ℕ ℤ)) := by
  simp [Sea_100.val, map_list_sum, map_list_prod, List.map_map, Function.comp_def, apply_ite]

theorem list_coordinate_eq_if {R : Type} [Zero R] (T : List ℕ) (x : ℕ → R) (l : ℕ) :
    exists_independent_subfamily_span_eq T x l = if h : l < T.length then x T[l] else 0 := by
  unfold exists_independent_subfamily_span_eq
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h)]

def search_procedures_of_indices (T : List ℕ) : List Sea_100 := T.map fun j => [(false, [j])]

theorem list_transform_primrec : Primrec search_procedures_of_indices :=
  Primrec.list_map .id (Primrec.list_cons.comp (Primrec.pair (Primrec.const false)
    (Primrec.list_cons.comp Primrec.snd (Primrec.const []))) (Primrec.const [])).to₂

theorem universal_substitution_apply (T : List ℕ) (l : ℕ) : ((search_procedures_of_indices T).getD l []).val (X : ℕ → MvPolynomial ℕ ℤ) = exists_independent_subfamily_span_eq T (X : ℕ → MvPolynomial ℕ ℤ) l := by
  rw [list_coordinate_eq_if]
  split_ifs with h
  · simp [search_procedures_of_indices, List.getD_eq_getElem?_getD, h, Sea_100.val]
  · simp [search_procedures_of_indices, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h), Sea_100.val]

theorem computable_polynomial_predicate_1 (intermediate_field_matrix_2 : ComputablePredicateClosure) {α : Type} [Primcodable α] {T : α → List ℕ} (hT : Computable T) :
    is_admissible_polynomial_family fun b : α × Sea_100 => aeval (fun l => exists_independent_subfamily_span_eq (T b.1) (X : ℕ → MvPolynomial ℕ ℤ) l) (b.2.val (X : ℕ → MvPolynomial ℕ ℤ)) :=
  intermediate_field_matrix_2.subst (p := fun b : α × Sea_100 => b.2.val (X : ℕ → MvPolynomial ℕ ℤ)) (q := fun p => exists_independent_subfamily_span_eq (T p.1.1) (X : ℕ → MvPolynomial ℕ ℤ) p.2)
    ⟨Prod.snd, Computable.snd, fun _ => rfl⟩
    ⟨fun p => (search_procedures_of_indices (T p.1.1)).getD p.2 [], (Primrec.list_getD []).to_comp.comp
      (list_transform_primrec.to_comp.comp (hT.comp (Computable.fst.comp .fst))) Computable.snd,
      fun _ => universal_substitution_apply _ _⟩

theorem eval_universal_substitution {R : Type} [CommRing R] (T : List ℕ) (D : Sea_100) (x : ℕ → R) :
    aeval x (aeval (fun l => exists_independent_subfamily_span_eq T (X : ℕ → MvPolynomial ℕ ℤ) l) (D.val (X : ℕ → MvPolynomial ℕ ℤ))) = D.val (exists_independent_subfamily_span_eq T x) := by
  rw [val_174 (exists_independent_subfamily_span_eq T x), aeval_eq_bind₁, aeval_bind₁]
  congr 1
  congr 1
  funext l
  rw [list_coordinate_eq_if, list_coordinate_eq_if]
  split_ifs <;> simp

theorem no_common_zero_iff_not_siegel_estimate (E : List Sea_100) :
    (∀ z : ℕ → ℂ, ∃ c ∈ E, c.val z ≠ 0) ↔ ∀ x, ¬ siegel_scale_estimate E x := by
  constructor
  · rintro h x ⟨y, hy⟩
    obtain ⟨c, hc, eva_108⟩ := h (exists_iterate_close_to_constant x y)
    exact eva_108 (hy c hc)
  · intro h z
    by_contra hz
    simp only [not_exists, not_and, ne_eq, not_not] at hz
    refine h (fun i => z (2 * i)) ⟨fun i => z (2 * i + 1), fun c hc => ?_⟩
    have : exists_iterate_close_to_constant (fun i => z (2 * i)) (fun i => z (2 * i + 1)) = z := funext fun i => by
      unfold exists_iterate_close_to_constant
      split_ifs with hi
      · dsimp only
        rw [show 2 * (i / 2) = i by have := Nat.div_add_mod i 2; omega]
      · dsimp only
        rw [show 2 * (i / 2) + 1 = i by have := Nat.div_add_mod i 2; omega]
    rw [this]
    exact hz c hc

end polynomial_lifting_of_computable_rules

end w_arith.SearchHeights_1

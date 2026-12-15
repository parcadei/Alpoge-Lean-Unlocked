import P.ExistsQuarticDuplicationMatrix_M20117

noncomputable section

namespace w_arith.SearchHeights_1

open MvPolynomial V.SchemeSetting_1 Encodable mv_polynomial_specialization_1

namespace computable_polynomial_predicate_2

variable {α β : Type} [Primcodable α] [Primcodable β]

def bound (c : Sea_100) : ℕ := (c.map fun m => m.2.sum).sum + 1

def list_search (L : List ℕ) : Sea_100 := (false, [0]) :: L.map fun e => (true, [2 * e + 1])

def list_search_procedure (L : List ℕ) : Sea_100 := [(false, [0]), (true, L.map fun e => 2 * e + 1)]

def encard_bounded_polynomial_pairs_le (m : ℕ) : List (ℕ × ℕ) := (List.range m).flatMap fun i => (List.range m).map fun j => (i, j)

theorem index_lt_procedure_bound (c : Sea_100) (m : Bool × List ℕ) (hm : m ∈ c) (i : ℕ) (hi : i ∈ m.2) : i < bound c := by
  have h1 : i ≤ m.2.sum := List.le_sum_of_mem hi
  have h2 : m.2.sum ≤ (c.map fun m => m.2.sum).sum := List.le_sum_of_mem (List.mem_map_of_mem hm)
  unfold bound
  omega

theorem val_congr_of_eq_on_support (c : Sea_100) {y y' : ℕ → ℂ} (h : ∀ m ∈ c, ∀ i ∈ m.2, y i = y' i) : c.val y = c.val y' := by
  unfold Sea_100.val
  congr 1
  refine List.map_congr_left fun m hm => ?_
  rw [List.map_congr_left (h m hm)]

theorem aeval_search_polynomial_1 {S : Type} [CommRing S] (g : ℕ → S) (c : Sea_100) :
    aeval (R := ℤ) g (c.val (X : ℕ → MvPolynomial ℕ ℤ)) = c.val g := by
  have h := map_mem_valuation_subring_of_integral (R := MvPolynomial ℕ ℤ) (S := S) (aeval (R := ℤ) g).toRingHom c X
  simpa [Function.comp_def] using h

theorem search_procedure_aeval (c : Sea_100) (z : ℕ → ℂ) :
    aeval (R := ℤ) z (aeval (R := ℤ) (fun i => (X (2 * i + 1) : MvPolynomial ℕ ℤ)) (c.val X)) =
      c.val fun i => z (2 * i + 1) := by
  have h1 := map_mem_valuation_subring_of_integral (R := MvPolynomial ℕ ℤ) (S := MvPolynomial ℕ ℤ)
    (aeval (R := ℤ) fun i => (X (2 * i + 1) : MvPolynomial ℕ ℤ)).toRingHom c X
  have h2 := map_mem_valuation_subring_of_integral (R := MvPolynomial ℕ ℤ) (S := ℂ) (aeval (R := ℤ) z).toRingHom c fun i => X (2 * i + 1)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Function.comp_def, aeval_X] at h1 h2
  rw [h1]
  exact h2

theorem list_sum_relation_eval (L : List ℕ) (z : ℕ → ℂ) :
    (list_search L).val z = z 0 - (L.map fun e => z (2 * e + 1)).sum := by
  induction L with
  | nil => simp [list_search, Sea_100.val]
  | cons e L ih =>
    simp only [list_search, Sea_100.val, List.map_cons, List.map_nil, List.sum_cons, List.prod_cons, List.prod_nil,
      Bool.false_eq_true, ↓reduceIte, mul_one, one_mul, neg_mul] at ih ⊢
    linear_combination ih

theorem list_product_relation_eval (L : List ℕ) (z : ℕ → ℂ) :
    (list_search_procedure L).val z = z 0 - (L.map fun e => z (2 * e + 1)).prod := by
  simp [list_search_procedure, Sea_100.val, List.map_map, Function.comp_def, sub_eq_add_neg]

theorem eval_det (m : ℕ) (z : ℕ → ℂ) :
    aeval z (Matrix.of fun i j : Fin m => (X (2 * encode ((i : ℕ), (j : ℕ)) + 1) : MvPolynomial ℕ ℤ)).det =
      (Matrix.of fun i j : Fin m => z (2 * encode ((i : ℕ), (j : ℕ)) + 1)).det := by
  rw [AlgHom.map_det]
  congr 1
  ext i j
  simp

theorem lift_mem_iff_polynomial_bound {m i j : ℕ} (hi : i < m) (hj : j < m) : (i, j) ∈ encard_bounded_polynomial_pairs_le m :=
  List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩

theorem get_default_map_eq_ite (l : List ℕ) (g : ℕ → ℂ) (k : ℕ) :
    (l.map g).getD k 0 = if k < l.length then g (l.getD k 0) else 0 := by
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h, List.getElem_map]
  · rw [List.getD_eq_default _ _ (by simpa using h)]

section Computability

theorem computable_field_bound_of_components {c : α → Sea_100} (hc : Computable c) : Computable fun a => bound (c a) := by
  unfold bound
  exact Computable.succ.comp (ind_102.val_166.computable_list_sum_3 (ind_102.val_166.map hc (h := fun _ m => m.2.sum)
    (ind_102.val_166.computable_list_sum_3 (Computable.snd.comp Computable.snd))))

theorem computable_encoded_list_sum {l : α → List β} (hl : Computable l) :
    Computable fun a => list_search ((l a).map encode) := by
  unfold list_search
  exact ind_102.val_166.bound_of_adjoint_spectral_condition (ind_102.val_166.map (ind_102.val_166.map hl (h := fun _ b => encode b) (Computable.encode.comp Computable.snd))
    (h := fun _ e => (true, [2 * e + 1]))
    ((Computable.const true).pair (ind_102.val_166.bound_of_adjoint_spectral_condition (Computable.const []) (by fun_prop)))) (Computable.const _)

theorem com_121 {l : α → List β} (hl : Computable l) :
    Computable fun a => list_search_procedure ((l a).map encode) := by
  unfold list_search_procedure
  exact ind_102.val_166.bound_of_adjoint_spectral_condition (ind_102.val_166.bound_of_adjoint_spectral_condition (Computable.const []) ((Computable.const true).pair
    (ind_102.val_166.map (ind_102.val_166.map hl (h := fun _ b => encode b) (Computable.encode.comp Computable.snd))
      (h := fun _ e => 2 * e + 1) (by fun_prop)))) (Computable.const _)

theorem computable_polynomial_pair_bound {n : α → ℕ} (hn : Computable n) : Computable fun a => encard_bounded_polynomial_pairs_le (n a) := by
  unfold encard_bounded_polynomial_pairs_le
  exact ind_102.val_166.com_100 (ind_102.val_166.exists_preimage_of_polynomial_relation hn) (h := fun a i => (List.range (n a)).map fun j => (i, j))
    (ind_102.val_166.map (ind_102.val_166.exists_preimage_of_polynomial_relation (hn.comp Computable.fst)) (h := fun p j => (p.2, j))
      ((Computable.snd.comp Computable.fst).pair Computable.snd))

end Computability

end computable_polynomial_predicate_2

end w_arith.SearchHeights_1

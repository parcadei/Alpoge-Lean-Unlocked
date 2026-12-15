import P.TendstoOfFlatValuationTransfer_M86895

noncomputable section

namespace w_arith.SearchHeights_1

open MvPolynomial V.SchemeSetting_1 Encodable

namespace mv_polynomial_specialization_1

def polynomial_growth_transform (v : ℕ → ℕ) : ℕ → ℕ := fun j => if j % 2 = 0 then 2 * v (j / 2) else j

def pair_odd_indices_fix_even (e : ℕ) : ℕ → ℕ := fun j => if j % 2 = 0 then j else 2 * Nat.pair e (j / 2) + 1

def exponent_transform (e : ℕ) : ℕ → ℕ := fun j => if j % 2 = 0 then j else 2 * (1 + Nat.pair e (j / 2 + 1)) + 1

def polynomial_degree_bound_8 (e : ℕ) : ℕ := 2 * (1 + Nat.pair e 0) + 1

def polynomial_growth_function : ℕ → ℕ := fun j => if j % 4 = 0 then j / 2 else if j % 4 = 2 then j - 1 else 2 * j + 1

def extend_search_list (E : List Sea_100) (e : ℕ) : List Sea_100 := E.map fun c => pre (polynomial_degree_bound_8 e) (exists_polynomial_lift_with_support (exponent_transform e) c)

def search_of_indices (l : List ℕ) : Sea_100 := (l.map fun e => (false, [1, polynomial_degree_bound_8 e])) ++ [(true, [])]

theorem first_iterate_eq_joint_value (x y : ℕ → ℂ) : exists_iterate_close_to_constant x y 1 = y 0 := interleave_odd x y 0

theorem coordinate_assignment_comp_reindex (v : ℕ → ℕ) (x y : ℕ → ℂ) : exists_iterate_close_to_constant x y ∘ polynomial_growth_transform v = exists_iterate_close_to_constant (fun i => x (v i)) y := by
  funext j
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · have e : 2 * k / 2 = k := by omega
    have h : polynomial_growth_transform v (2 * k) = 2 * v k := by simp only [polynomial_growth_transform, e]; split_ifs <;> omega
    simp only [Function.comp_apply, h, interleave_even_1]
  · have h : polynomial_growth_transform v (2 * k + 1) = 2 * k + 1 := by simp only [polynomial_growth_transform]; split_ifs <;> omega
    simp only [Function.comp_apply, h, interleave_odd]

theorem coordinate_assignment_comp_pair (e : ℕ) (x y : ℕ → ℂ) : exists_iterate_close_to_constant x y ∘ pair_odd_indices_fix_even e = exists_iterate_close_to_constant x fun j => y (Nat.pair e j) := by
  funext j
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · have h : pair_odd_indices_fix_even e (2 * k) = 2 * k := by simp only [pair_odd_indices_fix_even]; split_ifs <;> omega
    simp only [Function.comp_apply, h, interleave_even_1]
  · have d : (2 * k + 1) / 2 = k := by omega
    have h : pair_odd_indices_fix_even e (2 * k + 1) = 2 * Nat.pair e k + 1 := by simp only [pair_odd_indices_fix_even, d]; split_ifs <;> omega
    simp only [Function.comp_apply, h, interleave_odd]

theorem coordinate_assignment_comp_shifted_pair (e : ℕ) (x y : ℕ → ℂ) :
    exists_iterate_close_to_constant x y ∘ exponent_transform e = exists_iterate_close_to_constant x fun j => y (1 + Nat.pair e (j + 1)) := by
  funext j
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · have h : exponent_transform e (2 * k) = 2 * k := by simp only [exponent_transform]; split_ifs <;> omega
    simp only [Function.comp_apply, h, interleave_even_1]
  · have d : (2 * k + 1) / 2 = k := by omega
    have h : exponent_transform e (2 * k + 1) = 2 * (1 + Nat.pair e (k + 1)) + 1 := by
      simp only [exponent_transform, d]; split_ifs <;> omega
    simp only [Function.comp_apply, h, interleave_odd]

theorem coordinate_assignment_at_selector (e : ℕ) (x y : ℕ → ℂ) : exists_iterate_close_to_constant x y (polynomial_degree_bound_8 e) = y (1 + Nat.pair e 0) := interleave_odd _ _ _

theorem eval_comp_assoc (x y w : ℕ → ℂ) : exists_iterate_close_to_constant x (exists_iterate_close_to_constant y w) ∘ polynomial_growth_function = exists_iterate_close_to_constant (exists_iterate_close_to_constant x y) w := by
  funext j
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
    · have h : polynomial_growth_function (2 * (2 * i)) = 2 * i := by simp only [polynomial_growth_function]; split_ifs <;> omega
      simp only [Function.comp_apply, h, interleave_even_1]
    · have h : polynomial_growth_function (2 * (2 * i + 1)) = 2 * (2 * i) + 1 := by simp only [polynomial_growth_function]; split_ifs <;> omega
      simp only [Function.comp_apply, h, interleave_even_1, interleave_odd]
  · have h : polynomial_growth_function (2 * k + 1) = 2 * (2 * k + 1) + 1 := by simp only [polynomial_growth_function]; split_ifs <;> omega
    simp only [Function.comp_apply, h, interleave_odd]

theorem saturated_iff_weighted_equations (E : List Sea_100) (e : ℕ) (z : ℕ → ℂ) :
    IsSaturated_1 (extend_search_list E e) z ↔ ∀ c ∈ E, z (polynomial_degree_bound_8 e) * c.val (z ∘ exponent_transform e) = 0 := by
  simp only [IsSaturated_1, extend_search_list, List.forall_mem_map, val_pre, lift_val_eq_comp]

theorem selector_sum_equation_value (l : List ℕ) (z : ℕ → ℂ) :
    (search_of_indices l).val z = z 1 * (l.map fun e => z (polynomial_degree_bound_8 e)).sum - 1 := by
  induction l with
  | nil => simp [search_of_indices, Sea_100.val]
  | cons e l ih =>
    simp only [search_of_indices, Sea_100.val, List.map_cons, List.cons_append, List.sum_cons] at ih ⊢
    rw [ih]; simp; ring

theorem sum_indicator_eq_filter_length {β : Type} (l : List β) (b : β) {d : ∀ b', Decidable (b' = b)} :
    (l.map fun b' => @ite ℂ (b' = b) (d b') 1 0).sum = ((l.filter fun b' => @decide (b' = b) (d b')).length : ℂ) := by
  induction l with
  | nil => simp
  | cons h t ih =>
    by_cases hb : h = b
    · simp [hb, ih]; ring
    · simp [hb, ih]

theorem computable_relation_congr {α : Type} [Primcodable α] {R S : α → (ℕ → ℂ) → Prop} (hR : uniform_padic_predicate R)
    (h : ∀ a x, R a x ↔ S a x) : uniform_padic_predicate S := by
  obtain ⟨E, hE, h_loc_3017⟩ := hR
  exact ⟨E, hE, fun a x => (h a x).symm.trans (h_loc_3017 a x)⟩

section Computability

variable {γ : Type} [Primcodable γ]

theorem computable_coordinate_reindex {v : γ × ℕ → ℕ} (wed_100 : Computable v) :
    Computable fun p : γ × ℕ => polynomial_growth_transform (fun i => v (p.1, i)) p.2 := by
  simp only [polynomial_growth_transform]
  exact ind_102.val_166.computable_ite (ind_102.val_166.computable_pred_eq (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)

theorem computable_pair_index {k : γ → ℕ} (hk : Computable k) : Computable fun p : γ × ℕ => pair_odd_indices_fix_even (k p.1) p.2 := by
  simp only [pair_odd_indices_fix_even]
  exact ind_102.val_166.computable_ite (ind_102.val_166.computable_pred_eq (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)

theorem computable_shifted_pair_index {k : γ → ℕ} (hk : Computable k) : Computable fun p : γ × ℕ => exponent_transform (k p.1) p.2 := by
  simp only [exponent_transform]
  exact ind_102.val_166.computable_ite (ind_102.val_166.computable_pred_eq (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)

theorem computable_polynomial_encoding : Computable fun p : γ × ℕ => polynomial_growth_function p.2 := by
  simp only [polynomial_growth_function]
  exact ind_102.val_166.computable_ite (ind_102.val_166.computable_pred_eq (by fun_prop) (by fun_prop)) (by fun_prop)
    (ind_102.val_166.computable_ite (ind_102.val_166.computable_pred_eq (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop))

end Computability

end mv_polynomial_specialization_1

end w_arith.SearchHeights_1

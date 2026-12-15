import P.ModelLiftingPrinciples_M40020

namespace w_arith.PolynomialLinearAlgebra_1.Order

private def bounded_degree_index (d k : ℕ) : Fin (d + 2) := ⟨k % (d + 2), Nat.mod_lt _ (by omega)⟩

private lemma cyclic_index_val (d k : ℕ) : (bounded_degree_index d k).val = k % (d + 2) := rfl

private def finite_index_list (d n : ℕ) : List (Fin (d + 2)) := (List.range n).map fun k => bounded_degree_index d k

private lemma list_product_append {d : ℕ} (l l' : List (Fin d)) : exists_eventual_affine_exponent (l ++ l') = exists_eventual_affine_exponent l * exists_eventual_affine_exponent l' := by
  simp [exists_eventual_affine_exponent]

private lemma mul_mem_add_closure_1 {d : ℕ} (a : Fin d) : gen a * gen a = 1 := by
  rw [gen, PresentedGroup.of, ← map_mul]
  exact PresentedGroup.one_of_mem ⟨a, rfl⟩

private lemma succ_mod_cases (D i : ℕ) (hD : 0 < D) :
    (i + 1) % D = i % D + 1 ∨ ((i + 1) % D = 0 ∧ i % D + 1 = D) := by
  have hr := Nat.mod_lt i hD
  have hi : i + 1 = (i % D + 1) + D * (i / D) := by have := Nat.mod_add_div i D; omega
  rw [hi, Nat.add_mul_mod_self_left]
  rcases Nat.lt_or_ge (i % D + 1) D with h | h
  · left; exact Nat.mod_eq_of_lt h
  · right
    have h' : i % D + 1 = D := by omega
    rw [h', Nat.mod_self]
    exact ⟨rfl, rfl⟩

private lemma sign_nat_cast_sub_nat_cast (x y : ℕ) :
    Int.sign ((x : ℤ) - y) = if y < x then 1 else if x < y then -1 else 0 := by
  split_ifs with h1 h2
  · exact Int.sign_eq_one_of_pos (by omega)
  · exact Int.sign_eq_neg_one_of_neg (by omega)
  · have : (x : ℤ) - y = 0 := by omega
    rw [this, Int.sign_zero]

private lemma finite_index_list_get_last (d j : ℕ) : (finite_index_list d (j + 1)).getLast? = some (bounded_degree_index d j) := by
  simp [finite_index_list, List.range_succ]

private lemma compatible_finite_index_list (d n : ℕ) : CompatibleValuationFamily (finite_index_list d n) := by
  induction n with
  | zero => simp [finite_index_list, CompatibleValuationFamily]
  | succ n ih =>
    have h : finite_index_list d (n + 1) = finite_index_list d n ++ [bounded_degree_index d n] := by simp [finite_index_list, List.range_succ]
    rw [CompatibleValuationFamily, h, List.isChain_append]
    refine ⟨ih, by simp, ?_⟩
    intro x hx y hy
    rcases n with _ | i
    · simp [finite_index_list] at hx
    · rw [finite_index_list_get_last] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx hy
      subst hx hy
      intro hxy
      have := congrArg Fin.val hxy
      rw [cyclic_index_val, cyclic_index_val] at this
      rcases succ_mod_cases (d + 2) i (by omega) with h1 | ⟨h1, h2⟩ <;> omega

private lemma index_list_exponent_eq (d q : ℕ) :
    exists_eventual_affine_exponent (finite_index_list d ((d + 2) * q)) = card_le_of_derivative_lower_bound (d := d + 2) Finset.univ ^ q := by
  induction q with
  | zero => simp [finite_index_list, exists_eventual_affine_exponent]
  | succ q ih =>
    have h : finite_index_list d ((d + 2) * (q + 1)) = finite_index_list d ((d + 2) * q) ++ List.finRange (d + 2) := by
      rw [Nat.mul_succ, finite_index_list, List.range_add, List.map_append, ← finite_index_list, List.map_map]
      congr 1
      rw [← List.map_coe_finRange_eq_range, List.map_map]
      conv_rhs => rw [← List.map_id (List.finRange (d + 2))]
      apply List.map_congr_left
      intro k _
      apply Fin.ext
      simp only [Function.comp_apply, id_eq, cyclic_index_val]
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.isLt]
    rw [h, list_product_append, ih, pow_succ]
    simp [card_le_of_derivative_lower_bound]

private lemma index_list_split (d j k : ℕ) (h : j < k) :
    ∃ com_108, finite_index_list d k = finite_index_list d j ++ bounded_degree_index d j :: com_108 := by
  obtain ⟨r, rfl⟩ : ∃ r, k = j + (r + 1) := ⟨k - j - 1, by omega⟩
  refine ⟨(List.range r).map fun i => bounded_degree_index d (j + (i + 1)), ?_⟩
  simp [finite_index_list, List.range_add, List.range_succ_eq_map, Function.comp_def]

private lemma list_eq_map_range_or_first_mismatch {α : Type} (f : ℕ → α) (m : List α) :
    m = (List.range m.length).map f ∨ ∃ j e m', m = (List.range j).map f ++ e :: m' ∧ e ≠ f j := by
  induction m generalizing f with
  | nil => simp
  | cons a m ih =>
    by_cases ha : a = f 0
    · rcases ih (fun i => f (i + 1)) with h | ⟨j, e, m', h, he⟩
      · left
        rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, ← ha]
        exact congrArg (a :: ·) h
      · right
        refine ⟨j + 1, e, m', ?_, he⟩
        rw [List.range_succ_eq_map, List.map_cons, List.map_map, ← ha, List.cons_append]
        exact congrArg (a :: ·) h
    · right
      exact ⟨0, a, m, by simp, ha⟩

private lemma exponent_append {d : ℕ} (y : List (Fin d)) : ∀ x : List (Fin d), CompatibleValuationFamily x → CompatibleValuationFamily y →
    ∃ x₁ x₂ y₂, x = x₁ ++ x₂ ∧ x₂.length ≤ y.length ∧ CompatibleValuationFamily (x₁ ++ y₂) ∧
      exists_eventual_affine_exponent (x₁ ++ y₂) = exists_eventual_affine_exponent x * exists_eventual_affine_exponent y := by
  induction y with
  | nil => intro x hx _; exact ⟨x, [], [], by simp, by simp, by simpa using hx, by simp [exists_eventual_affine_exponent]⟩
  | cons a y ih =>
    intro x hx hy
    have hy' : CompatibleValuationFamily y := hy.tail
    by_cases hl : x.getLast? = some a
    · obtain ⟨x₀, rfl⟩ := List.getLast?_eq_some_iff.1 hl
      have hx₀ : CompatibleValuationFamily x₀ := (List.isChain_append.1 hx).1
      obtain ⟨x₁, x₂, y₂, h1, h2, h3, h4⟩ := ih x₀ hx₀ hy'
      refine ⟨x₁, x₂ ++ [a], y₂, by simp [h1], by simp; omega, h3, ?_⟩
      rw [h4, list_product_append, show a :: y = [a] ++ y from rfl, list_product_append]
      simp only [exists_eventual_affine_exponent, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [mul_assoc, ← mul_assoc (gen a), mul_mem_add_closure_1, one_mul]
    · refine ⟨x, [], a :: y, by simp, by simp, ?_, by simp [list_product_append]⟩
      rw [CompatibleValuationFamily, List.isChain_append]
      refine ⟨hx, hy, ?_⟩
      intro u hu v wed_100 eva_108
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at wed_100
      subst wed_100 eva_108
      exact hl hu

private lemma index_step_difference {d : ℕ} (j : ℕ) (e : Fin (d + 2)) (he : e ≠ bounded_degree_index d j)
    (hr : ∀ a, (finite_index_list d j).getLast? = some a → e ≠ a) :
    con_101 (finite_index_list d j).getLast? (some (bounded_degree_index d j)) + con_101 (some (bounded_degree_index d j)) (some e) -
      con_101 (finite_index_list d j).getLast? (some e) = 1 := by
  have hlt := e.isLt
  rcases j with _ | i
  · have h0 : e.val ≠ 0 := fun h => he (Fin.ext (by simp [h, cyclic_index_val]))
    simp only [finite_index_list, List.range_zero, List.map_nil, List.getLast?_nil, con_101, cyclic_index_val, Nat.zero_mod, sign_nat_cast_sub_nat_cast]
    split_ifs <;> omega
  · rw [finite_index_list_get_last]
    have h1 : e.val ≠ i % (d + 2) := fun h => hr _ (finite_index_list_get_last d i) (Fin.ext (by simp [h, cyclic_index_val]))
    have h2 : e.val ≠ (i + 1) % (d + 2) := fun h => he (Fin.ext (by simp [h, cyclic_index_val]))
    have hi := Nat.mod_lt i (show 0 < d + 2 by omega)
    simp only [con_101, cyclic_index_val, sign_nat_cast_sub_nat_cast]
    rcases succ_mod_cases (d + 2) i (by omega) with h | ⟨h, h'⟩ <;> rw [h] at h2 ⊢ <;>
      split_ifs <;> omega

private lemma last_index_difference_eq_one {d : ℕ} (k : ℕ) (hk : k % (d + 2) ≠ 0) :
    con_101 (finite_index_list d k).getLast? (some (bounded_degree_index d k)) + con_101 (some (bounded_degree_index d k)) none -
      con_101 (finite_index_list d k).getLast? none = 1 := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by rcases k with _ | k <;> simp_all⟩
  rw [finite_index_list_get_last]
  have hi := Nat.mod_lt i (show 0 < d + 2 by omega)
  simp only [con_101, cyclic_index_val, sign_nat_cast_sub_nat_cast]
  rcases succ_mod_cases (d + 2) i (by omega) with h | ⟨h, h'⟩ <;> rw [h] at hk ⊢ <;>
    split_ifs <;> omega

theorem finite_integer_principle : existence_condition_9 := by
  intro hN hB d g h hh
  obtain ⟨p, ⟨hp, rfl⟩, -⟩ := hN (d + 2) g
  obtain ⟨m, ⟨hm, rfl⟩, -⟩ := hN (d + 2) h
  obtain ⟨-, -, -, -, exists_linear_derivation_matrix⟩ := hB (d + 2)
  obtain ⟨n, hn⟩ : ∃ n, n = p.length + m.length + 1 := ⟨_, rfl⟩
  refine ⟨n, ?_⟩
  obtain ⟨x₁, x₂, y₂, hx, hlen, h_loc_10644, hw⟩ := exponent_append p (finite_index_list d ((d + 2) * n)) (compatible_finite_index_list d _) hp
  rw [← index_list_exponent_eq, ← hw]
  have hN' : n ≤ (d + 2) * n := Nat.le_mul_of_pos_left n (by omega)
  have hl : x₁.length + x₂.length = (d + 2) * n := by
    have := congrArg List.length hx
    simp [finite_index_list] at this
    omega
  have hk : x₁ = finite_index_list d x₁.length := by
    have := congrArg (List.take x₁.length) hx
    rw [List.take_left] at this
    conv_lhs => rw [← this]
    rw [finite_index_list, ← List.map_take, List.take_range, min_eq_left (by omega)]
    rfl
  rcases list_eq_map_range_or_first_mismatch (fun k => bounded_degree_index d k) m with hA | ⟨j, e, m', hm', he⟩
  · obtain ⟨k, global_bound_of_local_estimates_1⟩ : ∃ k, m.length = k := ⟨_, rfl⟩
    change m = finite_index_list d m.length at hA
    rw [global_bound_of_local_estimates_1] at hA
    subst hA
    have exists_compatible_local_transform : (finite_index_list d k).length = k := by simp [finite_index_list]
    by_cases hdvd : (d + 2) ∣ k
    · obtain ⟨q, rfl⟩ := hdvd
      exact absurd (by rw [index_list_exponent_eq]; exact Subgroup.npow_mem_zpowers _ q) hh
    · obtain ⟨com_108, h_mem_588⟩ := index_list_split d k x₁.length (by omega)
      have hsplit : x₁ ++ y₂ = finite_index_list d k ++ bounded_degree_index d k :: (com_108 ++ y₂) := by
        rw [hk, h_mem_588]; simp
      have derivation_on_vacuum_solutions := exists_linear_derivation_matrix (finite_index_list d k) (bounded_degree_index d k :: (com_108 ++ y₂)) [] (hsplit ▸ h_loc_10644) (by simpa using hm)
        (by simp)
      rw [List.append_nil] at derivation_on_vacuum_solutions
      rw [hsplit, derivation_on_vacuum_solutions]
      exact last_index_difference_eq_one _ (fun h0 => hdvd (Nat.dvd_of_mod_eq_zero h0))
  · change m = finite_index_list d j ++ e :: m' at hm'
    have hj : j < x₁.length := by
      have := congrArg List.length hm'
      simp [finite_index_list] at this
      omega
    obtain ⟨com_108, h_mem_588⟩ := index_list_split d j x₁.length hj
    have hsplit : x₁ ++ y₂ = finite_index_list d j ++ bounded_degree_index d j :: (com_108 ++ y₂) := by
      rw [hk, h_mem_588]; simp
    have hr : ∀ a, (finite_index_list d j).getLast? = some a → e ≠ a := by
      intro a ha h_loc_7203
      have := (List.isChain_append.1 (hm' ▸ hm : CompatibleValuationFamily (finite_index_list d j ++ e :: m'))).2.2 a ha e (by simp)
      exact this h_loc_7203.symm
    rw [hsplit, hm', exists_linear_derivation_matrix _ _ _ (hsplit ▸ h_loc_10644) (hm' ▸ hm) (by
      intro a ha; simp only [List.head?_cons, Option.some.injEq] at ha ⊢; rw [← ha]; exact fun h => he (Option.some.inj h))]
    exact index_step_difference j e he hr

end w_arith.PolynomialLinearAlgebra_1.Order

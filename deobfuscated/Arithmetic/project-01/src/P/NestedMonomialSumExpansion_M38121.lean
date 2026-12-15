module

public import P.FgAdjoinAndIsTranscendenceBasis_M03602

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

namespace polynomial_part

private def adjusted_multiplicity (n : ℕ) (e : List ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => e.getD i 0

private lemma adjusted_multiplicity_apply (n : ℕ) (e : List ℕ) (i : Fin n) : adjusted_multiplicity n e i = e.getD i 0 := rfl

private lemma constant_mul_prod_pow_eq_monomial (n : ℕ) (t : List ℕ × ℤ) :
    C t.2 * ∏ i : Fin n, X i ^ t.1.getD i 0 = monomial (adjusted_multiplicity n t.1) t.2 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
  rfl

private lemma homogeneous_dot_product_nil (n : ℕ) : exists_homogeneous_dot_product n [] = 0 := by simp [exists_homogeneous_dot_product]

private lemma polynomial_of_terms_cons (n : ℕ) (t : List ℕ × ℤ) (c : polynomial_part) :
    exists_homogeneous_dot_product n (t :: c) = C t.2 * ∏ i : Fin n, X i ^ t.1.getD i 0 + exists_homogeneous_dot_product n c := by
  simp only [exists_homogeneous_dot_product, List.map_cons, List.sum_cons]

private lemma homogeneous_dot_product_cons (n : ℕ) (t : List ℕ × ℤ) (c : polynomial_part) :
    exists_homogeneous_dot_product n (t :: c) = monomial (adjusted_multiplicity n t.1) t.2 + exists_homogeneous_dot_product n c := by
  rw [polynomial_of_terms_cons, constant_mul_prod_pow_eq_monomial]

private lemma homogeneous_polynomial_append (n : ℕ) (p q : polynomial_part) :
    exists_homogeneous_dot_product n (p ++ q) = exists_homogeneous_dot_product n p + exists_homogeneous_dot_product n q := by
  simp [exists_homogeneous_dot_product]

private lemma get_default_map_range_2 (m i : ℕ) (f : ℕ → ℕ) :
    ((List.range m).map f).getD i 0 = if i < m then f i else 0 := by
  by_cases h : i < m <;> simp [List.getD_eq_getElem?_getD, h]

private lemma get_d_replicate_append_one (i j : ℕ) :
    (List.replicate i 0 ++ [1]).getD j 0 = if j = i then 1 else 0 := by
  rcases lt_trichotomy j i with h | rfl | h
  · rw [List.getD_append _ _ _ _ (by simpa using h), List.getD_replicate (x := 0) h]
    simp [h.ne]
  · rw [List.getD_append_right _ _ _ _ (by simp)]
    simp
  · rw [List.getD_append_right _ _ _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    simp [h.ne']

private lemma get_default_take_eq_if (e : List ℕ) (n j : ℕ) :
    (e.take n).getD j 0 = if j < n then e.getD j 0 else 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take]
  split_ifs <;> simp

private lemma get_d_add_exponents (e f : List ℕ) (i : ℕ) :
    (combine_exponent_lists e f).getD i 0 = e.getD i 0 + f.getD i 0 := by
  unfold combine_exponent_lists
  rw [get_default_map_range_2]
  split_ifs with h
  · rfl
  · simp only [lt_max_iff, not_or, not_lt] at h
    rw [List.getD_eq_default _ _ h.1, List.getD_eq_default _ _ h.2]

private lemma adjusted_multiplicity_add (n : ℕ) (e f : List ℕ) :
    adjusted_multiplicity n (combine_exponent_lists e f) = adjusted_multiplicity n e + adjusted_multiplicity n f := by
  ext i
  rw [Finsupp.add_apply, adjusted_multiplicity_apply, adjusted_multiplicity_apply, adjusted_multiplicity_apply, get_d_add_exponents]

private lemma adjusted_multiplicity_single (n i : ℕ) (hi : i < n) :
    adjusted_multiplicity n (List.replicate i 0 ++ [1]) = Finsupp.single ⟨i, hi⟩ 1 := by
  ext j
  rw [adjusted_multiplicity_apply, get_d_replicate_append_one, Finsupp.single_apply]
  simp [Fin.ext_iff, eq_comm]

private lemma homogeneous_component_add (n : ℕ) (p q : polynomial_part) :
    (add p q).exists_homogeneous_dot_product n = p.exists_homogeneous_dot_product n + q.exists_homogeneous_dot_product n :=
  homogeneous_polynomial_append n p q

private lemma polynomial_of_neg (n : ℕ) (p : polynomial_part) : (exi_106 p).exists_homogeneous_dot_product n = -p.exists_homogeneous_dot_product n := by
  induction p with
  | nil => simp [exi_106, homogeneous_dot_product_nil]
  | cons t p ih =>
    have : exi_106 (t :: p) = (t.1, -t.2) :: exi_106 p := rfl
    rw [this, homogeneous_dot_product_cons, ih, homogeneous_dot_product_cons, neg_add, map_neg]

private lemma homogeneous_polynomial_combine (n : ℕ) (p q : polynomial_part) :
    (fg_adjoin_and_is_transcendence_basis p q).exists_homogeneous_dot_product n = p.exists_homogeneous_dot_product n - q.exists_homogeneous_dot_product n := by
  rw [fg_adjoin_and_is_transcendence_basis, homogeneous_component_add, polynomial_of_neg, sub_eq_add_neg]

private lemma polynomial_of_mul_monomial (n : ℕ) (s : List ℕ × ℤ) (q : polynomial_part) :
    exists_homogeneous_dot_product n (q.map fun t => (combine_exponent_lists s.1 t.1, s.2 * t.2)) =
      monomial (adjusted_multiplicity n s.1) s.2 * exists_homogeneous_dot_product n q := by
  induction q with
  | nil => simp [homogeneous_dot_product_nil]
  | cons t q ih =>
    rw [List.map_cons, homogeneous_dot_product_cons, homogeneous_dot_product_cons, ih, mul_add, monomial_mul_monomial, adjusted_multiplicity_add]

private lemma homogeneous_evaluation_mul (n : ℕ) (p q : polynomial_part) :
    (mul p q).exists_homogeneous_dot_product n = p.exists_homogeneous_dot_product n * q.exists_homogeneous_dot_product n := by
  induction p with
  | nil => simp [mul, homogeneous_dot_product_nil]
  | cons s p ih =>
    rw [mul, List.flatMap_cons, homogeneous_polynomial_append, ← mul, ih, polynomial_of_mul_monomial, homogeneous_dot_product_cons, add_mul]

private lemma const_to_mv_polynomial (n : ℕ) (a : ℤ) : (const a).exists_homogeneous_dot_product n = C a := by
  simp [const, exists_homogeneous_dot_product]

private lemma homogeneous_evaluation_pow (n : ℕ) (p : polynomial_part) (k : ℕ) : (pow p k).exists_homogeneous_dot_product n = p.exists_homogeneous_dot_product n ^ k := by
  induction k with
  | zero => simp [pow, const_to_mv_polynomial]
  | succ k ih => rw [pow, homogeneous_evaluation_mul, ih, pow_succ']

private lemma lattice_coordinate_eq_variable (n i : ℕ) (hi : i < n) : (exists_complex_lattice_realization i).exists_homogeneous_dot_product n = X ⟨i, hi⟩ := by
  rw [exists_complex_lattice_realization, homogeneous_dot_product_cons, homogeneous_dot_product_nil, add_zero, adjusted_multiplicity_single n i hi]
  rfl


private lemma adjusted_multiplicity_decrement (n i : ℕ) (hi : i < n) (e : List ℕ) :
    adjusted_multiplicity n ((List.range (max e.length (i + 1))).map
      (fun j => if j = i then e.getD j 0 - 1 else e.getD j 0)) =
      adjusted_multiplicity n e - Finsupp.single ⟨i, hi⟩ 1 := by
  ext j
  rw [adjusted_multiplicity_apply, get_default_map_range_2, Finsupp.tsub_apply, adjusted_multiplicity_apply, Finsupp.single_apply]
  have key : (⟨i, hi⟩ : Fin n) = j ↔ (j : ℕ) = i := by rw [Fin.ext_iff, eq_comm]
  simp only [key]
  by_cases hj : (j : ℕ) = i
  · simp [hj]
  · split_ifs with hl
    · simp
    · simp only [lt_max_iff, not_or, not_lt] at hl
      rw [List.getD_eq_default _ _ hl.1]
      simp

private lemma pderiv_homogeneous_representation (n i : ℕ) (hi : i < n) (p : polynomial_part) :
    (polynomial_part.bounded_of_pderiv_relations i p).exists_homogeneous_dot_product n = MvPolynomial.pderiv ⟨i, hi⟩ (p.exists_homogeneous_dot_product n) := by
  induction p with
  | nil => simp [polynomial_part.bounded_of_pderiv_relations, homogeneous_dot_product_nil]
  | cons t p ih =>
    rw [polynomial_part.bounded_of_pderiv_relations, List.map_cons, ← polynomial_part.bounded_of_pderiv_relations, homogeneous_dot_product_cons, homogeneous_dot_product_cons, map_add, ih,
      MvPolynomial.pderiv_monomial, adjusted_multiplicity_decrement n i hi]
    rfl

private lemma homogeneous_polynomial_trunc (n : ℕ) (p : polynomial_part) :
    (trunc n p).exists_homogeneous_dot_product (n + 1) = rename Fin.castSucc (p.exists_homogeneous_dot_product n) := by
  induction p with
  | nil => simp [trunc, homogeneous_dot_product_nil]
  | cons t p ih =>
    rw [trunc, List.map_cons, ← trunc, polynomial_of_terms_cons, polynomial_of_terms_cons, ih, map_add]
    congr 1
    rw [Fin.prod_univ_castSucc]
    simp only [get_default_take_eq_if, Fin.val_castSucc, Fin.is_lt, ite_true, Fin.val_last, lt_irrefl,
      ite_false, pow_zero, mul_one, map_mul, rename_C, map_prod, map_pow, rename_X]

private lemma prod_pow_unit_exponent (n i : ℕ) (hi : i < n) (a : ℤ) :
    C a * ∏ j : Fin n, X j ^ (List.replicate i 0 ++ [1]).getD j 0 = C a * X ⟨i, hi⟩ := by
  have h := constant_mul_prod_pow_eq_monomial n (List.replicate i 0 ++ [1], a)
  simp only at h
  rw [h, adjusted_multiplicity_single n i hi, C_mul_X_eq_monomial]

private lemma polynomial_of_linear_form (n : ℕ) (lam : List ℤ) (h : lam.length = n) :
    (exists_taylor_dominance lam).exists_homogeneous_dot_product n = ∑ l : Fin n, C (lam.getD l 0) * X l := by
  subst h
  rw [exists_taylor_dominance, ← List.map_coe_finRange_eq_range, List.map_map, Fin.sum_univ_def]
  unfold exists_homogeneous_dot_product
  rw [List.map_map]
  apply congrArg
  apply List.map_congr_left
  intro l _
  exact prod_pow_unit_exponent _ _ l.2 _

private lemma homogeneous_polynomial_shift (n : ℕ) (lam : List ℤ) (p : polynomial_part) (h : lam.length = n) :
    (shift_polynomial_part n lam p).exists_homogeneous_dot_product n =
      aeval (Fin.lastCases (∑ l : Fin n, C (lam.getD l 0) * X l) X) (p.exists_homogeneous_dot_product (n + 1)) := by
  induction p with
  | nil => simp [shift_polynomial_part, homogeneous_dot_product_nil]
  | cons t p ih =>
    rw [shift_polynomial_part, List.flatMap_cons, homogeneous_polynomial_append, ← shift_polynomial_part, ih, homogeneous_evaluation_mul, homogeneous_evaluation_pow,
      polynomial_of_linear_form n lam h, polynomial_of_terms_cons, homogeneous_dot_product_nil, add_zero, polynomial_of_terms_cons, map_add]
    congr 1
    rw [Fin.prod_univ_castSucc]
    simp only [get_default_take_eq_if, Fin.is_lt, ite_true, Fin.val_castSucc, Fin.val_last, map_mul, aeval_C,
      map_prod, map_pow, aeval_X, Fin.lastCases_castSucc, Fin.lastCases_last, algebraMap_eq]
    rw [mul_assoc]

private lemma dot_product_eq_sum_of_products (n : ℕ) (l : List (polynomial_part × polynomial_part)) :
    (weierstrass_sum_sub_coordinates l).exists_homogeneous_dot_product n = (l.map fun x => x.1.exists_homogeneous_dot_product n * x.2.exists_homogeneous_dot_product n).sum := by
  induction l with
  | nil => simp [weierstrass_sum_sub_coordinates, homogeneous_dot_product_nil]
  | cons x l ih =>
    have : weierstrass_sum_sub_coordinates (x :: l) = add (mul x.1 x.2) (weierstrass_sum_sub_coordinates l) := rfl
    rw [this, homogeneous_component_add, homogeneous_evaluation_mul, ih, List.map_cons, List.sum_cons]


private lemma coeff_homogeneous_polynomial_cons (n : ℕ) (t : List ℕ × ℤ) (c : polynomial_part) (m : Fin n →₀ ℕ) :
    (exists_homogeneous_dot_product n (t :: c)).coeff m = (if adjusted_multiplicity n t.1 = m then t.2 else 0) + (exists_homogeneous_dot_product n c).coeff m := by
  rw [homogeneous_dot_product_cons]
  simp [coeff_monomial]

private lemma prefix_eq_iff_multiplicity_eq (n : ℕ) (e f : List ℕ) :
    ((List.range n).all fun i => e.getD i 0 == f.getD i 0) = true ↔
      adjusted_multiplicity n e = adjusted_multiplicity n f := by
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq, Finsupp.ext_iff, adjusted_multiplicity_apply]
  exact ⟨fun h i => h i i.2, fun h i hi => h ⟨i, hi⟩⟩

private lemma projective_coefficient_eq_coeff (n : ℕ) (c : polynomial_part) (e : List ℕ) :
    projective_coefficient n c e = (exists_homogeneous_dot_product n c).coeff (adjusted_multiplicity n e) := by
  induction c with
  | nil => simp [projective_coefficient, homogeneous_dot_product_nil]
  | cons t c ih =>
    rw [coeff_homogeneous_polynomial_cons, ← ih]
    unfold projective_coefficient
    rw [List.filter_cons]
    by_cases h : adjusted_multiplicity n t.1 = adjusted_multiplicity n e
    · simp only [prefix_eq_iff_multiplicity_eq, h, ↓reduceIte, List.map_cons, List.sum_cons]
    · simp only [prefix_eq_iff_multiplicity_eq, h, ↓reduceIte, zero_add]

private lemma nested_monomial_sum_expansion (n : ℕ) (c : polynomial_part) (m : Fin n →₀ ℕ)
    (h : (exists_homogeneous_dot_product n c).coeff m ≠ 0) : ∃ t ∈ c, adjusted_multiplicity n t.1 = m := by
  induction c with
  | nil => simp [homogeneous_dot_product_nil] at h
  | cons t c ih =>
    rw [coeff_homogeneous_polynomial_cons] at h
    by_cases ht : adjusted_multiplicity n t.1 = m
    · exact ⟨t, List.mem_cons_self, ht⟩
    · simp only [ht, ↓reduceIte, zero_add] at h
      obtain ⟨s, hs, e⟩ := ih h
      exact ⟨s, List.mem_cons_of_mem _ hs, e⟩

private lemma compare_polynomial_parts_iff (n : ℕ) (p q : polynomial_part) : compare_polynomial_parts n p q = true ↔ p.exists_homogeneous_dot_product n = q.exists_homogeneous_dot_product n := by
  unfold compare_polynomial_parts
  rw [List.all_eq_true]
  simp only [beq_iff_eq, projective_coefficient_eq_coeff]
  constructor
  · intro h
    ext m
    by_contra eva_108
    have exists_linear_derivation_matrix : (exists_homogeneous_dot_product n p).coeff m ≠ 0 ∨ (exists_homogeneous_dot_product n q).coeff m ≠ 0 := by
      by_contra h'
      push Not at h'
      exact eva_108 (h'.1.trans h'.2.symm)
    obtain ⟨t, ht, rfl⟩ : ∃ t ∈ p ++ q, adjusted_multiplicity n t.1 = m := by
      rcases exists_linear_derivation_matrix with h1 | h1
      · obtain ⟨t, ht, e⟩ := nested_monomial_sum_expansion n p m h1
        exact ⟨t, List.mem_append_left _ ht, e⟩
      · obtain ⟨t, ht, e⟩ := nested_monomial_sum_expansion n q m h1
        exact ⟨t, List.mem_append_right _ ht, e⟩
    exact eva_108 (h t ht)
  · intro h t _
    rw [h]

private lemma vars_of_check_polynomial (n : ℕ) (ok : ℕ → Bool) (p : polynomial_part) (h : check_polynomial_part n ok p = true) :
    ∀ v ∈ (p.exists_homogeneous_dot_product n).vars, ok v = true := by
  intro v wed_100
  rw [mem_vars_iff_mem_support] at wed_100
  obtain ⟨d, hd, h_loc_15804⟩ := wed_100
  obtain ⟨t, ht, rfl⟩ := nested_monomial_sum_expansion n p d (mem_support_iff.1 hd)
  unfold check_polynomial_part at h
  rw [List.all_eq_true] at h
  have h1 := h t ht
  rw [List.all_eq_true] at h1
  have h2 := h1 v (List.mem_range.2 v.2)
  rw [Finsupp.mem_support_iff, adjusted_multiplicity_apply] at h_loc_15804
  rw [Bool.or_eq_true, beq_iff_eq] at h2
  exact h2.resolve_right h_loc_15804

private lemma degree_of_lt_of_exponents (n : ℕ) (i : Fin n) (d : ℕ) (p : polynomial_part) (hd : 0 < d)
    (h : ∀ t ∈ p, t.1.getD i 0 < d) : (p.exists_homogeneous_dot_product n).degreeOf i < d := by
  rw [degreeOf_lt_iff hd]
  intro m hm
  obtain ⟨t, ht, rfl⟩ := nested_monomial_sum_expansion n p m (mem_support_iff.1 hm)
  exact h t ht

private lemma sum_take_eq_sum_get_d (e : List ℕ) (n : ℕ) : (e.take n).sum = ∑ i : Fin n, e.getD i 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.take_add_one, List.sum_append, ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, List.getD_eq_getElem?_getD]
    cases e[n]? <;> simp

private lemma total_degree_le_size (n : ℕ) (p : polynomial_part) :
    (p.exists_homogeneous_dot_product n).totalDegree ≤ size n p := by
  unfold totalDegree
  apply Finset.sup_le
  intro m hm
  obtain ⟨t, ht, rfl⟩ := nested_monomial_sum_expansion n p m (mem_support_iff.1 hm)
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simp only [adjusted_multiplicity_apply]
  rw [← sum_take_eq_sum_get_d]
  unfold size
  exact le_trans (Nat.le_add_right _ _) (List.le_sum_of_mem (List.mem_map_of_mem ht))

private lemma abs_coeff_le_size_1 (n : ℕ) (p : polynomial_part) (a : Fin n →₀ ℕ) :
    |(p.exists_homogeneous_dot_product n).coeff a| ≤ size n p := by
  induction p with
  | nil => simp [homogeneous_dot_product_nil, size]
  | cons t p ih =>
    have hs : size n (t :: p) = (t.1.take n).sum + t.2.natAbs + size n p := by
      simp only [size, List.map_cons, List.sum_cons]
    rw [coeff_homogeneous_polynomial_cons, hs, Nat.cast_add, Nat.cast_add]
    have h1 : |(if adjusted_multiplicity n t.1 = a then t.2 else 0)| ≤ (t.2.natAbs : ℤ) := by
      split_ifs
      · exact (Int.abs_eq_natAbs _).le
      · simp
    have h2 : (0 : ℤ) ≤ ((t.1.take n).sum : ℕ) := Nat.cast_nonneg _
    have h3 := abs_add_le (if adjusted_multiplicity n t.1 = a then t.2 else 0) ((exists_homogeneous_dot_product n p).coeff a)
    linarith

end polynomial_part

open polynomial_part in
theorem sparse_polynomial_rules_hold : sparse_polynomial_rules :=
  ⟨homogeneous_component_add, homogeneous_polynomial_combine, homogeneous_evaluation_mul, homogeneous_evaluation_pow, const_to_mv_polynomial, lattice_coordinate_eq_variable, pderiv_homogeneous_representation,
    fun n lam p h => homogeneous_polynomial_shift n lam p h, homogeneous_polynomial_trunc, dot_product_eq_sum_of_products, compare_polynomial_parts_iff,
    vars_of_check_polynomial, fun n p => ⟨total_degree_le_size n p, abs_coeff_le_size_1 n p⟩,
    fun n i d p hd h => degree_of_lt_of_exponents n i d p hd h⟩

end w_arith.AbelianHeights_1

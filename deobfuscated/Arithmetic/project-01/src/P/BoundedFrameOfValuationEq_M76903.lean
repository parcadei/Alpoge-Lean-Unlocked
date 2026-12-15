module
public import P.FgAdjoinAndIsTranscendenceBasis_M03602

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial polynomial_part

namespace sparse_polynomial_rules

variable (automorphism_compatible_of_map_constants : sparse_polynomial_rules)
include automorphism_compatible_of_map_constants

private lemma homogeneous_component_add (n : ℕ) (p q : polynomial_part) :
    (add p q).exists_homogeneous_dot_product n = p.exists_homogeneous_dot_product n + q.exists_homogeneous_dot_product n := automorphism_compatible_of_map_constants.1 n p q

private lemma homogeneous_polynomial_combine (n : ℕ) (p q : polynomial_part) :
    (fg_adjoin_and_is_transcendence_basis p q).exists_homogeneous_dot_product n = p.exists_homogeneous_dot_product n - q.exists_homogeneous_dot_product n := automorphism_compatible_of_map_constants.2.1 n p q

private lemma homogeneous_evaluation_mul (n : ℕ) (p q : polynomial_part) :
    (mul p q).exists_homogeneous_dot_product n = p.exists_homogeneous_dot_product n * q.exists_homogeneous_dot_product n := automorphism_compatible_of_map_constants.2.2.1 n p q

private lemma homogeneous_evaluation_pow (n : ℕ) (p : polynomial_part) (k : ℕ) :
    (pow p k).exists_homogeneous_dot_product n = p.exists_homogeneous_dot_product n ^ k := automorphism_compatible_of_map_constants.2.2.2.1 n p k

private lemma lattice_coordinate_eq_variable (n i : ℕ) (hi : i < n) : (exists_complex_lattice_realization i).exists_homogeneous_dot_product n = X ⟨i, hi⟩ :=
  automorphism_compatible_of_map_constants.2.2.2.2.2.1 n i hi

private lemma pderiv_homogeneous_representation (n i : ℕ) (hi : i < n) (p : polynomial_part) :
    (polynomial_part.bounded_of_pderiv_relations i p).exists_homogeneous_dot_product n = MvPolynomial.pderiv ⟨i, hi⟩ (p.exists_homogeneous_dot_product n) :=
  automorphism_compatible_of_map_constants.2.2.2.2.2.2.1 n i hi p

private lemma homogeneous_polynomial_shift (n : ℕ) (lam : List ℤ) (p : polynomial_part) (h : lam.length = n) :
    (shift_polynomial_part n lam p).exists_homogeneous_dot_product n =
      aeval (Fin.lastCases (∑ l : Fin n, C (lam.getD l 0) * X l) X) (p.exists_homogeneous_dot_product (n + 1)) :=
  automorphism_compatible_of_map_constants.2.2.2.2.2.2.2.1 n lam p h

private lemma homogeneous_polynomial_trunc (n : ℕ) (p : polynomial_part) :
    (trunc n p).exists_homogeneous_dot_product (n + 1) = rename Fin.castSucc (p.exists_homogeneous_dot_product n) := automorphism_compatible_of_map_constants.2.2.2.2.2.2.2.2.1 n p

private lemma dot_product_eq_sum_of_products (n : ℕ) (l : List (polynomial_part × polynomial_part)) :
    (weierstrass_sum_sub_coordinates l).exists_homogeneous_dot_product n = (l.map fun x => x.1.exists_homogeneous_dot_product n * x.2.exists_homogeneous_dot_product n).sum :=
  automorphism_compatible_of_map_constants.2.2.2.2.2.2.2.2.2.1 n l

private lemma compare_polynomial_parts_iff (n : ℕ) (p q : polynomial_part) : compare_polynomial_parts n p q = true ↔ p.exists_homogeneous_dot_product n = q.exists_homogeneous_dot_product n :=
  automorphism_compatible_of_map_constants.2.2.2.2.2.2.2.2.2.2.1 n p q

private lemma vars_satisfy_predicate (n : ℕ) (ok : ℕ → Bool) (p : polynomial_part) (h : check_polynomial_part n ok p = true)
    (v : Fin n) (wed_100 : v ∈ (p.exists_homogeneous_dot_product n).vars) : ok v = true :=
  automorphism_compatible_of_map_constants.2.2.2.2.2.2.2.2.2.2.2.1 n ok p h v wed_100

private lemma weierstrass_difference_eval_zero {K : Type} [CommRing K] {n : ℕ} (x : Fin n → K)
    (l : List (polynomial_part × polynomial_part)) (h : ∀ p ∈ l, aeval x (p.2.exists_homogeneous_dot_product n) = 0) :
    aeval x ((weierstrass_sum_sub_coordinates l).exists_homogeneous_dot_product n) = 0 := by
  rw [automorphism_compatible_of_map_constants.dot_product_eq_sum_of_products, map_list_sum, List.map_map]
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
  simp [h p hp]

private lemma aeval_shift_polynomial_part_eq_aeval_last_cases {K : Type} [CommRing K] {n : ℕ} {lam : List ℤ}
    (homogeneous_pred : lam.length = n) (x : Fin n → K) (p : polynomial_part) :
    aeval x ((shift_polynomial_part n lam p).exists_homogeneous_dot_product n) =
      aeval (Fin.lastCases (∑ l : Fin n, (lam.getD l 0 : K) * x l) x) (p.exists_homogeneous_dot_product (n + 1)) := by
  rw [automorphism_compatible_of_map_constants.homogeneous_polynomial_shift n lam p homogeneous_pred, ← AlgHom.comp_apply, comp_aeval]
  have hf : (fun i => aeval x (Fin.lastCases (∑ l : Fin n, C (lam.getD l 0) * X l) X i)) =
      Fin.lastCases (∑ l : Fin n, (lam.getD l 0 : K) * x l) x := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [map_sum]
    · simp
  rw [hf]

end sparse_polynomial_rules

namespace PolynomialLeadingData

private structure LeadingPartConditions (n : ℕ) (s : PolynomialLeadingData) (ρ finite_condition_of_radial_contraction : List polynomial_part) : Prop where
  polynomial_list_length : s.auxiliary_graph_polynomial.length = n
  others_nodup : s.others.Nodup
  others_lt : ∀ x ∈ s.others, x < n
  degree_pos : 0 < s.degree
  length_eq_others : s.polynomial_parts.length = s.others.length
  leading_test_eq_true : check_polynomial_part (n + 1) (s.boundary_flag_coefficient_bound n) s.leading = true
  remainder_vars_valid : check_polynomial_part (n + 1) (fun i => s.boundary_flag_coefficient_bound n i || i == n) s.remainder = true
  remainder_lt : ∀ t ∈ s.remainder, t.1.getD n 0 < s.degree
  denominator_check : check_polynomial_part (n + 1) (s.boundary_flag_coefficient_bound n) s.denominator = true
  list_entries_check :
    ∀ h ∈ s.polynomial_parts, check_polynomial_part (n + 1) (fun i => s.boundary_flag_coefficient_bound n i || i == n) h = true
  discriminant_vars_valid : check_polynomial_part (n + 1) (s.boundary_flag_coefficient_bound n) s.discriminant = true
  exists_integer_of_power_basis_exists_root : compare_polynomial_parts (n + 1) (add (mul s.exists_integer_of_power_basis_exists_root.1 (s.augmented_integer_poly n))
    (mul s.exists_integer_of_power_basis_exists_root.2 (polynomial_part.bounded_of_pderiv_relations n (s.augmented_integer_poly n)))) s.discriminant = true
  leading_mul_eq_delta : compare_polynomial_parts (n + 1) (mul s.leading s.intermediate_field_of_pair.1) s.delta = true
  period_matrix_action_mul : compare_polynomial_parts (n + 1) (mul s.denominator s.intermediate_field_of_pair.2.1) s.delta = true
  discriminant_mul_eq_delta : compare_polynomial_parts (n + 1) (mul s.discriminant s.intermediate_field_of_pair.2.2.1) s.delta = true
  minor_mul_eq_up_to_sign : compare_polynomial_parts (n + 1) (mul (mul (polynomial_part.bounded_of_pderiv_relations n (s.augmented_integer_poly n))
    (pow s.denominator s.others.length)) s.intermediate_field_of_pair.2.2.2) s.delta = true
  membership_length : s.membership.length = ρ.length
  membership : ∀ x ∈ (ρ.map (trunc n)).zip s.membership, x.2.length = (s.equations n).length ∧
    compare_polynomial_parts (n + 1) (mul s.delta x.1) (weierstrass_sum_sub_coordinates (x.2.zip (s.equations n))) = true
  cover_length : s.cover.length = (s.equations n).length
  cover : ∀ x ∈ (s.equations n).zip s.cover, x.2.1.length = ρ.length ∧
    x.2.2.length = finite_condition_of_radial_contraction.length ∧
    compare_polynomial_parts n (mul (pow (shift_polynomial_part n s.auxiliary_graph_polynomial s.delta) s.degree_bound_6)
      (pow (shift_polynomial_part n s.auxiliary_graph_polynomial x.1) s.degree_bound_6))
      (add (weierstrass_sum_sub_coordinates (x.2.1.zip ρ)) (weierstrass_sum_sub_coordinates (x.2.2.zip finite_condition_of_radial_contraction))) = true

private lemma leading_part_conditions_of_check {n : ℕ} {s : PolynomialLeadingData} {ρ finite_condition_of_radial_contraction : List polynomial_part}
    (h : s.check n ρ finite_condition_of_radial_contraction = true) : s.LeadingPartConditions n ρ finite_condition_of_radial_contraction := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, abv_100⟩, h7⟩, h_loc_9582⟩, h_loc_102⟩, hlo_156⟩, h_loc_5274⟩, h12⟩,
    h13⟩, h_le_3817⟩, h_lt_190⟩, h_lt_382⟩, h_loc_7572⟩, h_le_5742⟩, h_loc_4145⟩, h_le_6587⟩ := h
  exact ⟨h1, h2, h3, h4, h5, abv_100, h7, h_loc_9582, h_loc_102, hlo_156, h_loc_5274, h12, h13, h_le_3817, h_lt_190, h_lt_382, h_loc_7572, h_le_5742, h_loc_4145,
    fun x hx => ⟨(h_le_6587 x hx).1.1, (h_le_6587 x hx).1.2, (h_le_6587 x hx).2⟩⟩

variable (n : ℕ) (s : PolynomialLeadingData)

private lemma boundary_flag_false_iff (i : ℕ) : s.boundary_flag_coefficient_bound n i = false ↔ i = n ∨ i ∈ s.others := by
  by_cases h : i = n <;> simp [boundary_flag_coefficient_bound, h]

private def selected_indices : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun i => s.boundary_flag_coefficient_bound n i = false

private lemma mem_extended_indices_iff (i : Fin (n + 1)) :
    i ∈ s.selected_indices n ↔ (i : ℕ) = n ∨ (i : ℕ) ∈ s.others := by
  simp [selected_indices, boundary_flag_false_iff]

private lemma last_mem_index_set : Fin.last n ∈ s.selected_indices n :=
  (mem_extended_indices_iff n s _).2 (Or.inl (Fin.val_last n))

private def indexed_polynomial_part (i : ℕ) : polynomial_part :=
  if i = n then s.augmented_integer_poly n
  else fg_adjoin_and_is_transcendence_basis (mul s.denominator (exists_complex_lattice_realization i)) (s.polynomial_parts.getD (s.others.idxOf i) [])

variable {n s} {ρ finite_condition_of_radial_contraction : List polynomial_part}

private lemma indexed_part_mem_polynomial_parts (hc : s.LeadingPartConditions n ρ finite_condition_of_radial_contraction) {i : ℕ} (hi : i ∈ s.others) :
    s.polynomial_parts.getD (s.others.idxOf i) [] ∈ s.polynomial_parts := by
  have hk : s.others.idxOf i < s.polynomial_parts.length := by
    rw [hc.length_eq_others]; exact List.idxOf_lt_length_of_mem hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  exact List.getElem_mem hk

variable (automorphism_compatible_of_map_constants : sparse_polynomial_rules)
include automorphism_compatible_of_map_constants

private lemma vars_disjoint_of_test {p : polynomial_part} (h : check_polynomial_part (n + 1) (s.boundary_flag_coefficient_bound n) p = true) :
    ∀ v ∈ (p.exists_homogeneous_dot_product (n + 1)).vars, v ∉ s.selected_indices n := by
  intro v wed_100 hmem
  have := automorphism_compatible_of_map_constants.vars_satisfy_predicate (n + 1) _ p h v wed_100
  simp only [selected_indices, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  rw [hmem] at this
  exact Bool.false_ne_true this

private lemma augmented_variables_subset_or_last {p : polynomial_part}
    (h : check_polynomial_part (n + 1) (fun i => s.boundary_flag_coefficient_bound n i || i == n) p = true) :
    ∀ v ∈ (p.exists_homogeneous_dot_product (n + 1)).vars, v ∉ s.selected_indices n ∨ v = Fin.last n := by
  intro v wed_100
  have := automorphism_compatible_of_map_constants.vars_satisfy_predicate (n + 1) _ p h v wed_100
  simp only [Bool.or_eq_true, beq_iff_eq] at this
  rcases this with h' | h'
  · left
    intro hmem
    simp only [selected_indices, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rw [hmem] at h'
    exact Bool.false_ne_true h'
  · exact Or.inr (Fin.ext h')

private lemma polynomial_leading_term :
    (s.augmented_integer_poly n).exists_homogeneous_dot_product (n + 1) =
      s.leading.exists_homogeneous_dot_product (n + 1) * X (Fin.last n) ^ s.degree + s.remainder.exists_homogeneous_dot_product (n + 1) := by
  rw [augmented_integer_poly, automorphism_compatible_of_map_constants.homogeneous_component_add, automorphism_compatible_of_map_constants.homogeneous_evaluation_mul, automorphism_compatible_of_map_constants.homogeneous_evaluation_pow,
    automorphism_compatible_of_map_constants.lattice_coordinate_eq_variable (n + 1) n (Nat.lt_succ_self n)]
  rfl

private lemma augmented_vars_satisfy_condition (hc : s.LeadingPartConditions n ρ finite_condition_of_radial_contraction) :
    ∀ v ∈ ((s.augmented_integer_poly n).exists_homogeneous_dot_product (n + 1)).vars,
      v ∉ s.selected_indices n ∨ v = Fin.last n := by
  intro v wed_100
  rw [polynomial_leading_term automorphism_compatible_of_map_constants] at wed_100
  rcases Finset.mem_union.1 (vars_add_subset _ _ wed_100) with h | h
  · rcases Finset.mem_union.1 (vars_mul _ _ h) with h | h
    · exact Or.inl (vars_disjoint_of_test automorphism_compatible_of_map_constants hc.leading_test_eq_true v h)
    · right
      have := vars_pow _ _ h
      rw [vars_X] at this
      exact Finset.mem_singleton.1 this
  · exact augmented_variables_subset_or_last automorphism_compatible_of_map_constants hc.remainder_vars_valid v h

omit automorphism_compatible_of_map_constants in
private lemma homogeneous_product_eq_augmented :
    (s.indexed_polynomial_part n (Fin.last n : ℕ)).exists_homogeneous_dot_product (n + 1) =
      (s.augmented_integer_poly n).exists_homogeneous_dot_product (n + 1) := by
  rw [indexed_polynomial_part]
  simp only [Fin.val_last, ↓reduceIte]

private lemma indexed_part_homogeneous_product (i : Fin (n + 1)) (hi : (i : ℕ) ≠ n) :
    (s.indexed_polynomial_part n i).exists_homogeneous_dot_product (n + 1) = s.denominator.exists_homogeneous_dot_product (n + 1) * X i -
      (s.polynomial_parts.getD (s.others.idxOf (i : ℕ)) []).exists_homogeneous_dot_product (n + 1) := by
  rw [indexed_polynomial_part]
  simp only [hi, ↓reduceIte]
  rw [automorphism_compatible_of_map_constants.homogeneous_polynomial_combine, automorphism_compatible_of_map_constants.homogeneous_evaluation_mul, automorphism_compatible_of_map_constants.lattice_coordinate_eq_variable (n + 1) i i.isLt, Fin.eta]

private lemma vars_equation_subset (hc : s.LeadingPartConditions n ρ finite_condition_of_radial_contraction) (i : Fin (n + 1))
    (hi : i ∈ s.selected_indices n) :
    ∀ v ∈ ((s.indexed_polynomial_part n i).exists_homogeneous_dot_product (n + 1)).vars,
      v ∉ s.selected_indices n ∨ v = Fin.last n ∨ v = i := by
  intro v wed_100
  by_cases combine_arithmetic_bounds : (i : ℕ) = n
  · rw [indexed_polynomial_part] at wed_100
    simp only [combine_arithmetic_bounds, ↓reduceIte] at wed_100
    rcases augmented_vars_satisfy_condition automorphism_compatible_of_map_constants hc v wed_100 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · have hmem : (i : ℕ) ∈ s.others := ((mem_extended_indices_iff n s i).1 hi).resolve_left combine_arithmetic_bounds
    rw [indexed_part_homogeneous_product automorphism_compatible_of_map_constants i combine_arithmetic_bounds] at wed_100
    rcases Finset.mem_union.1 ((vars_sub_subset ..) wed_100) with h | h
    · rcases Finset.mem_union.1 (vars_mul _ _ h) with h | h
      · exact Or.inl (vars_disjoint_of_test automorphism_compatible_of_map_constants hc.denominator_check v h)
      · rw [vars_X] at h
        exact Or.inr (Or.inr (Finset.mem_singleton.1 h))
    · rcases augmented_variables_subset_or_last automorphism_compatible_of_map_constants
        (hc.list_entries_check _ (indexed_part_mem_polynomial_parts hc hmem)) v h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)

private lemma equation_derivative_eq_denominator (hc : s.LeadingPartConditions n ρ finite_condition_of_radial_contraction) (i : Fin (n + 1))
    (hi : i ∈ s.selected_indices n) (combine_arithmetic_bounds : (i : ℕ) ≠ n) :
    pderiv i ((s.indexed_polynomial_part n i).exists_homogeneous_dot_product (n + 1)) = s.denominator.exists_homogeneous_dot_product (n + 1) := by
  have hmem : (i : ℕ) ∈ s.others := ((mem_extended_indices_iff n s i).1 hi).resolve_left combine_arithmetic_bounds
  have eva_108 : i ≠ Fin.last n := fun h => combine_arithmetic_bounds (by rw [h, Fin.val_last])
  rw [indexed_part_homogeneous_product automorphism_compatible_of_map_constants i combine_arithmetic_bounds, map_sub, Derivation.leibniz, pderiv_X,
    pderiv_eq_zero_of_notMem_vars (fun h => vars_disjoint_of_test automorphism_compatible_of_map_constants hc.denominator_check
      i h hi),
    pderiv_eq_zero_of_notMem_vars (fun h => (augmented_variables_subset_or_last automorphism_compatible_of_map_constants
      (hc.list_entries_check _ (indexed_part_mem_polynomial_parts hc hmem)) i h).elim (· hi) eva_108)]
  simp

omit automorphism_compatible_of_map_constants in
private lemma card_dependent_indices_le :
    (s.selected_indices n).card ≤ s.others.length + 1 := by
  calc (s.selected_indices n).card ≤ (n :: s.others).toFinset.card := by
        refine Finset.card_le_card_of_injOn (fun i => (i : ℕ)) (fun i hi => ?_)
          (Fin.val_injective.injOn)
        rcases (mem_extended_indices_iff n s i).1 hi with h | h <;> simp [h]
    _ ≤ (n :: s.others).length := List.toFinset_card_le _
    _ = s.others.length + 1 := rfl

private lemma det_dvd_delta (hc : s.LeadingPartConditions n ρ finite_condition_of_radial_contraction) :
    (Matrix.of fun i j : s.selected_indices n =>
      pderiv (j : Fin (n + 1)) ((s.indexed_polynomial_part n (i : Fin (n + 1))).exists_homogeneous_dot_product (n + 1))).det ∣
      s.delta.exists_homogeneous_dot_product (n + 1) := by
  rw [Matrix.det_of_isUpperTriangular]
  · let a : s.selected_indices n := ⟨Fin.last n, last_mem_index_set n s⟩
    rw [Fintype.prod_eq_mul_prod_compl a]
    have hdiag : ∀ i ∈ ({a}ᶜ : Finset (s.selected_indices n)),
        Matrix.of (fun i j : s.selected_indices n =>
          pderiv (j : Fin (n + 1)) ((s.indexed_polynomial_part n (i : Fin (n + 1))).exists_homogeneous_dot_product (n + 1))) i i =
          s.denominator.exists_homogeneous_dot_product (n + 1) := by
      intro i hi
      have hia : i ≠ a := by simpa using hi
      have combine_arithmetic_bounds : ((i : Fin (n + 1)) : ℕ) ≠ n := fun h => hia (Subtype.ext (Fin.ext h))
      exact equation_derivative_eq_denominator automorphism_compatible_of_map_constants hc i i.2 combine_arithmetic_bounds
    rw [Finset.prod_congr rfl hdiag, Finset.prod_const, Finset.card_compl, Finset.card_singleton,
      Fintype.card_coe]
    have stable_subspace_of_commuting_span := (automorphism_compatible_of_map_constants.compare_polynomial_parts_iff _ _ _).1 hc.minor_mul_eq_up_to_sign
    rw [automorphism_compatible_of_map_constants.homogeneous_evaluation_mul, automorphism_compatible_of_map_constants.homogeneous_evaluation_mul, automorphism_compatible_of_map_constants.homogeneous_evaluation_pow,
      automorphism_compatible_of_map_constants.pderiv_homogeneous_representation (n + 1) n (Nat.lt_succ_self n)] at stable_subspace_of_commuting_span
    have hG : Matrix.of (fun i j : s.selected_indices n =>
        pderiv (j : Fin (n + 1)) ((s.indexed_polynomial_part n (i : Fin (n + 1))).exists_homogeneous_dot_product (n + 1))) a a =
        pderiv (Fin.last n) ((s.augmented_integer_poly n).exists_homogeneous_dot_product (n + 1)) := by
      simp only [Matrix.of_apply, a]
      rw [homogeneous_product_eq_augmented]
    rw [hG]
    refine dvd_trans (mul_dvd_mul_left _ (pow_dvd_pow _ ?_)) (Dvd.intro _ stable_subspace_of_commuting_span)
    have := card_dependent_indices_le (n := n) (s := s)
    omega
  · intro i j hji
    simp only [Matrix.of_apply]
    apply pderiv_eq_zero_of_notMem_vars
    intro hj
    have h_loc_17686 : (j : Fin (n + 1)) < i := hji
    rcases vars_equation_subset automorphism_compatible_of_map_constants hc i i.2 j hj with h | h | h
    · exact h j.2
    · exact absurd (h ▸ h_loc_17686.trans_le (Fin.le_last _)) (lt_irrefl _)
    · exact absurd (h ▸ h_loc_17686) (lt_irrefl _)

private def bounded_frame_of_valuation_eq (hc : s.LeadingPartConditions n ρ finite_condition_of_radial_contraction) : JacobianSystem (Fin (n + 1)) where
  dependent := s.selected_indices n
  eqn i := (s.indexed_polynomial_part n (i : Fin (n + 1))).exists_homogeneous_dot_product (n + 1)
  Δ := s.delta.exists_homogeneous_dot_product (n + 1)
  mul_right_compatibility := det_dvd_delta automorphism_compatible_of_map_constants hc

private lemma part_product_dvd_delta_product {p q : polynomial_part} (h : compare_polynomial_parts (n + 1) (mul p q) s.delta = true) :
    p.exists_homogeneous_dot_product (n + 1) ∣ s.delta.exists_homogeneous_dot_product (n + 1) := by
  rw [automorphism_compatible_of_map_constants.compare_polynomial_parts_iff, automorphism_compatible_of_map_constants.homogeneous_evaluation_mul] at h
  exact Dvd.intro _ h

private lemma bounded_frame_delta (hc : s.LeadingPartConditions n ρ finite_condition_of_radial_contraction) :
    (bounded_frame_of_valuation_eq automorphism_compatible_of_map_constants hc).Δ = s.delta.exists_homogeneous_dot_product (n + 1) := rfl

private lemma bounded_frame_eqn (hc : s.LeadingPartConditions n ρ finite_condition_of_radial_contraction)
    (i : (bounded_frame_of_valuation_eq automorphism_compatible_of_map_constants hc).dependent) :
    (bounded_frame_of_valuation_eq automorphism_compatible_of_map_constants hc).eqn i = (s.indexed_polynomial_part n (i : Fin (n + 1))).exists_homogeneous_dot_product (n + 1) := rfl

private def bounded_frame_dependent_degree (hc : s.LeadingPartConditions n ρ finite_condition_of_radial_contraction) :
    (bounded_frame_of_valuation_eq automorphism_compatible_of_map_constants hc).DependentDegree where
  tower_1 := Fin.last n
  mem_of_tower_constants := last_mem_index_set n s
  degree := s.degree
  degree_pos := hc.degree_pos
  leading := s.leading.exists_homogeneous_dot_product (n + 1)
  remainder := s.remainder.exists_homogeneous_dot_product (n + 1)
  polynomial_identity_2 := by
    change (s.indexed_polynomial_part n (Fin.last n : ℕ)).exists_homogeneous_dot_product (n + 1) = _
    rw [homogeneous_product_eq_augmented, polynomial_leading_term automorphism_compatible_of_map_constants]
  coefficient_identity_2 := automorphism_compatible_of_map_constants.2.2.2.2.2.2.2.2.2.2.2.2.2 (n + 1) (Fin.last n) s.degree s.remainder
    hc.degree_pos
    (by simpa using hc.remainder_lt)
  evaluation_identity := by
    change ∀ v ∈ ((s.indexed_polynomial_part n (Fin.last n : ℕ)).exists_homogeneous_dot_product (n + 1)).vars, _
    rw [homogeneous_product_eq_augmented]
    exact augmented_vars_satisfy_condition automorphism_compatible_of_map_constants hc
  polynomial_identity := vars_disjoint_of_test automorphism_compatible_of_map_constants hc.leading_test_eq_true
  denominator := s.denominator.exists_homogeneous_dot_product (n + 1)
  coefficient_identity := vars_disjoint_of_test automorphism_compatible_of_map_constants hc.denominator_check
  exists_cleared_numerator x := (s.polynomial_parts.getD (s.others.idxOf (x : ℕ)) []).exists_homogeneous_dot_product (n + 1)
  substitution_identity_1 x hx eva_108 := augmented_variables_subset_or_last automorphism_compatible_of_map_constants (hc.list_entries_check _
    (indexed_part_mem_polynomial_parts hc (((mem_extended_indices_iff n s x).1 hx).resolve_left
      fun h => eva_108 (Fin.ext (by rw [h, Fin.val_last])))))
  polynomial_identity_7 x hx := indexed_part_homogeneous_product automorphism_compatible_of_map_constants x.1
    fun h => hx (Fin.ext (by rw [h, Fin.val_last]))
  discriminant := s.discriminant.exists_homogeneous_dot_product (n + 1)
  polynomial_map_condition := vars_disjoint_of_test automorphism_compatible_of_map_constants hc.discriminant_vars_valid
  integer_coefficient_1 := s.exists_integer_of_power_basis_exists_root.1.exists_homogeneous_dot_product (n + 1)
  integer_coefficient_2 := s.exists_integer_of_power_basis_exists_root.2.exists_homogeneous_dot_product (n + 1)
  exists_integer_of_power_basis_exists_root := by
    have h := (automorphism_compatible_of_map_constants.compare_polynomial_parts_iff _ _ _).1 hc.exists_integer_of_power_basis_exists_root
    rw [automorphism_compatible_of_map_constants.homogeneous_component_add, automorphism_compatible_of_map_constants.homogeneous_evaluation_mul, automorphism_compatible_of_map_constants.homogeneous_evaluation_mul,
      automorphism_compatible_of_map_constants.pderiv_homogeneous_representation (n + 1) n (Nat.lt_succ_self n)] at h
    change _ * (s.indexed_polynomial_part n (Fin.last n : ℕ)).exists_homogeneous_dot_product (n + 1) +
      _ * pderiv (Fin.last n) ((s.indexed_polynomial_part n (Fin.last n : ℕ)).exists_homogeneous_dot_product (n + 1)) = _
    rw [homogeneous_product_eq_augmented]
    exact h
  map_dvd_left := part_product_dvd_delta_product automorphism_compatible_of_map_constants hc.leading_mul_eq_delta
  map_dvd_right := part_product_dvd_delta_product automorphism_compatible_of_map_constants hc.period_matrix_action_mul
  map_dvd_map_1 := part_product_dvd_delta_product automorphism_compatible_of_map_constants hc.discriminant_mul_eq_delta

omit automorphism_compatible_of_map_constants in
private lemma indexed_equation_mem (hc : s.LeadingPartConditions n ρ finite_condition_of_radial_contraction) (i : Fin (n + 1))
    (hi : i ∈ s.selected_indices n) : s.indexed_polynomial_part n i ∈ s.equations n := by
  by_cases combine_arithmetic_bounds : (i : ℕ) = n
  · rw [indexed_polynomial_part]
    simp only [combine_arithmetic_bounds, ↓reduceIte]
    exact List.mem_cons.2 (Or.inl rfl)
  · have hmem : (i : ℕ) ∈ s.others := ((mem_extended_indices_iff n s i).1 hi).resolve_left combine_arithmetic_bounds
    have hk : s.others.idxOf (i : ℕ) < s.others.length := List.idxOf_lt_length_of_mem hmem
    have hk' : s.others.idxOf (i : ℕ) < s.polynomial_parts.length := hc.length_eq_others ▸ hk
    have hz : s.others.idxOf (i : ℕ) < (s.others.zip s.polynomial_parts).length := by
      rw [List.length_zip]; omega
    rw [indexed_polynomial_part]
    simp only [combine_arithmetic_bounds, ↓reduceIte]
    refine List.mem_cons.2 (Or.inr (List.mem_map.2 ⟨_, List.getElem_mem hz, ?_⟩))
    rw [List.getElem_zip]
    simp only [List.getElem_idxOf hk]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]

omit automorphism_compatible_of_map_constants in
private lemma exists_index_of_mem_equations (hc : s.LeadingPartConditions n ρ finite_condition_of_radial_contraction) {e : polynomial_part}
    (he : e ∈ s.equations n) : ∃ i ∈ s.selected_indices n, s.indexed_polynomial_part n i = e := by
  rcases List.mem_cons.1 he with rfl | he
  · refine ⟨Fin.last n, last_mem_index_set n s, ?_⟩
    rw [indexed_polynomial_part]
    simp only [Fin.val_last, ↓reduceIte]
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hp
    have val_151 : k < s.others.length := by rw [List.length_zip] at hk; omega
    have valuation_condition_of_analytic_hypotheses : k < s.polynomial_parts.length := by rw [List.length_zip] at hk; omega
    have hlt : s.others[k] < n := hc.others_lt _ (List.getElem_mem val_151)
    refine ⟨⟨s.others[k], by omega⟩,
      (mem_extended_indices_iff n s _).2 (Or.inr (List.getElem_mem val_151)), ?_⟩
    rw [indexed_polynomial_part]
    simp only [Nat.ne_of_lt hlt, ↓reduceIte, List.getElem_zip,
      hc.others_nodup.idxOf_getElem k val_151]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem valuation_condition_of_analytic_hypotheses, Option.getD_some]

private lemma delta_mul_rename_mem_span (hc : s.LeadingPartConditions n ρ finite_condition_of_radial_contraction) (j : Fin ρ.length) :
    (bounded_frame_of_valuation_eq automorphism_compatible_of_map_constants hc).Δ * rename Fin.castSucc ((ρ.get j).exists_homogeneous_dot_product n) ∈
      Ideal.span (Set.range (bounded_frame_of_valuation_eq automorphism_compatible_of_map_constants hc).eqn) := by
  have hj : (j : ℕ) < ((ρ.map (trunc n)).zip s.membership).length := by
    simp [hc.membership_length]
  obtain ⟨-, h⟩ := hc.membership _ (List.getElem_mem hj)
  rw [automorphism_compatible_of_map_constants.compare_polynomial_parts_iff] at h
  simp only [List.getElem_zip, List.getElem_map, automorphism_compatible_of_map_constants.homogeneous_evaluation_mul, automorphism_compatible_of_map_constants.homogeneous_polynomial_trunc,
    automorphism_compatible_of_map_constants.dot_product_eq_sum_of_products] at h
  change s.delta.exists_homogeneous_dot_product (n + 1) * _ ∈ _
  rw [List.get_eq_getElem, h]
  refine list_sum_mem fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  obtain ⟨i, hi, h_loc_7060⟩ := exists_index_of_mem_equations hc (List.of_mem_zip (a := x.1) (b := x.2) hx).2
  refine Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨i, hi⟩, ?_⟩)
  change (s.indexed_polynomial_part n i).exists_homogeneous_dot_product (n + 1) = _
  rw [h_loc_7060]

private lemma jacobian_level_of_size_le (hc : s.LeadingPartConditions n ρ finite_condition_of_radial_contraction) {b : ℕ} (hb : s.size n ≤ b) :
    (bounded_frame_of_valuation_eq automorphism_compatible_of_map_constants hc).jacobian_level_condition b := by
  have hp : ∀ p ∈ s.delta :: s.equations n,
      (p.exists_homogeneous_dot_product (n + 1)).totalDegree ≤ b ∧ ∀ a, |(p.exists_homogeneous_dot_product (n + 1)).coeff a| ≤ b := by
    intro p hp
    have h1 := List.le_sum_of_mem (List.mem_map_of_mem (f := polynomial_part.size (n + 1)) hp)
    have h2 : ((s.delta :: s.equations n).map (polynomial_part.size (n + 1))).sum ≤ b := by
      unfold PolynomialLeadingData.size at hb; omega
    obtain ⟨hd, h_loc_16179⟩ := automorphism_compatible_of_map_constants.2.2.2.2.2.2.2.2.2.2.2.2.1 (n + 1) p
    refine ⟨by omega, fun a => (h_loc_16179 a).trans ?_⟩
    exact_mod_cast h1.trans h2
  refine ⟨?_, fun i => hp _ (List.mem_cons_of_mem _ (indexed_equation_mem hc i i.2)),
    hp _ (List.mem_cons.2 (Or.inl rfl))⟩
  rw [Fintype.card_fin]
  unfold PolynomialLeadingData.size at hb
  omega

omit automorphism_compatible_of_map_constants in
private lemma abs_graph_coeff_le {b : ℕ} (hb : s.size n ≤ b) (l : ℕ) :
    |s.auxiliary_graph_polynomial.getD l 0| ≤ b := by
  have h : (s.auxiliary_graph_polynomial.getD l 0).natAbs ≤ (s.auxiliary_graph_polynomial.map Int.natAbs).sum := by
    by_cases hl : l < s.auxiliary_graph_polynomial.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
      exact List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hl))
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      simp
  unfold PolynomialLeadingData.size at hb
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (show (s.auxiliary_graph_polynomial.getD l 0).natAbs ≤ b by omega)

end PolynomialLeadingData

theorem polynomial_bound_5 : polynomial_family_condition_29 := by
  classical
  intro automorphism_compatible_of_map_constants n ρ c h_loc_13010
  simp only [check_polynomial_parts, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at h_loc_13010
  obtain ⟨⟨⟨⟨hN, -⟩, -⟩, local_valuation_transfer_of_variable_family⟩, szp_100⟩ := h_loc_13010
  have hc : ∀ t : Fin c.1.length,
      (c.1.get t).LeadingPartConditions n ρ ((c.1.map (PolynomialLeadingData.distinguished_polynomial_part n)).take t) := by
    intro t
    have h := szp_100 t t.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem t.isLt, Option.getD_some] at h
    exact PolynomialLeadingData.leading_part_conditions_of_check h
  have hsize : ∀ t : Fin c.1.length, (c.1.get t).size n ≤ list_degree_bound n c := by
    intro t
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := PolynomialLeadingData.size n) (List.get_mem c.1 t))
    unfold list_degree_bound
    omega
  refine ⟨fun t => PolynomialLeadingData.bounded_frame_of_valuation_eq automorphism_compatible_of_map_constants (hc t),
    fun t l => (c.1.get t).auxiliary_graph_polynomial.getD l 0, fun t => ⟨⟨PolynomialLeadingData.bounded_frame_dependent_degree automorphism_compatible_of_map_constants (hc t)⟩,
      PolynomialLeadingData.jacobian_level_of_size_le automorphism_compatible_of_map_constants (hc t) (hsize t),
      fun l => PolynomialLeadingData.abs_graph_coeff_le (hsize t) l⟩,
    fun t j => PolynomialLeadingData.delta_mul_rename_mem_span automorphism_compatible_of_map_constants (hc t) j, ?_⟩
  intro K _ _ x hx
  have hρ : ∀ r ∈ ρ, aeval x (r.exists_homogeneous_dot_product n) = 0 := by
    intro r hr
    obtain ⟨j, rfl⟩ := List.get_of_mem hr
    exact hx j
  have hex : ∃ t, ∃ ht : t < c.1.length,
      aeval x ((c.1[t].distinguished_polynomial_part n).exists_homogeneous_dot_product n) ≠ 0 := by
    by_contra hno
    push Not at hno
    have h := congrArg (aeval x) ((automorphism_compatible_of_map_constants.compare_polynomial_parts_iff _ _ _).1 local_valuation_transfer_of_variable_family)
    rw [automorphism_compatible_of_map_constants.homogeneous_component_add, map_add,
      automorphism_compatible_of_map_constants.weierstrass_difference_eval_zero x _ (fun p hp => hρ _ (List.of_mem_zip (a := p.1) hp).2),
      automorphism_compatible_of_map_constants.weierstrass_difference_eval_zero x _ ?_, automorphism_compatible_of_map_constants.2.2.2.2.1, aeval_C, add_zero] at h
    · have h' := h.symm
      rw [eq_intCast, Int.cast_eq_zero] at h'
      exact hN h'
    · intro p hp
      obtain ⟨k, hk, hkp⟩ := List.mem_iff_getElem.1 (List.of_mem_zip (a := p.1) hp).2
      rw [← hkp, List.getElem_map]
      exact hno k (by simpa using hk)
  obtain ⟨t, ht, eva_108, stable_subspace_of_commuting_span⟩ : ∃ t, ∃ ht : t < c.1.length,
      aeval x ((c.1[t].distinguished_polynomial_part n).exists_homogeneous_dot_product n) ≠ 0 ∧
        ∀ k < t, ∀ hk : k < c.1.length, aeval x ((c.1[k].distinguished_polynomial_part n).exists_homogeneous_dot_product n) = 0 := by
    refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun k hk hk' => ?_⟩
    by_contra h
    exact Nat.find_min hex hk ⟨hk', h⟩
  have hct := hc ⟨t, ht⟩
  have hne' : aeval x ((shift_polynomial_part n (c.1.get ⟨t, ht⟩).auxiliary_graph_polynomial
      (c.1.get ⟨t, ht⟩).delta).exists_homogeneous_dot_product n) ≠ 0 := by
    rw [List.get_eq_getElem]
    exact eva_108
  have homogeneous_pred := hct.polynomial_list_length
  have h_mem_2451 : ∀ e ∈ (c.1.map (PolynomialLeadingData.distinguished_polynomial_part n)).take t,
      aeval x (e.exists_homogeneous_dot_product n) = 0 := by
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
    rw [List.getElem_take, List.getElem_map]
    simp only [List.length_take, List.length_map] at hk
    exact stable_subspace_of_commuting_span k (by omega) (by omega)
  refine ⟨⟨t, ht⟩, ?_, ?_⟩
  · beta_reduce
    have heq : ∀ e ∈ (c.1.get ⟨t, ht⟩).equations n,
        aeval (Fin.lastCases
          (∑ l : Fin n, ((c.1.get ⟨t, ht⟩).auxiliary_graph_polynomial.getD (l : ℕ) 0 : K) * x l) x)
          (e.exists_homogeneous_dot_product (n + 1)) = 0 := by
      intro e he
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
      have hz : k < (((c.1.get ⟨t, ht⟩).equations n).zip (c.1.get ⟨t, ht⟩).cover).length := by
        rw [List.length_zip, hct.cover_length]; omega
      obtain ⟨-, -, h⟩ := hct.cover _ (List.getElem_mem hz)
      have h' := congrArg (aeval x) ((automorphism_compatible_of_map_constants.compare_polynomial_parts_iff _ _ _).1 h)
      rw [automorphism_compatible_of_map_constants.homogeneous_evaluation_mul, automorphism_compatible_of_map_constants.homogeneous_evaluation_pow, automorphism_compatible_of_map_constants.homogeneous_evaluation_pow, automorphism_compatible_of_map_constants.homogeneous_component_add, map_mul, map_pow,
        map_pow, map_add,
        automorphism_compatible_of_map_constants.weierstrass_difference_eval_zero x _ (fun p hp => hρ _ (List.of_mem_zip (a := p.1) hp).2),
        automorphism_compatible_of_map_constants.weierstrass_difference_eval_zero x _ (fun p hp => h_mem_2451 _ (List.of_mem_zip (a := p.1) hp).2),
        add_zero, ← mul_pow] at h'
      rcases mul_eq_zero.1 (eq_zero_of_pow_eq_zero h') with h'' | h''
      · exact absurd h'' hne'
      · rw [automorphism_compatible_of_map_constants.aeval_shift_polynomial_part_eq_aeval_last_cases homogeneous_pred, List.getElem_zip] at h''
        exact h''
    intro i
    rw [PolynomialLeadingData.bounded_frame_eqn]
    exact heq _ (PolynomialLeadingData.indexed_equation_mem hct i i.2)
  · beta_reduce
    rw [PolynomialLeadingData.bounded_frame_delta, ← automorphism_compatible_of_map_constants.aeval_shift_polynomial_part_eq_aeval_last_cases homogeneous_pred]
    exact hne'

end w_arith.AbelianHeights_1

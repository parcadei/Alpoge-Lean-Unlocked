import P.BoundedHeightInterpolation_M57357

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

set_option linter.unusedSectionVars false

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (P : Place_1 k F)

namespace Place_1

theorem local_contribution_bound_zero (n : ℤ) : P.finrank_le_sum_local_contributions n 0 := Or.inl rfl

theorem place_order_antitone {n m : ℤ} {a : F} (h : n ≤ m) (ha : P.finrank_le_sum_local_contributions m a) : P.finrank_le_sum_local_contributions n a :=
  ha.imp_right fun h' => le_trans h h'

theorem filtration_iff_le_valuation {n : ℤ} {a : F} (ha : a ≠ 0) : P.finrank_le_sum_local_contributions n a ↔ n ≤ P.valuation_pow_degree_le_of_total_degree_le a :=
  ⟨fun h => h.resolve_left ha, Or.inr⟩

theorem neighborhood_condition_prod (hM : intermediate_field_polynomial_condition_52) : P.valuation_pow_degree_le_of_total_degree_le (1 : F) = 0 := by
  have h := hM k F P 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at h
  omega

theorem valuation_exponent_inv_3 (hM : intermediate_field_polynomial_condition_52) {a : F} (ha : a ≠ 0) : P.valuation_pow_degree_le_of_total_degree_le a⁻¹ = -P.valuation_pow_degree_le_of_total_degree_le a := by
  have h := hM k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, P.neighborhood_condition_prod hM] at h
  omega

theorem ord_div (hM : intermediate_field_polynomial_condition_52) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    P.valuation_pow_degree_le_of_total_degree_le (a / b) = P.valuation_pow_degree_le_of_total_degree_le a - P.valuation_pow_degree_le_of_total_degree_le b := by
  rw [div_eq_mul_inv, hM k F P a b⁻¹ ha (inv_ne_zero hb), P.valuation_exponent_inv_3 hM hb]
  ring

theorem valuation_exponent_pow (hM : intermediate_field_polynomial_condition_52) {a : F} (ha : a ≠ 0) (n : ℕ) : P.valuation_pow_degree_le_of_total_degree_le (a ^ n) = n * P.valuation_pow_degree_le_of_total_degree_le a := by
  induction n with
  | zero => simp [P.neighborhood_condition_prod hM]
  | succ n ih =>
    rw [pow_succ, hM k F P _ _ (pow_ne_zero n ha) ha, ih]
    push_cast
    ring

theorem valuation_exponent_zpow_1 (hM : intermediate_field_polynomial_condition_52) {a : F} (ha : a ≠ 0) (n : ℤ) : P.valuation_pow_degree_le_of_total_degree_le (a ^ n) = n * P.valuation_pow_degree_le_of_total_degree_le a := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, P.valuation_exponent_pow hM ha]
  · rw [zpow_neg, zpow_natCast, P.valuation_exponent_inv_3 hM (pow_ne_zero m ha), P.valuation_exponent_pow hM ha]
    ring

theorem order_neg_one (hM : intermediate_field_polynomial_condition_52) : P.valuation_pow_degree_le_of_total_degree_le (-1 : F) = 0 := by
  have h := hM k F P (-1) (-1) (neg_ne_zero.mpr one_ne_zero) (neg_ne_zero.mpr one_ne_zero)
  rw [neg_one_mul, neg_neg, P.neighborhood_condition_prod hM] at h
  omega

theorem valuation_neg (hM : intermediate_field_polynomial_condition_52) (a : F) : P.valuation_pow_degree_le_of_total_degree_le (-a) = P.valuation_pow_degree_le_of_total_degree_le a := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [← neg_one_mul, hM k F P _ _ (neg_ne_zero.mpr one_ne_zero) ha, P.order_neg_one hM, zero_add]

theorem local_bound_neg (hM : intermediate_field_polynomial_condition_52) {n : ℤ} {a : F} (ha : P.finrank_le_sum_local_contributions n a) : P.finrank_le_sum_local_contributions n (-a) := by
  rcases ha with h | h
  · exact Or.inl (by simp [h])
  · exact Or.inr (by rwa [P.valuation_neg hM])

theorem local_bound_sub (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) {n : ℤ} {a b : F} (ha : P.finrank_le_sum_local_contributions n a) (hb : P.finrank_le_sum_local_contributions n b) :
    P.finrank_le_sum_local_contributions n (a - b) := by
  rw [sub_eq_add_neg]
  exact hA k F P n a _ ha (P.local_bound_neg hM hb)

theorem place_bound_const_mul (hM : intermediate_field_polynomial_condition_52) {n m : ℤ} {a b : F} (ha : P.finrank_le_sum_local_contributions n a) (hb : P.finrank_le_sum_local_contributions m b) :
    P.finrank_le_sum_local_contributions (n + m) (a * b) := by
  rcases ha with h | h
  · exact Or.inl (by simp [h])
  rcases hb with h' | h'
  · exact Or.inl (by simp [h'])
  by_cases ha0 : a = 0
  · exact Or.inl (by simp [ha0])
  by_cases analytic_polynomial_condition_of_special_linear : b = 0
  · exact Or.inl (by simp [analytic_polynomial_condition_of_special_linear])
  exact Or.inr (by rw [hM k F P a b ha0 analytic_polynomial_condition_of_special_linear]; omega)

theorem valuation_mul_constant (hM : intermediate_field_polynomial_condition_52) (hC : place_order_of_nonzero_constant_eq_zero) {c : k} (hc : c ≠ 0) (a : F) :
    P.valuation_pow_degree_le_of_total_degree_le (algebraMap k F c * a) = P.valuation_pow_degree_le_of_total_degree_le a := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [hM k F P _ _ ((map_ne_zero _).mpr hc) ha, hC k F P c hc, zero_add]

theorem constant_regular_at_place (hC : place_order_of_nonzero_constant_eq_zero) (c : k) : P.finrank_le_sum_local_contributions 0 (algebraMap k F c) := by
  by_cases hc : c = 0
  · exact Or.inl (by simp [hc])
  · exact Or.inr (by rw [hC k F P c hc])

theorem local_bound_sum (hA : place_level_closed_under_add) {ι : Type} (s : Finset ι) (n : ℤ) (f : ι → F)
    (h : ∀ i ∈ s, P.finrank_le_sum_local_contributions n (f i)) : P.finrank_le_sum_local_contributions n (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => exact Or.inl (by simp)
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact hA k F P n _ _ (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem constant_eq_zero_of_vanishing (hC : place_order_of_nonzero_constant_eq_zero) {c : k} (h : P.finrank_le_sum_local_contributions 1 (algebraMap k F c)) : c = 0 := by
  by_contra hc
  rcases h with h | h
  · exact hc ((map_eq_zero_iff _ (algebraMap k F).injective).mp h)
  · rw [hC k F P c hc] at h
    omega

theorem rec_101 (hP : polynomial_extension_condition_13) : P.valuation_pow_degree_le_of_total_degree_le P.exists_bounded_homogeneous_reduction = 1 := by
  have h : ∃ z : F, P.valuation_pow_degree_le_of_total_degree_le z = 1 := hP k F P
  unfold exists_bounded_homogeneous_reduction
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem homogeneous_reduction_ne_zero (hP : polynomial_extension_condition_13) : P.exists_bounded_homogeneous_reduction ≠ 0 := by
  intro h
  have := P.rec_101 hP
  rw [h] at this
  unfold valuation_pow_degree_le_of_total_degree_le at this
  simp only [ZeroMemClass.zero_mem, if_true] at this
  unfold valuation_index at this
  have hs : {n : ℕ | ∃ h : (0 : F) ∈ P.R, (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} =
      Set.univ := by
    ext n
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact ⟨P.R.zero_mem, Submodule.zero_mem _⟩
  rw [hs] at this
  simp at this

theorem sub_residue_mem_next (hV : intermediate_polynomial_condition_4) {a : F} (ha : P.finrank_le_sum_local_contributions 0 a) :
    P.finrank_le_sum_local_contributions 1 (a - algebraMap k F (P.val a)) := hV k F P a ha

theorem transfer_of_surjective_reindexing (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero) (hV : intermediate_polynomial_condition_4) {a : F} {c : k}
    (h : P.finrank_le_sum_local_contributions 1 (a - algebraMap k F c)) : P.val a = c := by
  have ha : P.finrank_le_sum_local_contributions 0 a := by
    have h2 : a = (a - algebraMap k F c) + algebraMap k F c := by ring
    rw [h2]
    exact hA k F P 0 _ _ (P.place_order_antitone (by norm_num) h) (P.constant_regular_at_place hC c)
  have h1 := P.sub_residue_mem_next hV ha
  have h3 := P.local_bound_sub hM hA h h1
  have h4 : a - algebraMap k F c - (a - algebraMap k F (P.val a)) =
      algebraMap k F (P.val a - c) := by rw [map_sub]; ring
  rw [h4] at h3
  exact sub_eq_zero.mp (P.constant_eq_zero_of_vanishing hC h3)

theorem constant_mem_and_eval (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero) (hV : intermediate_polynomial_condition_4) (c : k) :
    P.val (algebraMap k F c) = c :=
  P.transfer_of_surjective_reindexing hM hA hC hV (Or.inl (sub_self _))

theorem has_value_at_add (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero) (hV : intermediate_polynomial_condition_4) {a b : F}
    (ha : P.finrank_le_sum_local_contributions 0 a) (hb : P.finrank_le_sum_local_contributions 0 b) : P.val (a + b) = P.val a + P.val b := by
  apply P.transfer_of_surjective_reindexing hM hA hC hV
  have h : a + b - algebraMap k F (P.val a + P.val b) =
      (a - algebraMap k F (P.val a)) + (b - algebraMap k F (P.val b)) := by rw [map_add]; ring
  rw [h]
  exact hA k F P 1 _ _ (P.sub_residue_mem_next hV ha) (P.sub_residue_mem_next hV hb)

theorem residue_congr_mul (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero) (hV : intermediate_polynomial_condition_4) {a b : F}
    (ha : P.finrank_le_sum_local_contributions 0 a) (hb : P.finrank_le_sum_local_contributions 0 b) : P.val (a * b) = P.val a * P.val b := by
  apply P.transfer_of_surjective_reindexing hM hA hC hV
  have h : a * b - algebraMap k F (P.val a * P.val b) =
      (a - algebraMap k F (P.val a)) * b + algebraMap k F (P.val a) * (b - algebraMap k F (P.val b)) := by
    rw [map_mul]; ring
  rw [h]
  refine hA k F P 1 _ _ ?_ ?_
  · simpa using P.place_bound_const_mul hM (P.sub_residue_mem_next hV ha) hb
  · simpa using P.place_bound_const_mul hM (P.constant_regular_at_place hC (P.val a)) (P.sub_residue_mem_next hV hb)

end Place_1

theorem CartierDivisor.support_partial_degree_add (D E : CartierDivisor k F) : (D + E).finrank_adjoin_le_card_of_galois_labels = D.finrank_adjoin_le_card_of_galois_labels + E.finrank_adjoin_le_card_of_galois_labels := by
  unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem CartierDivisor.neg_label_value (D : CartierDivisor k F) : (-D).finrank_adjoin_le_card_of_galois_labels = -D.finrank_adjoin_le_card_of_galois_labels := by
  unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels
  rw [Finsupp.sum_neg_index (fun _ => rfl)]
  simp [Finsupp.sum]

theorem CartierDivisor.total_degree_aeval_le_of_affine_1 (D E : CartierDivisor k F) : (D - E).finrank_adjoin_le_card_of_galois_labels = D.finrank_adjoin_le_card_of_galois_labels - E.finrank_adjoin_le_card_of_galois_labels := by
  rw [sub_eq_add_neg, CartierDivisor.support_partial_degree_add, CartierDivisor.neg_label_value, sub_eq_add_neg]

theorem CartierDivisor.integral_relation_over_fraction_field (n : ℤ) (D : CartierDivisor k F) : (n • D).finrank_adjoin_le_card_of_galois_labels = n * D.finrank_adjoin_le_card_of_galois_labels := by
  unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels
  rw [Finsupp.sum_smul_index (fun _ => rfl)]
  simp [Finsupp.sum, Finset.mul_sum]

theorem theta_translate_mono (hI : intermediate_field_polynomial_property) {D E : CartierDivisor k F} (h : D ≤ E) : galois_double_theta_translate k D ≤ galois_double_theta_translate k E := by
  intro f hf
  rw [hI k F] at hf ⊢
  intro P
  exact P.place_order_antitone (by have := h P; omega) (hf P)

theorem constant_mem_zero_divisor_space (hI : intermediate_field_polynomial_property) (hC : place_order_of_nonzero_constant_eq_zero) (c : k) : algebraMap k F c ∈ galois_double_theta_translate k 0 := by
  rw [hI k F]
  intro P
  simpa using P.constant_regular_at_place hC c


theorem Place_1.function_ext {P Q : Place_1 k F} (h : P.R = Q.R) : P = Q := by
  obtain ⟨R, h1, h2⟩ := P
  obtain ⟨R', h_loc_21736, h2'⟩ := Q
  simp only at h
  subst h
  rfl

theorem CartierDivisor.divisor_of_function_apply (φ : Place_1 k F → ℤ) (h : (Function.support φ).Finite) (P : Place_1 k F) :
    CartierDivisor.witt_vector_of_family φ P = φ P := by
  unfold CartierDivisor.witt_vector_of_family
  rw [dif_pos h]
  rfl

theorem holomorphic_order_eq_valuation_exponent (int_109 : finite_place_support) {f : F} (hf : f ≠ 0) (P : Place_1 k F) : hol_100 k f P = P.valuation_pow_degree_le_of_total_degree_le f :=
  CartierDivisor.divisor_of_function_apply _ (int_109 k F f hf) P

end w_arith.IntermediateFieldIndependence_2

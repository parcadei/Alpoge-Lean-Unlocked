import P.RingExprBinary_M02027

noncomputable section

namespace w_arith.SearchHeights_1

open MvPolynomial V.SchemeSetting_1 Encodable mv_polynomial_specialization_1

namespace computable_polynomial_predicate_2

variable {α β : Type} [Primcodable α] [Primcodable β] (D : ComputablePredicateRules)
include D

theorem sequence_relation_ring_expr_eq (intermediate_field_matrix_2 : bombieri_lang_height_bound_2) {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : RingExpr φ) (hψ : RingExpr ψ) :
    sequence_relation_property fun a x => φ a x = ψ a x := by
  have h2 := ring_expr_cond D hφ hψ
  refine ⟨computable_relation_congr (exists_quartic_duplication_matrix D h2 (l := fun _ => [true, false]) (Computable.const _)
      (uniform_padic_polynomial_zero D intermediate_field_matrix_2 (X 3 - X 1))) fun a x => ?_,
    computable_relation_congr (exists_quartic_duplication_matrix D h2 (l := fun _ => [true, false]) (Computable.const _)
      (uniform_padic_predicate_aeval_ne_zero D intermediate_field_matrix_2 (X 3 - X 1))) fun a x => ?_⟩
  · simp only [map_sub, aeval_X, iterate_three_eq, first_iterate_eq_joint_value, sub_eq_zero]
    exact exists_bool_encoding_iff (G := fun u v => u = v)
  · simp only [map_sub, aeval_X, iterate_three_eq, first_iterate_eq_joint_value, sub_eq_zero]
    exact exists_bool_encoding_iff (G := fun u v => ¬ u = v)

omit D in
theorem sequence_relation_not {R : α → (ℕ → ℂ) → Prop} (hR : sequence_relation_property R) : sequence_relation_property fun a x => ¬ R a x :=
  ⟨hR.2, computable_relation_congr hR.1 fun _ _ => not_not.symm⟩

theorem sequence_relation_and {R S : α → (ℕ → ℂ) → Prop} (hR : sequence_relation_property R) (hS : sequence_relation_property S) :
    sequence_relation_property fun a x => R a x ∧ S a x :=
  ⟨D.and hR.1 hS.1, computable_relation_congr (D.or hR.2 hS.2) fun _ _ => not_and_or.symm⟩

theorem sequence_relation_or {R S : α → (ℕ → ℂ) → Prop} (hR : sequence_relation_property R) (hS : sequence_relation_property S) :
    sequence_relation_property fun a x => R a x ∨ S a x :=
  ⟨D.or hR.1 hS.1, computable_relation_congr (D.and hR.2 hS.2) fun _ _ => not_or.symm⟩

theorem sequence_relation_list_quantifiers {R : α × β → (ℕ → ℂ) → Prop} {l : α → List β} (hR : sequence_relation_property R) (hl : Computable l) :
    (sequence_relation_property fun a x => ∀ b ∈ l a, R (a, b) x) ∧ sequence_relation_property fun a x => ∃ b ∈ l a, R (a, b) x :=
  ⟨⟨D.all hR.1 hl, computable_relation_congr (D.any hR.2 hl) fun _ _ => by simp⟩,
    ⟨D.any hR.1 hl, computable_relation_congr (D.all hR.2 hl) fun _ _ => by simp⟩⟩

theorem sequence_relation_bounded_quantifiers {R : α × ℕ → (ℕ → ℂ) → Prop} {n : α → ℕ} (hR : sequence_relation_property R) (hn : Computable n) :
    (sequence_relation_property fun a x => ∀ i < n a, R (a, i) x) ∧ sequence_relation_property fun a x => ∃ i < n a, R (a, i) x := by
  obtain ⟨h1, h2⟩ := sequence_relation_list_quantifiers D hR (ind_102.val_166.exists_preimage_of_polynomial_relation hn)
  exact ⟨⟨computable_relation_congr h1.1 fun _ _ => by simp, computable_relation_congr h1.2 fun _ _ => by simp⟩,
    ⟨computable_relation_congr h2.1 fun _ _ => by simp, computable_relation_congr h2.2 fun _ _ => by simp⟩⟩

theorem uniform_padic_finite_quantifiers {ι : α → Type} [∀ a, Fintype (ι a)] {e : ∀ a, ι a → β} {R : α × β → (ℕ → ℂ) → Prop}
    (he : filtration_pair_bound e) (hR : uniform_padic_predicate R) :
    (uniform_padic_predicate fun a x => ∀ i, R (a, e a i) x) ∧ uniform_padic_predicate fun a x => ∃ i, R (a, e a i) x := by
  obtain ⟨L, hL, h_loc_16413⟩ := he
  have hmem : ∀ a b, b ∈ L a ↔ ∃ i, e a i = b := fun a b => by
    rw [← Multiset.mem_coe, h_loc_16413]
    simp
  refine ⟨computable_relation_congr (D.all hR hL) fun a x => ?_, computable_relation_congr (D.any hR hL) fun a x => ?_⟩
  · simp only [hmem, forall_exists_index, forall_apply_eq_imp_iff]
  · simp only [hmem, exists_exists_eq_and]

end computable_polynomial_predicate_2

theorem polynomial_predicate_computable : computable_polynomial_predicate_2 := fun intermediate_field_matrix_2 intermediate_field_matrix_condition_8 D =>
  { comp := fun hφ hf wed_100 => computable_polynomial_predicate_2.ring_expr_reindex_computable D hφ hf wed_100
    var := fun hf => computable_polynomial_predicate_2.ring_expr_variable D intermediate_field_matrix_condition_8 hf
    int := fun hf => computable_polynomial_predicate_2.ring_expr_int_cast D intermediate_field_matrix_condition_8 hf
    val := fun hc hφ => computable_polynomial_predicate_2.ring_expr_eval D intermediate_field_matrix_condition_8 hc hφ
    add := fun hφ hψ => computable_polynomial_predicate_2.ring_expr_add D intermediate_field_matrix_2 hφ hψ
    sub := fun hφ hψ => computable_polynomial_predicate_2.ring_expr_sub D intermediate_field_matrix_2 hφ hψ
    mul := fun hφ hψ => computable_polynomial_predicate_2.gram_form_product_difference D intermediate_field_matrix_2 hφ hψ
    div := fun hφ hψ => computable_polynomial_predicate_2.ring_expr_div D intermediate_field_matrix_2 hφ hψ
    pow := fun hφ hn => computable_polynomial_predicate_2.ring_expr_pow D intermediate_field_matrix_condition_8 hφ hn
    ite := fun hb hφ hψ => computable_polynomial_predicate_2.ring_expr_ite D hb hφ hψ
    cons := fun hφ hψ => computable_polynomial_predicate_2.ring_expr_adjoint_bound D hφ hψ
    pick := fun hT hψ => computable_polynomial_predicate_2.ring_expr_independent_span D intermediate_field_matrix_condition_8 hT hψ
    sum := fun hφ hl => computable_polynomial_predicate_2.ring_expr_list_sum D hφ hl
    prod := fun hφ hl => computable_polynomial_predicate_2.ring_expr_list_prod D hφ hl
    det := fun hn hφ => computable_polynomial_predicate_2.laurent_pair_equivariance D intermediate_field_matrix_condition_8 hn hφ
    presentation_polynomials := fun he hφ => computable_polynomial_predicate_2.ring_expr_sum_and_prod D he hφ
    eq := fun hφ hψ => computable_polynomial_predicate_2.sequence_relation_ring_expr_eq D intermediate_field_matrix_2 hφ hψ
    not := fun hR => computable_polynomial_predicate_2.sequence_relation_not hR
    and := fun hR hS => computable_polynomial_predicate_2.sequence_relation_and D hR hS
    or := fun hR hS => computable_polynomial_predicate_2.sequence_relation_or D hR hS
    list_witness_eq := fun hR hl => computable_polynomial_predicate_2.sequence_relation_list_quantifiers D hR hl
    below := fun hR hn => computable_polynomial_predicate_2.sequence_relation_bounded_quantifiers D hR hn
    finite_type_witness_eq := fun he hR => computable_polynomial_predicate_2.uniform_padic_finite_quantifiers D he hR }

end w_arith.SearchHeights_1

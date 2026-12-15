import P.ExistsSeparablePolynomialRelation_M36418

noncomputable section

namespace w_arith.SearchHeights_1

open MvPolynomial V.SchemeSetting_1

namespace valuation_normalization

theorem get_default_of_fn {α : Type} {k : ℕ} (F : Fin k → α) (d : α) {j : ℕ} (h : j < k) :
    (List.ofFn F).getD j d = F ⟨j, h⟩ := by
  simp [List.getD_eq_getElem?_getD, h]

theorem get_default_of_fn_of_le {α : Type} {k : ℕ} (F : Fin k → α) (d : α) {j : ℕ} (h : k ≤ j) :
    (List.ofFn F).getD j d = d := by
  simp [List.getD_eq_getElem?_getD, not_lt.mpr h]

variable {N : ℕ} {η : ℕ → ℂ} {T : List ℕ}

theorem conjugate_field_get_default : (fun l => (List.ofFn (conjugate_field_at N η T)).getD l 0) = is_term_binary_nat N η T := by
  funext l
  rcases lt_or_ge l T.length with h | h
  · rw [get_default_of_fn _ _ h, term_eq_conjugate_field_at N η T h]
  · rw [get_default_of_fn_of_le _ _ h, is_term_binary_nat, list_entry_zero_of_length_le _ _ h]

theorem coe_aeval_intermediate_field {σ : Type} (v : σ → embedding_subfield N η) (P : MvPolynomial σ ℤ) :
    ((aeval v P : embedding_subfield N η) : ℂ) = aeval (fun k => (v k : ℂ)) P :=
  map_aeval_int (embedding_subfield N η).val.toRingHom v P

end valuation_normalization

open valuation_normalization in
theorem valuation_normalization_holds : valuation_normalization := by
  intro intermediate_field_matrix_2 h_loc_16078 coordinate_polynomial_5 N T Q η h_ne_zero_192 hT hgen hQ h_loc_18392
  have hB := is_transcendence_basis_conjugate_field intermediate_field_matrix_2 hT hgen hQ
  obtain ⟨⟨δ, hδ⟩, h_loc_23749⟩ := h_loc_16078 (embedding_subfield N η) T.length (conjugate_field_at N η T) hB
  obtain ⟨M, m, x, f, hx0, hxb, hη, hind, hlo_136⟩ := coordinate_polynomial_5 (embedding_subfield N η) T.length N δ
    (fun i : Fin N => indexed_embedding_element N η i) (List.length_pos_iff.mpr h_ne_zero_192) (adjoin_coordinates_eq_top_3 N η) h_loc_18392
  have h_subset_119 : IsTranscendenceBasis ℚ fun i : Fin T.length => f i.succ / f 0 :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite hB.cardinalMk_eq_trdeg.ge
  have h_loc_8509 := (h_loc_16078 (embedding_subfield N η) T.length _ h_subset_119).2
  obtain ⟨D, hD, hP⟩ := exists_common_number_field_extension intermediate_field_matrix_2 hT hQ x
  choose P hP using hP
  obtain ⟨Dc, h_loc_1476⟩ := exists_finset_encoder_decoder intermediate_field_matrix_2 D
  choose projections_preserve_neg_eigenspace hPc using fun j => exists_finset_encoder_decoder intermediate_field_matrix_2 (P j)
  choose phase_pair_condition hlo_107 using fun j => h_loc_23749 (x j)
  simp only [conjugate_field_get_default] at hlo_107
  choose admissible_parameter_pair h_le_7125 using fun l => h_loc_8509 (conjugate_field_at N η T l)
  have htop : IntermediateField.adjoin ℚ (Set.range x) = ⊤ := by
    rw [eq_top_iff, ← adjoin_coordinates_eq_top_3 N η, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    dsimp only
    rcases hη i with h | ⟨j, h⟩
    · rw [h]
      exact zero_mem _
    · rw [h]
      exact IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
  choose A B hAB using fun i => exists_separable_polynomial_relation x (htop ▸ IntermediateField.mem_top (x := f i))
  choose MultiplicativeBifiltration h_loc_13737 using fun i => exists_finset_encoder_decoder intermediate_field_matrix_2 (rename Fin.val (A i))
  choose Int_101 hBc using fun i => exists_finset_encoder_decoder intermediate_field_matrix_2 (rename Fin.val (B i))
  choose e U hU using fun i b => exists_integer_polynomial_span_multiple (fun j => x j / x b) _ (hlo_136 i b)
  choose Uc hUc using fun i b I => exists_finset_encoder_decoder intermediate_field_matrix_2 (rename Fin.val (U i b I))
  obtain ⟨c, hc⟩ : ∃ c : The_100, c = (Dc, List.ofFn projections_preserve_neg_eigenspace, List.ofFn phase_pair_condition, m, List.ofFn (fun i => (MultiplicativeBifiltration i, Int_101 i)),
      List.ofFn admissible_parameter_pair, List.ofFn fun i => List.ofFn fun b => (e i b, Finset.univ.toList.map fun I =>
        (Uc i b I, List.ofFn fun k => List.ofFn fun a => (I k a : ℕ)))) := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  have hc1 : c.1 = Dc := by rw [hc]
  have nor_101 : c.2.1 = List.ofFn projections_preserve_neg_eigenspace := by rw [hc]
  have hc3 : c.2.2.1 = List.ofFn phase_pair_condition := by rw [hc]
  have hlo_110 : c.2.2.2.1 = m := by rw [hc]
  have h_loc_9592 : c.2.2.2.2.1 = List.ofFn (fun i => (MultiplicativeBifiltration i, Int_101 i)) := by rw [hc]
  have h_loc_21023 : c.2.2.2.2.2.1 = List.ofFn admissible_parameter_pair := by rw [hc]
  have h_le_6282 : c.2.2.2.2.2.2 = List.ofFn fun i => List.ofFn fun b => (e i b, Finset.univ.toList.map fun I =>
      (Uc i b I, List.ofFn fun k => List.ofFn fun a => (I k a : ℕ))) := by rw [hc]
  have h_mem_2091 : (fun k => (is_term_binary_nat N η T k : ℂ)) = exists_independent_subfamily_span_eq T η := funext (cast_binary_term_eq_eval N η T hT)
  have h_loc_18413 : c.1.val (exists_independent_subfamily_span_eq T η) = (aeval (is_term_binary_nat N η T) D : ℂ) := by
    rw [hc1, h_loc_1476, coe_aeval_intermediate_field, h_mem_2091]
  have h_loc_13712 : bound_of_adjoint_spectral_condition (1 / c.1.val (exists_independent_subfamily_span_eq T η)) (exists_independent_subfamily_span_eq (List.range N) η) =
      fun k => ((bound_of_adjoint_spectral_condition (aeval (is_term_binary_nat N η T) D)⁻¹ (indexed_embedding_element N η) k : embedding_subfield N η) : ℂ) := by
    funext k
    cases k with
    | zero => simp [h_loc_18413]
    | succ k => exact (congrFun (coe_coordinates_eq_range N η) k).symm
  have h_loc_18213 : ∀ j : Fin (M + 1), c.exists_geometric_bound_of_generators N T η j = x j := by
    intro j
    rw [The_100.exists_geometric_bound_of_generators, h_loc_13712, nor_101, get_default_of_fn _ _ j.2, hPc, ← coe_aeval_intermediate_field, hP]
  have h_loc_9692 : ∀ j : Fin (M + 1),
      bound_of_adjoint_spectral_condition (c.exists_geometric_bound_of_generators N T η j) (exists_independent_subfamily_span_eq T η) = fun k => ((bound_of_adjoint_spectral_condition (x j) (is_term_binary_nat N η T) k : embedding_subfield N η) : ℂ) := by
    intro j
    funext k
    cases k with
    | zero => exact h_loc_18213 j
    | succ k => exact (cast_binary_term_eq_eval N η T hT k).symm
  have h_le_7000 : ∀ (l : Fin T.length) (j : Fin (M + 1)), c.finsum_over_fiber_eq_base_add_ite N T η l j = (δ l (x j) : ℂ) := by
    intro l j
    have h0 : aeval (bound_of_adjoint_spectral_condition (x j) (is_term_binary_nat N η T)) ((phase_pair_condition j).val (X : ℕ → MvPolynomial ℕ ℤ)) = 0 := by
      rw [← (intermediate_field_matrix_2 (phase_pair_condition j) []).2.2.2.2.2.1]
      exact (hlo_107 j).1
    have h1 : aeval (bound_of_adjoint_spectral_condition (x j) (is_term_binary_nat N η T)) (pderiv 0 ((phase_pair_condition j).val (X : ℕ → MvPolynomial ℕ ℤ))) ≠ 0 := by
      rw [← derivation_val_eq_aeval_pderiv intermediate_field_matrix_2]
      exact (hlo_107 j).2
    have has_deriv_at_radial_eval := derivation_of_polynomial_relation (δ l) (is_term_binary_nat N η T) T.length l l.2
      (fun k hk => by rw [is_term_binary_nat, list_entry_zero_of_length_le _ _ hk])
      (fun k hk => by rw [term_eq_conjugate_field_at N η T hk, hδ]; simp [Fin.ext_iff]) _ (x j) h0
    have com_102 : δ l (x j) = -aeval (bound_of_adjoint_spectral_condition (x j) (is_term_binary_nat N η T)) (pderiv ((l : ℕ) + 1) ((phase_pair_condition j).val (X : ℕ → MvPolynomial ℕ ℤ))) /
        aeval (bound_of_adjoint_spectral_condition (x j) (is_term_binary_nat N η T)) (pderiv 0 ((phase_pair_condition j).val (X : ℕ → MvPolynomial ℕ ℤ))) := by
      field_simp
      linear_combination has_deriv_at_radial_eval
    rw [The_100.finsum_over_fiber_eq_base_add_ite, hc3, get_default_of_fn _ _ j.2, h_loc_9692 j, ← coe_aeval_aeval, ← coe_aeval_aeval, derivation_val_eq_aeval_pderiv intermediate_field_matrix_2,
      derivation_val_eq_aeval_pderiv intermediate_field_matrix_2, com_102]
    push_cast
    ring
  have h_loc_8800 : ∀ (b : Fin (M + 1)) (I : Fin T.length → Fin (M + 1)),
      c.row_100 N T η b (List.ofFn fun a => (I a : ℕ)) = ((complement_jacobian ⇑δ fun a => x (I a) / x b : embedding_subfield N η) : ℂ) := by
    intro b I
    rw [The_100.row_100, complement_jacobian]
    refine Eq.trans ?_ (RingHom.map_det (embedding_subfield N η).val.toRingHom _).symm
    congr 1
    ext a l
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [get_default_of_fn _ _ a.2, h_le_7000 l (I a), h_le_7000 l b, h_loc_18213 (I a), h_loc_18213 b, Derivation.leibniz_div]
    have hb : (x b : ℂ) ≠ 0 := by exact_mod_cast hxb b
    simp only [smul_eq_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, IntermediateField.coe_val]
    push_cast
    field_simp
  have complex_function_pairing : ∀ i : Fin (T.length + 1), c.gram_form_eq_quadratic_of_sum N T η i = f i := by
    intro i
    rw [The_100.gram_form_eq_quadratic_of_sum, h_loc_9592, get_default_of_fn _ _ i.2]
    dsimp only
    rw [h_loc_13737, hBc, aeval_rename, aeval_rename,
      show c.exists_geometric_bound_of_generators N T η ∘ Fin.val = fun j : Fin (M + 1) => (x j : ℂ) from funext h_loc_18213,
      ← coe_aeval_intermediate_field, ← coe_aeval_intermediate_field, hAB i]
    norm_cast
  unfold The_100.theta_value_entry_nonvanishing
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h_loc_18413]
    exact_mod_cast hD
  · have := h_loc_18213 0
    simp only [Fin.val_zero] at this
    rw [this, hx0]
    rfl
  · rw [nor_101, hc3, List.length_ofFn, List.length_ofFn]
  · intro j hj
    rw [nor_101, List.length_ofFn] at hj
    refine ⟨?_, ?_⟩
    · rw [h_loc_18213 ⟨j, hj⟩]
      exact_mod_cast hxb ⟨j, hj⟩
    · unfold is_search_approximation
      rw [hc3, get_default_of_fn _ _ hj, h_loc_9692 ⟨j, hj⟩, ← coe_aeval_aeval, ← coe_aeval_aeval]
      exact ⟨by exact_mod_cast (hlo_107 _).1, by exact_mod_cast (hlo_107 _).2⟩
  · intro i hi
    rcases hη ⟨i, hi⟩ with h | ⟨j, h⟩
    · left
      rw [← coe_truncated_sequence N η hi, h]
      rfl
    · right
      refine ⟨j, by rw [nor_101, List.length_ofFn]; exact j.2, ?_⟩
      rw [h_loc_18213 j, ← coe_truncated_sequence N η hi, h]
  · intro l hl
    unfold is_search_approximation
    have key : bound_of_adjoint_spectral_condition (exists_independent_subfamily_span_eq T η l) (exists_independent_subfamily_span_eq (List.range T.length) fun i => c.gram_form_eq_quadratic_of_sum N T η (i + 1) / c.gram_form_eq_quadratic_of_sum N T η 0) =
        fun k => ((bound_of_adjoint_spectral_condition (conjugate_field_at N η T ⟨l, hl⟩) (fun k => (List.ofFn fun i : Fin T.length => f i.succ / f 0).getD k 0) k :
          embedding_subfield N η) : ℂ) := by
      funext k
      cases k with
      | zero =>
        rw [prepend_zero_index, prepend_zero_index, ← term_eq_conjugate_field_at N η T hl, cast_binary_term_eq_eval N η T hT]
      | succ k =>
        rw [prepend_succ, prepend_succ]
        rcases lt_or_ge k T.length with hk | hk
        · have h0 : c.gram_form_eq_quadratic_of_sum N T η 0 = f 0 := complex_function_pairing 0
          rw [range_restriction_apply _ _ hk, get_default_of_fn _ _ hk, complex_function_pairing ⟨k + 1, by omega⟩, h0]
          push_cast
          rfl
        · rw [list_entry_zero_of_length_le _ _ (by simpa using hk), get_default_of_fn_of_le _ _ (by simpa using hk)]
          rfl
    rw [h_loc_21023, get_default_of_fn _ _ hl, key, ← coe_aeval_aeval, ← coe_aeval_aeval]
    exact ⟨by exact_mod_cast (h_le_7125 _).1, by exact_mod_cast (h_le_7125 _).2⟩
  · intro i hi b hb
    rw [nor_101, List.length_ofFn] at hb
    dsimp only
    rw [h_le_6282, get_default_of_fn _ _ hi, get_default_of_fn _ _ hb]
    dsimp only
    rw [hlo_110, List.map_map, Finset.sum_map_toList, complex_function_pairing ⟨i, hi⟩]
    have hU' := congrArg (fun z : embedding_subfield N η => (z : ℂ)) (hU ⟨i, hi⟩ ⟨b, hb⟩)
    push_cast at hU'
    rw [hU']
    refine Finset.sum_congr rfl fun I _ => ?_
    have h_loc_12721 : (fun j => c.exists_geometric_bound_of_generators N T η j / c.exists_geometric_bound_of_generators N T η b) ∘ Fin.val =
        fun j : Fin (M + 1) => ((x j / x ⟨b, hb⟩ : embedding_subfield N η) : ℂ) := by
      funext j
      simp only [Function.comp_apply]
      rw [h_loc_18213 j, h_loc_18213 ⟨b, hb⟩]
      push_cast
      rfl
    simp only [Function.comp_apply]
    rw [hUc, aeval_rename, h_loc_12721, ← coe_aeval_intermediate_field, list_range_prod_eq_fin_prod]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [get_default_of_fn _ _ k.2, h_loc_8800 ⟨b, hb⟩]

end w_arith.SearchHeights_1

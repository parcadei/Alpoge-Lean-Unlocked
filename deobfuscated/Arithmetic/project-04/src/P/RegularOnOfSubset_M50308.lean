module
public import P.BombieriLangConjecture_M17540

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open AbcStatement_1

theorem number_field_bound_of_valuation_estimate (h_loc_21044 : witt_lift_valuation_condition) (h_loc_8922 : bombieri_lang_conjecture_17)
    (h_loc_4808 : bombieri_lang_condition_4) (h_loc_24243 : bombieri_lang_conjecture_15) (hLog : regular_differential_of_det_expansions)
    (h_loc_4955 : bombieri_lang_hypothesis) (h_loc_5826 : bombieri_lang_geometric_condition) : bombieri_lang_conjecture_8 := by
  intro k _ _ V n hn Y hY F _ _ _
  obtain ⟨A, hA, hE⟩ := h_loc_4955 h_loc_21044 h_loc_8922 h_loc_4808 h_loc_24243 hLog k V.coordinate_field_of_two_families n Y hn hY F
  exact h_loc_5826 k V F A hA hE

theorem prime_valuation_of_algebra_conditions (h_loc_23042 : integrally_closed_of_regular_localizations) (h_arg_11205 : strong_bombieri_lang)
    (hDiv : bombieri_bound_condition) (h_loc_14065 : bombieri_lang_hypothesis_1) (h_arg_2047 : bombieri_lang_uniformity_2)
    (h_loc_1609 : tensor_regularity_from_valuation_tests) : bombieri_lang_conclusion :=
  h_loc_1609 (h_arg_11205 h_loc_23042) hDiv h_loc_14065 h_arg_2047

theorem regular_on_of_subset {k K : Type} [Field k] [Field K] [Algebra k K] {n m : ℕ} {S T : Set K}
    (hST : S ⊆ T) {ω : PluriForm_1 k K n m} (hω : IsRegularOn_1 k n m S ω) :
    IsRegularOn_1 k n m T ω := by
  obtain ⟨t, c, z, hc, hz, rfl⟩ := hω
  exact ⟨t, c, z, fun a => hST (hc a), fun a e i => hST (hz a e i), rfl⟩

theorem bombieri_lang_of_prime_valuation_estimate (h_loc_5310 : finite_subalgebra_cover_of_valuations) (hMod : projective_image_criterion_nonempty)
    (h_le_3895 : bombieri_lang_arithmetic_condition) (h_loc_1609 : bombieri_lang_conclusion) (h_mem_1067 : bombieri_lang_conjecture_8) :
    bombieri_lang_conjecture_6 := by
  intro k _ _ V n hn h_loc_5913 F _ _ _
  obtain ⟨hT, m, ω, h_loc_10636, hω⟩ := h_loc_5913
  obtain ⟨J, A, hA, hcov⟩ := h_loc_5310 k V.coordinate_field_of_two_families n hT (hMod k V)
  obtain ⟨Y, hY⟩ := h_le_3895 k V.coordinate_field_of_two_families (hMod k V) J A (fun j => (hA j).1) hcov
  refine h_mem_1067 k V n hn Y ⟨hT, m, ω, h_loc_10636, fun i b q => ?_⟩ F
  obtain ⟨j, p, hp⟩ := hY b q
  exact regular_on_of_subset hp (h_loc_1609 k _ n m (A j) (hA j) hT (ω i) (hω i) p)

theorem number_field_bound_of_prime_estimate (hMod : projective_image_criterion_nonempty) (uniform_number_field_tuple_estimate : regularity_on_projective_image_local_rings)
    (h_mem_1067 : bombieri_lang_conjecture_8) : bombieri_lang_condition_1 := by
  intro k _ _ V n hn h_loc_5913 F _ _ _
  obtain ⟨hT, m, ω, h_loc_10636, hω⟩ := h_loc_5913
  obtain ⟨Y, hY⟩ := uniform_number_field_tuple_estimate k V.coordinate_field_of_two_families n m (n + 1) ω (hMod k V) hω
  exact h_mem_1067 k V n hn Y ⟨hT, m, ω, h_loc_10636, hY⟩ F

theorem field_reduction_of_bombieri_lang (h_loc_21044 : witt_lift_valuation_condition) (h_loc_5310 : finite_subalgebra_cover_of_valuations)
    (h_loc_8922 : bombieri_lang_conjecture_17) (h_loc_4808 : bombieri_lang_condition_4) (h_loc_24243 : bombieri_lang_conjecture_15)
    (hLog : regular_differential_of_det_expansions) (h_loc_4955 : bombieri_lang_hypothesis) (h_loc_5826 : bombieri_lang_geometric_condition)
    (hMod : projective_image_criterion_nonempty) (h_le_3895 : bombieri_lang_arithmetic_condition) (h_loc_23042 : integrally_closed_of_regular_localizations)
    (h_arg_11205 : strong_bombieri_lang) (hDiv : bombieri_bound_condition) (h_loc_14065 : bombieri_lang_hypothesis_1)
    (h_arg_2047 : bombieri_lang_uniformity_2) (h_loc_1609 : tensor_regularity_from_valuation_tests) : bombieri_lang_conjecture_6 :=
  bombieri_lang_of_prime_valuation_estimate h_loc_5310 hMod h_le_3895
    (prime_valuation_of_algebra_conditions h_loc_23042 h_arg_11205 hDiv h_loc_14065 h_arg_2047 h_loc_1609)
    (number_field_bound_of_valuation_estimate h_loc_21044 h_loc_8922 h_loc_4808 h_loc_24243 hLog h_loc_4955 h_loc_5826)

end w_arith.V.SchemeSetting_1

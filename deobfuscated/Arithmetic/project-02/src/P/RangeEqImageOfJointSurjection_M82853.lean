import P.WeightedFinsetEstimate_M11009

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Inter

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω} {x : K}

theorem Sub.lift (C : Sub Ω x) (T : DerivationEmbeddingInvariance K) (h : ∀ a ∈ T.1, ∃ a', algebraMap C.F K a' = a) :
    ∃ s : T.1 → C.F, (∀ e, algebraMap C.F K (s e) = e) ∧ Finset.univ.image (algebraMap C.F K ∘ s) = T.1 ∧ s ≠ 0 ∧
      exists_multiple_of_eigenvalue_mem (algebraMap C.F K ∘ s) = Finsupp.single T 1 := by
  choose s hs using h
  obtain ⟨a, ha, h0⟩ := T.2
  have h1 : Finset.univ.image (algebraMap C.F K ∘ fun e : T.1 => s e.1 e.2) = T.1 := by
    ext a
    simp [hs]
  have h2 : (fun e : T.1 => s e.1 e.2) ≠ 0 := Function.ne_iff.2 ⟨⟨a, ha⟩, fun h => h0 (by
    rw [← hs a ha, h]; simp)⟩
  obtain ⟨T', e1, e2⟩ := transport_mem_compact_chart (ring_hom_comp_ne_zero (algebraMap C.F K) h2)
  exact ⟨_, fun e => hs e.1 e.2, h1, h2, by rw [e2, Subtype.ext (e1.trans h1)]⟩

theorem Sub.range_eq_image_of_joint_surjection {C C₁ C₂ : Sub Ω x} {j₁ : C₁.F →ₐ[Ω] C.F} {j₂ : C₂.F →ₐ[Ω] C.F}
    (h₁ : ∀ a, algebraMap C.F K (j₁ a) = algebraMap C₁.F K a) (h₂ : ∀ a, algebraMap C.F K (j₂ a) = algebraMap C₂.F K a)
    {ι κ : Type} [Fintype ι] [Fintype κ] {s₁ : ι → C₁.F} {s₂ : κ → C₂.F}
    (h : Finset.univ.image (algebraMap C₁.F K ∘ s₁) = Finset.univ.image (algebraMap C₂.F K ∘ s₂)) :
    Set.range (j₁ ∘ s₁) = Set.range (j₂ ∘ s₂) := by
  ext a
  have := Finset.ext_iff.1 h (algebraMap C.F K a)
  simpa [← h₁, ← h₂] using this

theorem valued_extension_condition.up (hP : local_coordinates_polynomial_valuation_bound) (hG : projective_valuation_matrix_condition) (hI : Indep) (hE : bombieri_lang_height_hypothesis) (ht : TrivialPolynomialReduction L t) {C C' : Sub Ω x}
    (hy : Transcendental Ω C.y) {j : C.F →ₐ[Ω] C'.F} (hj : ∀ a, algebraMap C'.F K (j a) = algebraMap C.F K a)
    {ι κ : Type} [Fintype ι] [Fintype κ] {s : ι → C.F} {s' : κ → C.F} {Φ Φ' σ τ} (h1 : field_coordinate_relations Φ s) (h2 : field_coordinate_relations Φ s')
    (h3 : field_coordinate_relations Φ' (j ∘ s)) (h4 : field_coordinate_relations Φ' (j ∘ s')) (hσ : Num_100 L t Φ s σ) (hτ : Num_100 L t Φ' (j ∘ s) τ) :
    finrank Ω⟮C.y⟯ C.F * exists_exponential_counting_parameters L t (j ∘ s') (j ∘ s) τ = finrank Ω⟮C'.y⟯ C'.F * exists_exponential_counting_parameters L t s' s σ := by
  have := ht.infinite_of_trivial_reduction
  obtain ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := hG L Ω _ t ht ι s h1.1 Φ ∅ h1
  obtain ⟨Z', h_loc_22897, h_arg_452⟩ := hG L Ω _ t ht ι _ h3.1 Φ' ∅ h3
  obtain ⟨l, hl⟩ := hP L ι (Z ∪ Z') (by simp [map_zeta_ratio_inv_action, h_loc_22897])
  have a := (determinant_product_equations_of_fintype l fun z hz => hl z (Finset.mem_union_left _ hz)).1
  have a' := (h_arg_452 l fun z hz => hl z (Finset.mem_union_right _ hz)).1
  obtain ⟨d, -, d1, d2⟩ := hE L Ω _ t ht _ j C.y hy
  rw [show j C.y = C'.y from (algebraMap C'.F K).injective (by rw [hj, C.hy, C'.hy])] at d1
  rw [(hI L Ω _ t ht ι s h1.1 κ s' Φ Φ σ _ h1 h2 h1 h2 hσ).2 a,
    (hI L Ω _ t ht ι _ h3.1 κ _ Φ' Φ' τ _ h3 h4 h3 h4 hτ).2 a',
    show filtered_span_power_bound Ω (j ∘ s) l = j (filtered_span_power_bound Ω s l) by simp [filtered_span_power_bound], (d2 ι s h1.1).2 κ s' _ h2.1 a.1, d1]
  push_cast
  ring

theorem matrix_field_estimate : intermediate_valuation_interpolation := by
  intro hF hP hG hI hE blo_104 L Ω K _ _ _ _ _ t x ht hx T' T
  obtain ⟨⟨C₁⟩, deriv_eq_sub_base_value, tensor_valuation_bound⟩ := blo_104 Ω K x hx
  obtain ⟨C₀, -, -, hT, -⟩ := tensor_valuation_bound C₁ C₁ (T.1 ∪ T'.1)
  obtain ⟨s₀, -, a1, a2, -⟩ := C₀.lift T fun a ha => hT a (Finset.mem_union_left _ ha)
  obtain ⟨s₀', -, evr_100, blm_100, -⟩ := C₀.lift T' fun a ha => hT a (Finset.mem_union_right _ ha)
  obtain ⟨Φ₀, c1, c2⟩ := exists_common_coordinate_relations a2 blm_100
  obtain ⟨σ₀, h_ne_zero_819, -⟩ := weighted_finset_estimate hP hG ht c1 ∅
  refine ⟨exists_exponential_counting_parameters L t s₀' s₀ σ₀ / finrank Ω⟮C₀.y⟯ C₀.F, fun C ι κ _ _ s s' Φ σ e e' h1 h2 hσ => ?_⟩
  obtain ⟨C', j₀, j, -, degree_budget, hj⟩ := tensor_valuation_bound C₀ C ∅
  obtain ⟨Φ', h3, h4⟩ := exists_common_coordinate_relations (ring_hom_comp_ne_zero (j : C.F →+* C'.F) h1.1) (ring_hom_comp_ne_zero (j : C.F →+* C'.F) h2.1)
  obtain ⟨τ, hτ, -⟩ := weighted_finset_estimate hP hG ht h3 ∅
  obtain ⟨p1, -, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := (hF L Ω _ t ht ι _ h3.1).2.2.2.2 _ (j₀ ∘ s₀) (Sub.range_eq_image_of_joint_surjection degree_budget hj (a1.trans e.symm))
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, -, definable_exists_finite_coefficient_data⟩ := (hF L Ω _ t ht κ _ h4.1).2.2.2.2 _ (j₀ ∘ s₀') (Sub.range_eq_image_of_joint_surjection degree_budget hj (evr_100.trans e'.symm))
  have u := valued_extension_condition.up hP hG hI hE ht (deriv_eq_sub_base_value C).1 hj h1 h2 h3 h4 hσ hτ
  have u₀ := valued_extension_condition.up hP hG hI hE ht (deriv_eq_sub_base_value C₀).1 degree_budget c1 c2 ((transpose_mul_form_eq_form_mul _).1 h3) ((definable_exists_finite_coefficient_data _).1 h4) h_ne_zero_819 ((transpose_mul_form_eq_form_mul _).2 _ hτ)
  have e : exists_exponential_counting_parameters L t (j₀ ∘ s₀') (j₀ ∘ s₀) τ = exists_exponential_counting_parameters L t (j ∘ s') (j ∘ s) τ := by
    simp only [exists_exponential_counting_parameters, homogeneous_pullback_vanishing, p1, projection_eq_of_bracket_eq_zero, bracket_quadratic_form_le, definable_formula_exists_arrays]
    rfl
  have n₀ : (finrank Ω⟮C₀.y⟯ C₀.F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (deriv_eq_sub_base_value C₀).2.ne'
  have n' : (finrank Ω⟮C'.y⟯ C'.F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (deriv_eq_sub_base_value C').2.ne'
  rw [e] at u₀
  rw [← mul_div_assoc, div_eq_iff n₀]
  apply mul_left_cancel₀ n'
  linear_combination (finrank Ω⟮C₀.y⟯ C₀.F : ℝ) * u - (finrank Ω⟮C.y⟯ C.F : ℝ) * u₀

theorem matrix_extension_estimate : intermediate_valuation_descent_1 := by
  intro hP hG hI blo_104 L Ω K _ _ _ _ _ t x ht hx B hB D D'
  obtain ⟨⟨C₁⟩, deriv_eq_sub_base_value, tensor_valuation_bound⟩ := blo_104 Ω K x hx
  have key : B = B.flip := by
    ext T' T
    obtain ⟨C, -, -, hT, -⟩ := tensor_valuation_bound C₁ C₁ (T.1 ∪ T'.1)
    obtain ⟨s, -, a1, a2, -⟩ := C.lift T fun a ha => hT a (Finset.mem_union_left _ ha)
    obtain ⟨s', -, evr_100, blm_100, -⟩ := C.lift T' fun a ha => hT a (Finset.mem_union_right _ ha)
    obtain ⟨Φ, c1, c2⟩ := exists_common_coordinate_relations a2 blm_100
    obtain ⟨σ, hσ, -⟩ := weighted_finset_estimate hP hG ht c1 ∅
    obtain ⟨σ', hσ', -⟩ := weighted_finset_estimate hP hG ht c2 ∅
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (deriv_eq_sub_base_value C).2.ne') ((hB T' T C _ _ s s' Φ σ a1 evr_100 c1 c2 hσ).trans
      (((hI L Ω _ t ht _ s a2 _ s' Φ Φ σ σ' c1 c2 c1 c2 hσ).1 hσ').trans
        (hB T T' C _ _ s' s Φ σ' evr_100 a1 c2 c1 hσ').symm))
  exact LinearMap.congr_fun (LinearMap.congr_fun key D) D'

theorem matrix_restriction_bound : intermediate_valuation_lifting := by
  intro k l hF hP hG L Ω K _ _ _ _ _ t x ht hx B hB C ι _ s hs
  have hC := k.has_100
  have h0 : (![1, algebraMap Ω C.F t] : Fin 2 → C.F) ≠ 0 := Function.ne_iff.2 ⟨0, by simp⟩
  obtain ⟨Φ, c1, c2⟩ := exists_common_coordinate_relations hs h0
  obtain ⟨σ, hσ, -⟩ := weighted_finset_estimate hP hG ht c1 ∅
  have e := hB.exists_exponential_counting_parameters C c1 c2 hσ
  rw [show algebraMap C.F K ∘ ![1, algebraMap Ω C.F t] = ![1, algebraMap Ω K t] by
    ext i; fin_cases i <;> simp [← IsScalarTower.algebraMap_apply]] at e
  have f1 := (hF L Ω _ t ht _ _ h0).1
  have hl : ∀ P : Place_1 Ω C.F, low ![1, algebraMap Ω C.F t] P = 0 := fun P => by
    obtain ⟨i, hi, h⟩ := (f1 P).2.2.1
    fin_cases i
    · exact h.symm.trans (P.neighborhood_condition_prod hC.intermediate_field_polynomial_condition_holds_6)
    · exact h.symm.trans (hC.field_algebra_condition Ω _ P t (by simpa using hi))
  have hh : ∀ P : Place_1 Ω C.F, affineHeight_1 L ![1, algebraMap Ω C.F t] t P = 1 := fun P => by
    have : ∀ b : AbsoluteValueExtensionPoint L t, exists_column_choice_for_det_product ![1, algebraMap Ω C.F t] P b.1 = max 1 (b.1 t) := fun b => by
      simp [exists_column_choice_for_det_product, hl, Finset.univ_fin2, P.val_100 hC, P.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31]
    simp only [affineHeight_1, this, (l.discriminant_error_condition L Ω t ht).2.1, neg_neg]
  have hz : exists_linear_derivation_matrix Ω ![1, algebraMap Ω C.F t] = 0 := Finsupp.ext fun P => by simp [(f1 P).1, hl]
  rw [exi_113, e, ← ((hF L Ω _ t ht ι s hs).2.2.2.1 σ hσ.1).1]
  simp [exists_exponential_counting_parameters, hh, hz, CartierDivisor.finrank_adjoin_le_card_of_galois_labels, Finsupp.sum]

end w_arith.ValuedFieldExtensions_5.Inter

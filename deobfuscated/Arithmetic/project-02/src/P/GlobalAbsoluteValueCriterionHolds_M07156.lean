import P.TranslatedThresholdFamily_M97857
import P.PowMulMemOfSpanMulLe_M04593
import P.ExistsCommonFieldOfDefinition_M21553

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Data_1

open Module IntermediateFieldIndependence_2 IntermediateField RingExpr IntegralZeroSetBounds Filter DynamicalSetting_1 Val
open scoped Classical NNReal

theorem global_absolute_value_criterion_holds : global_absolute_value_criterion := by
  intro hp transformed_chart_value chart_linear_comp_eq_transition en exists_injective_matrix_extension bounded_relation_complexity_of_section_coordinate exists_uniform_exponent_for_matrix_coefficients le g L
  obtain ⟨A, hA, bounded_relation_complexity_of_section_coordinate⟩ := bounded_relation_complexity_of_section_coordinate L
  refine ⟨g * A, by positivity, fun K _ _ _ X s b V hb hL ⟨f, Z, h1, h2, h3⟩ => ?_⟩
  have hf : Dua_100 X 1 f := ⟨h1, h2⟩
  obtain ⟨M, Q, hQ⟩ := en base_field K X s b hb L
  obtain ⟨Z', V', -, hV⟩ := (le K X s g L b hb hL).2 f hf
  obtain ⟨p1, -, p2⟩ := chart_linear_comp_eq_transition base_field K X s b hb L 1 M Q g f one_pos hL hQ (Dua_100.pow_mul_mem_of_span_mul_le hf)
  obtain ⟨r1, r2⟩ := transformed_chart_value base_field (Fin M) g (derivation_bound_of_polynomial_system Q f)
  obtain ⟨σ, hσ⟩ := r1.mp (p1 h1)
  obtain ⟨E, _, _, _, T, hE, int_109⟩ := exists_common_field_of_definition hp
    (insert ((derivation_bound_of_polynomial_system Q f).submatrix id σ).det (Finset.univ.image b ∪ (Z ∪ Z')))
  obtain ⟨-, s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ := exists_injective_matrix_extension E T
  have hr (j : Fin g) : absolute_value_profile_condition T (fun v => -Real.log (⨅ l, v ((Q (σ j)).val X.x - b l))) ∧
      T.lie_word_functional_of_graph_condition (fun v => -Real.log (⨅ l, v ((Q (σ j)).val X.x - b l))) ≤ finrank ℚ E * (A * (ht b + 1)) := by
    obtain ⟨-, h4, i, i', l, h5, abv_100⟩ : Q (σ j) ∈ eq_zero_of_grid_vanishing X b L := hQ ▸ ⟨_, rfl⟩
    exact bounded_relation_complexity_of_section_coordinate E T s b i i' l _ (by unfold InvariantPairApproximation at hL; omega) h5 (fun i => int_109 _ (by simp)) abv_100 h4
  obtain ⟨a1, a2⟩ := determinant_product_equations_of_pos _ (int_109 _ (Finset.mem_insert_self _ _))
  obtain ⟨evr_100, blm_100⟩ := s2 _ (-1) a1
  obtain ⟨c1, c2⟩ := mul_vec_eq_zero_of_det_ne_zero (Fin g) _ fun j => (hr j).1
  obtain ⟨d1, d2, -⟩ := s1 _ _ evr_100 c1
  have key (v : AbsoluteValue base_field ℝ) : -Real.log (weighted_coordinate_height v X b L 1 f) ≤ -1 * Real.log (v ((derivation_bound_of_polynomial_system Q f).submatrix id σ).det) +
      ∑ j, -Real.log (⨅ l, v ((Q (σ j)).val X.x - b l)) := by
    have pos (j) : 0 < wt v b (fun j => (Q j).val X.x) 1 j := by
      obtain ⟨c, h, h'⟩ := (p2 v).1 j
      exact h' ▸ v.pos h
    have := Real.log_le_log (mul_pos (v.pos hσ) (Finset.prod_pos fun j _ => pos (σ j)))
      ((r2 v _ fun j => (pos j).le).2.1 σ)
    rw [Real.log_mul (v.pos hσ).ne' (Finset.prod_pos fun j _ => pos (σ j)).ne',
      Real.log_prod fun j _ => (pos (σ j)).ne', ← exists_uniform_exponent_for_matrix_coefficients base_field K X s b hb L 1 M Q g f one_pos hL hQ (Dua_100.pow_mul_mem_of_span_mul_le hf) v] at this
    simp only [wt, pow_one] at this
    rw [Finset.sum_neg_distrib]
    linarith
  have := (h3 E T fun a ha => int_109 a (by simp [ha])).trans ((s1 _ _ (hV E T fun a ha => int_109 a (by simp [ha])).1 d1).2.2 0
    (fun v => by simpa using key _) fun v => key _)
  rw [d2, blm_100, a2, c2] at this
  have h7 := Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => (hr j).2
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h7
  exact le_of_mul_le_mul_left (by linarith) hE

end w_arith.ValuedFieldExtensions_5.Data_1

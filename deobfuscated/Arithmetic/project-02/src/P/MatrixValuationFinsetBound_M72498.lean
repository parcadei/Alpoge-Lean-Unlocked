import P.RationalUltrascale_M62789

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Loc

open Module IntermediateFieldIndependence_2 Val
open scoped NNReal Classical

theorem matrix_valuation_finset_bound : matrix_minor_bound := by
  intro T h1 h2 h3 L Ω F _ _ _ _ _ _ t₀ hB hg X b S M hM hS n
  have hC := T.exists_map_of_projective_relations.has_100
  have sk := T.loc.skel L S
  have key : 2 ≤ n → ∀ y ∈ S.FilteredRationalSection n 0, ∃ s ∈ exists_ball_differentiable_scaled_chart X b.1 n, ∀ β : S.monodromy_comparison_condition, β.2.finrank_le_sum_local_contributions 0 (y β.1 * S.gen β ^ (n : ℤ)) ∧
      ∃ u, u ≠ 0 ∧ β.2.valuation_pow_degree_le_of_total_degree_le u = 0 ∧ (β ∈ S.filtration_data_of_injective_cast → β.2.val u = 1) ∧ local_sections_eq_near_of_eq X M n β s = y β.1 * S.gen β ^ (n : ℤ) * u :=
    fun hn y hy => by
    obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays, rfl⟩ := T.exists_map_of_projective_relations.form.exists_theta_mem_mul_with_smul_identity L Ω F t₀ hB hg X b S M hM hS n (by omega) y hy
    refine ⟨q, ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩, fun β => ⟨?_, ?_⟩⟩
    · have := β.2.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 ((hC.algebraic_extension_condition_1 _ _ _ _).mp (((sk.2.2.2.2.2.1 n 0 _ fun _ _ => rfl).mp hy).1 β.1) β.2)
        (.inr (β.2.valuation_exponent_zpow_1 hC.intermediate_field_polynomial_condition_holds_6 (sk.2.2.1 β).1 n).ge)
      refine β.2.place_order_antitone (le_of_eq ?_) this
      simp [(sk.2.2.1 β).2, mul_add]
    · obtain ⟨u, u0, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := (T.exists_map_of_projective_relations.form.valuation_independence_1 L Ω F t₀ hB X b S M hM.pre β n q).2.2.2
      rw [(T.exists_map_of_projective_relations.form.frame_valuation L Ω F t₀ hB X b S M hM.pre n (by omega) q bracket_quadratic_form_le).2, Finset.sup_le_iff] at definable_formula_exists_arrays
      exact ⟨u, u0, u1, mem_subfield_of_algebraic_sequence, by rw [local_sections_eq_near_of_eq, ← zpow_natCast, triple_sub_one_mul_eq_zero (definable_formula_exists_arrays _ (Finset.mem_univ _))]⟩
  have homogeneous_eval_ne_zero_and_place := fun (β : S.monodromy_comparison_condition) {a a'} => β.2.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (a := a) (b := a')
  refine ⟨fun hn γ => ?_, fun hn E e1 e2 l => ?_, fun hn γ hγ => ?_⟩
  · obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := h3 L S γ n hS (by omega)
    obtain ⟨s, s1, s2⟩ := key (by omega) y mixed_anticommutator_eq_scaled_delta
    obtain ⟨g, u, u0, u1, -, e⟩ := s2 γ
    refine ⟨s, s1, ?_⟩
    rw [e, homogeneous_eval_ne_zero_and_place γ g (.inr u1.ge)]
    exact mul_ne_zero y2 ((γ.2.value_ne_zero_iff_order_eq_zero hC u0 (.inr u1.ge)).mpr u1)
  · obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := h1 L S E n l hS e1 e2 (by omega)
    obtain ⟨s, s1, s2⟩ := key hn y mixed_anticommutator_eq_scaled_delta
    refine ⟨s, s1, fun β h => ?_⟩
    obtain ⟨g, u, -, u1, mem_subfield_of_algebraic_sequence, e⟩ := s2 β
    rw [e, homogeneous_eval_ne_zero_and_place β g (.inr u1.ge), mem_subfield_of_algebraic_sequence (Finset.mem_filter.mp (e1 h)).1, mul_one, y2 β h]
  · obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := (h2 L S γ n hγ).2 (by omega)
    obtain ⟨s, s1, s2⟩ := key (by omega) y mixed_anticommutator_eq_scaled_delta
    refine ⟨s, s1, ?_, fun β h h' => ?_⟩
    · obtain ⟨-, u, u0, u1, -, e⟩ := s2 γ
      rw [e, hC.intermediate_field_polynomial_condition_holds_6 _ _ _ _ _ (fun h => by simp only [h, Place_1.valuation_eq_exp_neg_order, zero_ne_one] at y2) u0, y2, u1, add_zero]
    · obtain ⟨-, u, -, u1, -, e⟩ := s2 β
      rw [e]
      exact β.2.place_order_antitone (by omega) (β.2.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (h_le_4472 β h h') (.inr u1.ge))

end w_arith.ValuedFieldExtensions_5.Loc

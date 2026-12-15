import P.FgAdjoinAndIsTranscendenceBasis_M69164

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Data_1

open Module IntermediateFieldIndependence_2 IntermediateField RingExpr IntegralZeroSetBounds Filter DynamicalSetting_1 Val
open scoped Classical NNReal

theorem polynomial_elimination_condition_holds : polynomial_relation_principle := by
  intro cl or k K _ _ _ _ X s b hb w φ hφ
  obtain ⟨-, -, -, -, ho⟩ := or k K X s b hb
  rw [gap_basis_weight_pairing_formula cl] at hφ
  refine ⟨fun w' ψ hψ => ?_, fun ψ hψ => ?_, fun y hy => ?_, fun y hy hc => ?_⟩
  · rw [gap_basis_weight_pairing_formula cl] at hψ ⊢
    intro y
    convert y.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 (hφ y) (hψ y) using 1
    push_cast
    ring
  · rw [gap_basis_weight_pairing_formula cl] at hψ ⊢
    intro y
    obtain ⟨h1, h2⟩ := X.canonical_order_of_uniformizer cl.field_algebra_condition cl.continuous_polynomial_eq cl.field_algebra_condition_10 cl.field_extension_condition_11 y (y.rec_101 cl.algebraic_extension_condition_3)
    generalize X.D y.exists_bounded_homogeneous_reduction = θ at h1 h2
    have h3 : y.finrank_le_sum_local_contributions (X.K y) θ⁻¹ := .inr (by rw [y.valuation_exponent_inv_3 cl.intermediate_field_polynomial_condition_holds_6 h1, h2])
    have h4 : y.finrank_le_sum_local_contributions (-X.K y) θ := .inr (by rw [h2, neg_neg])
    have h5 (a) (h : y.finrank_le_sum_local_contributions (-(w * X.K y)) a) : ∃ f, y.finrank_le_sum_local_contributions 0 f ∧ a = f * θ ^ w :=
      ⟨a * θ⁻¹ ^ w, by simpa using y.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 h (local_bound_pow_1 cl h3 w), by simp [h1]⟩
    obtain ⟨f, hf, rfl⟩ := h5 φ (hφ y)
    obtain ⟨f', hf', rfl⟩ := h5 ψ (hψ y)
    have e : f * θ ^ w * X.D (f' * θ ^ w) - f' * θ ^ w * X.D (f * θ ^ w) = θ ^ (2 * w) * (f * X.D f' - f' * X.D f) := by
      simp only [X.D.leibniz, smul_eq_mul]
      ring
    rw [e]
    convert y.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 (local_bound_pow_1 cl h4 (2 * w)) (y.local_bound_sub cl.intermediate_field_polynomial_condition_holds_6 cl.to_add_valuation_1
      (y.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 hf (derivative_valuation_lower_bound cl X hf')) (y.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 hf' (derivative_valuation_lower_bound cl X hf))) using 1
    push_cast
    ring
  · obtain ⟨-, -, h1, h2, -⟩ := (ho y).2 _ (cl.field_extension_condition_31 k K y _ hy)
    have h3 : y.finrank_le_sum_local_contributions (X.K y) (exists_real_invertible_intertwiner X b) := by
      by_cases hc : y.val X.x ∈ Set.range b
      · obtain ⟨i, hi⟩ := hc
        rw [exists_real_invertible_intertwiner, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← add_zero (X.K y)]
        exact y.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 (.inr (by rw [h1, hi]; omega))
          (BaseChangeCompatibility.witt_filtration_finset_prod cl _ fun j _ => BaseChangeCompatibility.fg_adjoin_and_is_transcendence_basis cl ⟨hy, rfl⟩ (.const cl (b j))).1
      · rw [h2 hc]
        exact (BaseChangeCompatibility.exists_real_invertible_intertwiner cl ⟨hy, rfl⟩ b).1
    simpa using y.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 (hφ y) (local_bound_pow_1 cl h3 w)
  · have h1 := ((ho y).2 _ (cl.field_extension_condition_31 k K y _ hy)).2.2.2.1 hc
    have h2 : y.finrank_le_sum_local_contributions 0 φ := by simpa [h1] using hφ y
    exact ⟨h2, by simpa [h1] using derivative_valuation_lower_bound cl X h2⟩

end w_arith.ValuedFieldExtensions_5.Data_1

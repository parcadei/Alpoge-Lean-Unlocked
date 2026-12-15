module
public import P.ValuationExtensionCondition_M88353

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual.Lift
open scoped NNReal

variable {F : Type} [Field F] [Algebra base_field F]

private lemma exists_base_element_same_valuation_1 {s : AbsoluteValueExtensionPoint} {v : Valuation F ℝ≥0} (wed_100 : LocallyScaledValuation s v) (x : F) :
    ∃ a : base_field, s.v a = v x ∧ (a = 0 ↔ x = 0) := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx], by simp [hx]⟩
  obtain ⟨K, π, hS, -, uniformizer_ne_zero_1, -, hK⟩ := wed_100.level {x}
  obtain ⟨n, hn⟩ := hK x (hS (by simp)) hx
  exact ⟨π ^ n, by rw [map_zpow₀, hn], ⟨fun h => absurd h (zpow_ne_zero n uniformizer_ne_zero_1), fun h => absurd h hx⟩⟩

private lemma valuation_le_one_of_close {s : AbsoluteValueExtensionPoint} {v : Valuation F ℝ≥0} (wed_100 : LocallyScaledValuation s v) {c e : base_field} (hc : s.v c ≤ 1)
    (he : s.v e ≤ 1) {x : F} (hx : v (x - algebraMap base_field F e) ≤ s.v c) : v x ≤ 1 := by
  have : x = (x - algebraMap base_field F e) + algebraMap base_field F e := by ring
  rw [this]
  exact (Valuation.map_add _ _ _).trans (max_le (hx.trans hc) (by rw [wed_100.const]; exact he))

private lemma right_eq_one_of_mul_eq_one {x y : ℝ≥0} (hx : x ≤ 1) (hy : y ≤ 1) (h : x * y = 1) : x = 1 := by
  refine le_antisymm hx ?_
  by_contra hlt
  push_neg at hlt
  have : x * y ≤ x := mul_le_of_le_one_right (by positivity) hy
  rw [h] at this
  exact absurd (this.trans_lt hlt) (lt_irrefl 1)

public theorem valuation_matrix_bound_3 : valuation_extension_with_power_approximation := by
  classical
  intro h_le_6850 _ h_loc_22387 F _ _ s v g T ψ f c r hT hψ hf hr hc hc1
  have hP := hT.place
  have h_ne_zero_861 : ∀ x : base_field, x ≠ 0 → algebraMap base_field F x ≠ 0 := fun x hx => (map_ne_zero (algebraMap base_field F)).2 hx
  obtain ⟨a, ha, ha0⟩ := exists_base_element_same_valuation_1 hP ψ
  have h_loc_12293 : a ≠ 0 := fun h => hψ (ha0.1 h)
  obtain ⟨b, hb, analytic_polynomial_condition_of_special_linear⟩ := exists_base_element_same_valuation_1 hP (f - 1)
  obtain ⟨u, hwu, hu⟩ : ∃ u, f - 1 = algebraMap base_field F b * u ∧ v u ≤ 1 := by
    by_cases h : b = 0
    · exact ⟨0, by simp [analytic_polynomial_condition_of_special_linear.1 h], by simp⟩
    refine ⟨(f - 1) / algebraMap base_field F b, by rw [mul_div_cancel₀ _ (h_ne_zero_861 b h)], ?_⟩
    rw [map_div₀, hP.const, hb]
    exact div_self_le_one _
  have h_loc_7442 : v (ψ / algebraMap base_field F a) ≤ 1 := by
    rw [map_div₀, hP.const, ha]; exact div_self_le_one _
  have h_mem_2496 : v (algebraMap base_field F a / ψ) ≤ 1 := by
    rw [map_div₀, hP.const, ha]; exact div_self_le_one _
  obtain ⟨v', t, hv', hfr, hS⟩ := h_loc_22387 F s v g T {u, ψ / algebraMap base_field F a, algebraMap base_field F a / ψ} c hT
    (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption) hc hc1
  obtain ⟨weighted_projectors_mul_inverse, h_arg_7780, hau⟩ := hS u (by simp)
  obtain ⟨a1, h_arg_3318, harnack_imaginary_part⟩ := hS (ψ / algebraMap base_field F a) (by simp)
  obtain ⟨a2, h_arg_7931, polynomial_differentiation⟩ := hS (algebraMap base_field F a / ψ) (by simp)
  have h1 := valuation_le_one_of_close hv' hc1.le h_arg_3318 harnack_imaginary_part
  have h2 := valuation_le_one_of_close hv' hc1.le h_arg_7931 polynomial_differentiation
  have height_bound_prod : v' (ψ / algebraMap base_field F a) * v' (algebraMap base_field F a / ψ) = 1 := by
    rw [← map_mul, show ψ / algebraMap base_field F a * (algebraMap base_field F a / ψ) = 1 by
      field_simp [h_ne_zero_861 a h_loc_12293, hψ], map_one]
  have hψ' : v' ψ = v ψ := by
    have h3 := right_eq_one_of_mul_eq_one h1 h2 height_bound_prod
    rw [map_div₀, hv'.const, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 h_loc_12293)] at h3
    rw [h3, ha]
  have h_le_7347 : s.v (b * weighted_projectors_mul_inverse) ≤ r := by
    rw [map_mul, hb]
    exact (mul_le_of_le_one_right (by positivity) h_arg_7780 : v (f - 1) * s.v weighted_projectors_mul_inverse ≤ v (f - 1)).trans hf
  have hunit : s.v (1 + b * weighted_projectors_mul_inverse) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left, map_one]
    rw [map_one]; exact h_le_7347.trans_lt hr
  obtain ⟨k, hk⟩ := IsAlgClosed.exists_pow_nat_eq (1 + b * weighted_projectors_mul_inverse) s.prime.pos
  have matrix_comparison_of_local_data : k ≠ 0 := by
    rintro rfl
    rw [zero_pow s.prime.ne_zero] at hk
    rw [← hk, map_zero] at hunit
    exact zero_ne_one hunit
  have hK0 : (1 + b * weighted_projectors_mul_inverse) ≠ 0 := by rw [← hk]; exact pow_ne_zero _ matrix_comparison_of_local_data
  refine ⟨v', _, k, hv', hfr, ?_, hψ', matrix_comparison_of_local_data, ?_⟩
  · have key := (h_le_6850 base_field F g (fun i => (T i - algebraMap base_field F (t i)) / algebraMap base_field F c)).1 ψ T
      (Matrix.diagonal fun _ => algebraMap base_field F c) (by
        intro i
        simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        have hTi : T i = c • ((T i - algebraMap base_field F (t i)) / algebraMap base_field F c) + algebraMap base_field F (t i) := by
          rw [Algebra.smul_def]; field_simp [h_ne_zero_861 c hc]; ring
        conv_lhs => rw [hTi]
        rw [map_add, Derivation.map_algebraMap, add_zero, Derivation.map_smul, algebraMap_smul])
    rw [key, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · have hf' : f = 1 + algebraMap base_field F b * u := by linear_combination hwu
    have h_loc_8746 : algebraMap base_field F k ^ s.p = algebraMap base_field F (1 + b * weighted_projectors_mul_inverse) := by rw [← map_pow, hk]
    have hK : algebraMap base_field F (1 + b * weighted_projectors_mul_inverse) ≠ 0 := h_ne_zero_861 _ hK0
    have : f / algebraMap base_field F k ^ s.p - 1 =
        algebraMap base_field F b * (u - algebraMap base_field F weighted_projectors_mul_inverse) / algebraMap base_field F (1 + b * weighted_projectors_mul_inverse) := by
      rw [h_loc_8746, hf']
      rw [map_add, map_one, map_mul] at hK ⊢
      field_simp
      ring
    rw [this, map_div₀, map_mul, hv'.const, hv'.const,   hunit, div_one, hb]
    exact mul_le_mul' hf hau

end w_arith.AbelianHeights_1.Dual.Lift

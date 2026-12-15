import P.PolynomialParameterBoundOfPowLe_M82316
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module
open scoped NNReal Classical

private theorem place_val_zero {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (cl : Bou_101)
    (P : Place_1 k F) : P.val 0 = 0 := (P.place_val_eq_zero_iff cl (Or.inl rfl)).2 (Or.inl rfl)

private theorem ne_zero_of_place_value_ne_zero {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
    {P : Place_1 k F} {a : F} (h : P.valuation_pow_degree_le_of_total_degree_le a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h P.valuation_eq_exp_neg_order

theorem real_valuation_principle : valuation_extension_condition_8 := by
  intro cl k F _ _ _ hc X P
  have : CharZero k := hc.field_identity_eq
  have hz := P.rec_101 cl.algebraic_extension_condition_3
  set z := P.exists_bounded_homogeneous_reduction
  have h_loc_8439 : z ≠ 0 := ne_zero_of_place_value_ne_zero (P := P) (by omega)
  obtain ⟨hD, hK⟩ := X.canonical_order_of_uniformizer cl.field_algebra_condition cl.continuous_polynomial_eq cl.field_algebra_condition_10 cl.field_extension_condition_11 P hz
  have keep : ∀ f, P.finrank_le_sum_local_contributions 0 f → P.finrank_le_sum_local_contributions 0 ((X.D z)⁻¹ * X.D f) := fun f hf =>
    (cl.field_algebra_condition_4 k F P _).1 ((cl.field_finset_condition k F P z (((X.D z)⁻¹ • X.D).restrictScalars ℤ) 0 hz fun c => by simp).1.2
      (by simp [hD]) f ((cl.field_algebra_condition_4 k F P _).2 hf))
  have hinv : P.valuation_pow_degree_le_of_total_degree_le (X.D z)⁻¹ = X.K P := by rw [P.valuation_exponent_inv_3 cl.intermediate_field_polynomial_condition_holds_6 hD, hK]
  refine ⟨fun c h => ?_, fun h => ?_, fun u c hu hn => ?_⟩
  · have := X.hD
    rw [h] at this
    simp at this
  · have := keep _ h
    rwa [X.hD, mul_one, P.filtration_iff_le_valuation (inv_ne_zero hD), hinv] at this
  · have h_loc_9617 : X.D (u • X.x + algebraMap k F c) = algebraMap k F u := by
      simp [X.hD, Algebra.algebraMap_eq_smul_one]
    generalize u • X.x + algebraMap k F c = t at hn h_loc_9617
    have ht : t ≠ 0 := ne_zero_of_place_value_ne_zero hn
    obtain ⟨s, hs0, hs, polynomial_criterion_of_level_bounds⟩ : ∃ s, s ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le s = 0 ∧ t = z ^ P.valuation_pow_degree_le_of_total_degree_le t * s := by
      refine ⟨t / z ^ P.valuation_pow_degree_le_of_total_degree_le t, div_ne_zero ht (zpow_ne_zero _ h_loc_8439), ?_, (mul_div_cancel₀ _ (zpow_ne_zero _ h_loc_8439)).symm⟩
      rw [P.ord_div cl.intermediate_field_polynomial_condition_holds_6 ht (zpow_ne_zero _ h_loc_8439), P.valuation_exponent_zpow_1 cl.intermediate_field_polynomial_condition_holds_6 h_loc_8439, hz]
      ring
    generalize P.valuation_pow_degree_le_of_total_degree_le t = n at hn polynomial_criterion_of_level_bounds
    have hn' : (n : k) ≠ 0 := by exact_mod_cast hn
    have e : algebraMap k F u * (X.D z)⁻¹ =
        algebraMap k F n * (z ^ (n - 1) * s) + z ^ n * ((X.D z)⁻¹ * X.D s) := by
      rw [← h_loc_9617, polynomial_criterion_of_level_bounds, Derivation.leibniz, Derivation.leibniz_zpow]
      simp only [smul_eq_mul, zsmul_eq_mul, map_intCast]
      field_simp
      ring
    have h1 : P.valuation_pow_degree_le_of_total_degree_le (algebraMap k F n * (z ^ (n - 1) * s)) = n - 1 := by
      rw [P.valuation_mul_constant cl.intermediate_field_polynomial_condition_holds_6 cl.field_algebra_condition hn', cl.intermediate_field_polynomial_condition_holds_6 k F P _ _ (zpow_ne_zero _ h_loc_8439) hs0,
        P.valuation_exponent_zpow_1 cl.intermediate_field_polynomial_condition_holds_6 h_loc_8439, hz, hs]
      ring
    rw [← hinv, ← P.valuation_mul_constant cl.intermediate_field_polynomial_condition_holds_6 cl.field_algebra_condition hu, e]
    rcases P.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 (Or.inr (le_refl (P.valuation_pow_degree_le_of_total_degree_le (z ^ n)))) (keep s (Or.inr hs.ge)) with h | h
    · rw [h, add_zero, h1]
    · rw [P.valuation_exponent_zpow_1 cl.intermediate_field_polynomial_condition_holds_6 h_loc_8439, hz] at h
      rw [P.order_add_of_order_lt_1 cl (mul_ne_zero ((map_ne_zero _).2 hn') (mul_ne_zero (zpow_ne_zero _ h_loc_8439) hs0)) (by omega), h1]

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

import P.EquivariantRadialContraction_M86133
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.ValuedFieldExtensions_5.IntegralZeroSetBounds.FieldFilter

open IntermediateFieldIndependence_2 Filter

theorem order_eq_zero_of_unit_1 {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (hC : Bou_101)
    (Q : Place_1 k F) {a : F} (ha : a ≠ 0) (h1 : a ∈ Q.R) (h2 : a⁻¹ ∈ Q.R) : Q.valuation_pow_degree_le_of_total_degree_le a = 0 := by
  rw [hC.field_algebra_condition_4 k F, Q.filtration_iff_le_valuation ha] at h1
  rw [hC.field_algebra_condition_4 k F, Q.filtration_iff_le_valuation (inv_ne_zero ha), Q.valuation_exponent_inv_3 hC.intermediate_field_polynomial_condition_holds_6 ha] at h2
  omega

theorem curve_function_field_family_compatibility {I : Type} {U : Ultrafilter I} {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀]
    [Algebra k₀ F₀] [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] [∀ i, IsCurveFunctionField k (F i)]
    {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i} (hC : Bou_101) (hL : TwoPointTestFunction U φ Φ) {Q : ∀ i, Place_1 k (F i)}
    (hF : IndependentTriple U Φ Q) (f : F₀) : ∀ᶠ i in U, (Q i).valuation_pow_degree_le_of_total_degree_le (Φ i f) = 0 := by
  by_cases hf : f = 0
  · filter_upwards [hL.hom.exists_bounded_local_ideal_expansion] with i hi
    rw [hf, hi, Place_1.valuation_eq_exp_neg_order]
  · filter_upwards [hF f, hF f⁻¹, hL.hom.exi_104 f, hL.hom.local_factor_congruence hf] with i h1 h2 h3 h4
    rw [h3] at h2
    exact order_eq_zero_of_unit_1 hC (Q i) h4 h1 h2

end w_arith.ValuedFieldExtensions_5.IntegralZeroSetBounds.FieldFilter

namespace w_arith.ValuedFieldExtensions_5.IntegralZeroSetBounds

open IntermediateFieldIndependence_2 Filter

theorem field_filter_criterion : marked_subalgebra_of_local_global_conditions := by
  intro hC h_arg_10951 h_arg_10837 I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hL
  have h_loc_14091 := h_arg_10951 I U k₀ F₀ k F φ Φ hL
  have h_mem_2392 := h_arg_10837 I U k₀ F₀ k F φ Φ hL
  choose Q hT hP huniq using h_mem_2392
  have h_loc_11950 : ∀ P f, ∀ᶠ i in U, (Q P i).valuation_pow_degree_le_of_total_degree_le (Φ i f) = P.valuation_pow_degree_le_of_total_degree_le f := fun P f => by
    filter_upwards [(h_loc_14091 (Q P)).2 P (hT P) f, hP P] with i h h'
    rw [h.2.1, h', mul_one]
  have szp_100 : ∀ Q' : ∀ i, Place_1 k (F i), IndependentTriple U Φ Q' ∨ ∃ P, ∀ᶠ i in U, Q' i = Q P i := fun Q' => by
    rcases (h_loc_14091 Q').1 with hF | ⟨P, hQ⟩
    · exact Or.inl hF
    · exact Or.inr ⟨P, huniq P Q' hQ⟩
  have : ∀ i, Nonempty (Place_1 k (F i)) := fun i => by
    have := hC.algebraic_field_condition_1 k (F i)
    infer_instance
  refine ⟨fun i P => Q P i, ⟨h_loc_11950, ?_, ?_, ?_, szp_100, ?_⟩⟩
  · intro P n f
    filter_upwards [h_loc_11950 P f, hL.hom.valuation_bound_zero_iff f] with i ho hz
    simp only [Place_1.finrank_le_sum_local_contributions, ho, hz]
  · intro P f
    filter_upwards [(h_loc_14091 (Q P)).2 P (hT P) f] with i h
    exact h.2.2
  · intro P P' eva_108
    by_contra hc
    have he : ∀ᶠ i in U, Q P i = Q P' i := by
      filter_upwards [Ultrafilter.eventually_not.mpr hc] with i hi
      exact not_not.mp hi
    apply eva_108
    apply Place_1.function_ext
    ext f
    rw [hT P f, hT P' f]
    constructor
    · intro h
      filter_upwards [h, he] with i h1 h2
      rwa [← h2]
    · intro h
      filter_upwards [h, he] with i h1 h2
      rwa [h2]
  · intro f
    refine eventually_forall_of_forall_eventually_1 U (fun i (Q' : Place_1 k (F i)) => Q'.valuation_pow_degree_le_of_total_degree_le (Φ i f) ≠ 0 → ∃ P, P.valuation_pow_degree_le_of_total_degree_le f ≠ 0 ∧ Q' = Q P i) ?_
    intro Q'
    rcases szp_100 Q' with hF | ⟨P, hQ⟩
    · filter_upwards [FieldFilter.curve_function_field_family_compatibility hC hL hF f] with i hi h
      exact absurd hi h
    · by_cases hf : P.valuation_pow_degree_le_of_total_degree_le f = 0
      · filter_upwards [h_loc_11950 P f, hQ] with i h1 h2 h3
        rw [h2, h1] at h3
        exact absurd hf h3
      · filter_upwards [hQ] with i hi _
        exact ⟨P, hf, hi⟩

end w_arith.ValuedFieldExtensions_5.IntegralZeroSetBounds

module

public import P.ChartDenPowMemSpanMinors_M19866

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.PolynomialAlgebra_1

open w_arith.number_field_valuation_condition_1 TensorProduct valuation_level_condition

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : ProjectiveChartData R K g}
  {B T : Type} [CommRing B] [Algebra B K] [CommRing T] [Algebra B T]

private theorem base_change_relation_term (β : Fin F.order → F.index_type) :
    ∏ i, (tensor_coordinate_unit F B T (β i) : T ⊗[B] witt_transform_of_linear_independent B F.coord) =
      (1 : T) ⊗ₜ[B] coordinate_estimate_map B F.coord F.origin F.order
        ⟨relation_term_combination F.coord β, monomial_mem_span_1 _ _ _⟩ := by
  have h : coordinate_estimate_map B F.coord F.origin F.order
      ⟨relation_term_combination F.coord β, monomial_mem_span_1 _ _ _⟩ =
        ∏ i, (coordinate_ratio_unit B F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin (β i) : witt_transform_of_linear_independent B F.coord) := by
    apply Subtype.ext
    simp [coordinate_estimate_map, coordinate_ratio_unit, relation_term_combination, Finset.prod_div_distrib]
  rw [h, ← Algebra.TensorProduct.includeRight_apply, map_prod]
  rfl

theorem finite_polynomial_relation : polynomial_generation_condition_2 := by
  intro complex_function_pairing h_loc_7363 R K _ _ _ g F B T _ _ _ _ _ π 𝒟 μ hlo_168 h_loc_15005 h_mem_44 A _ x h_loc_9509
  refine ⟨?_, ?_⟩
  · obtain ⟨e, he⟩ := π.exists_point A (x.comp (algebraMap B T))
    obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ :=
      h_loc_7363 B K F.index_type T A F.coord F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin x e hlo_168.2.1 he
    have h_loc_84 : 𝒟.exists_chart_for_parameter_fiber 𝒟.origin = coordinate_subalgebra T (tensor_coordinate_unit F B T) F.origin := by
      rw [h_loc_15005.2.2.2.1, h_loc_15005.2.2.2.2.2.1]
    refine ⟨e'.comp (Subalgebra.equivOfEq _ _ h_loc_84 : _ →+* _), fun w => ?_⟩
    simpa using lie_bracket_eq_zero_of_ne w
  · obtain ⟨β, hβ⟩ := π.independent A (x.comp (algebraMap B T)) h_loc_9509
    refine ⟨β, ?_⟩
    convert hβ using 1
    funext b ⟨E, j, l⟩
    exact congrArg x (complex_function_pairing R K g F B T π 𝒟 μ h_loc_15005 h_mem_44 _ _
      ((h_mem_44.1 (β b)).trans (base_change_relation_term (β b))) E j l)

end w_arith.AbelianHeights_1.PolynomialAlgebra_1

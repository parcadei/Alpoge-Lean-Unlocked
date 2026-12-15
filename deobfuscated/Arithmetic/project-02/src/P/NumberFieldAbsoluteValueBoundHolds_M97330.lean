import P.TranslatedThresholdFamily_M97857
import P.PowMulMemOfSpanMulLe_M04593

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Data_1

open Module IntermediateFieldIndependence_2 IntermediateField RingExpr IntegralZeroSetBounds Filter DynamicalSetting_1 Val
open scoped Classical NNReal

theorem number_field_absolute_value_bound_holds : height_product_condition_1 := by
  intro sp I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hl X₀ X σ hX hσ S D h_loc_8654 hD
  subst h_loc_8654
  have hg : 2 ≤ prime_matrix_condition_of_siegel_geometry k₀ F₀ := hD.prime_matrix_condition_of_siegel_geometry ▸ hD.low.1
  have definable_of_prime_presentations := sp.filtered_piece_le_homogeneous_image I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ
  have hc (ν : Fin S.g) : ∀ᶠ i in U, (D.push (X i) (φ i) (Φ i) (σ i)).one_le_valuation_of_integral_ratios ν = (D.one_le_valuation_of_integral_ratios ν).map (φ i) := by
    filter_upwards [map_derivation_bound hσ D.Q (D.G ν 2), map_derivation_bound hσ D.Q (D.G ν S.n₀), map_derivation_bound hσ D.Q fun j => D.X.D (D.G ν S.n₀ j),
      map_derivation_bound hσ D.Q (D.G ν S.n₁), map_derivation_bound hσ D.Q (D.G ν (2 * S.n₀ + S.n₁ - 1)),
      map_derivation_bound hσ D.Q (D.G ν (2 * S.n₀ + S.n₁ + 1)), hX,
      eventually_all.mpr fun j => sp.deriv I U k₀ F₀ k F φ Φ hl D.X (fun i => (X i).D) (D.G ν S.n₀ j),
      eventually_all.mpr fun a => eventually_all.mpr fun j => sp.encard_bounded_polynomial_pairs_le I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ S.s D.b
        (D.u a) hD.branch _ (Dua_100.pow_mul_mem_of_span_mul_le ((hD.cell ν).2.2 2 (elimination_indices_mem _ _).1) j)] with i h1 h2 h3 h4 h5 abv_100 h7 h_loc_9582 h_loc_102
    simp only [← h7, (X i).hD, mul_one] at h_loc_9582
    simp only [ApproximateRootTranslations.one_le_valuation_of_integral_ratios, ApproximateRootTranslations.push, OppositeUnipotentFactorization.map, h1, h2, h4, h5, abv_100, h_loc_9582, h3, h_loc_102]
    rfl
  filter_upwards [eventually_all.mpr hc, map_derivation_bound hσ D.Q' D.f, map_derivation_bound hσ D.Q₁ D.f₁, eventually_place_values_eq hσ hX D.Q, eventually_place_values_eq hσ hX D.Q',
    eventually_place_values_eq hσ hX D.Q₁, (sp.canon I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ).2.2,
    (sp.intermediate_field_differential_condition I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ S.s D.b).1, eventually_place_range_eq sp hl hσ hX hD.eq_zero_of_grid_vanishing.1,
    eventually_place_range_eq sp hl hσ hX hD.eq_zero_of_grid_vanishing.2.1, eventually_place_range_eq sp hl hσ hX hD.eq_zero_of_grid_vanishing.2.2, eventually_constant_adjoin_rank sp hl hX,
    eventually_all.mpr fun ν => hl.const.local_factor_congruence (hD.cell ν).1,
    eventually_all.mpr fun ν => (hl.const.local_factor_congruence (hD.cell ν).2.1).and
      (hl.const.det ((D.one_le_valuation_of_integral_ratios ν).E.submatrix id S.σ)),
    eventually_all.mpr fun ν => (eventually_all_finset _).mpr fun w hw => (definable_of_prime_presentations w).2 hg
      (by have := elimination_weight_bounds hD.low.2.1 hD.low.2.2.1 hw; omega) _ _ ((hD.cell ν).2.2 w hw),
    (definable_of_prime_presentations S.m).2 hg (by have := hD.low; omega) _ _ hD.basis.1, (definable_of_prime_presentations 1).2 hg one_pos _ _ hD.basis.2, hl.const.one,
    hl.const.exists_bounded_local_ideal_expansion] with i h1 h2 h3 h4 h5 abv_100 h7 h_loc_9582 h_loc_102 hlo_156 h_loc_5274 h12 h13 h_le_3817 h_lt_190 h_lt_382 h_loc_7572 h_le_5742 h_loc_4145
  have hn : (D.push (X i) (φ i) (Φ i) (σ i)).exists_exponential_counting_parameters = D.exists_exponential_counting_parameters.map (φ i) := by
    simp only [ApproximateRootTranslations.exists_exponential_counting_parameters, FiniteScaleParameters.map, funext h1]
    simp only [ApproximateRootTranslations.push, h2, h3, h4, h5, abv_100]
  refine ⟨⟨hD.low, h7.trans hD.prime_matrix_condition_of_siegel_geometry, h_loc_9582.mpr hD.branch, ⟨h_loc_102, hlo_156, h_loc_5274⟩, ?_, fun ν => ⟨h13 ν, ?_, h_lt_190 ν⟩, ⟨h_lt_382, h_loc_7572⟩,
    ?_⟩, hn⟩
  · have := hD.exists_integral_tuple_of_valuation_bound
    simp only [InvariantPairApproximation, ← h12] at this
    exact this
  · rw [h1 ν]
    exact fun h => (h_le_3817 ν).1 ((h_le_3817 ν).2.trans h)
  · rw [hn]
    exact ⟨(congrArg (·.map (φ i)) hD.unit.1).trans (Matrix.map_one _ h_loc_4145 h_le_5742),
      (congrArg (·.map (φ i)) hD.unit.2).trans (Matrix.map_one _ h_loc_4145 h_le_5742)⟩

end w_arith.ValuedFieldExtensions_5.Data_1

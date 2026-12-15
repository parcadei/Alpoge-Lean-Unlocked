import P.TranslatedThresholdFamily_M97857
import P.PowMulMemOfSpanMulLe_M04593

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Data_1

open Module IntermediateFieldIndependence_2 IntermediateField RingExpr IntegralZeroSetBounds Filter DynamicalSetting_1 Val
open scoped Classical NNReal

theorem number_field_valuation_condition_holds_3 : valuation_condition_of_normal_level_subgroup := by
  intro sp I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hl X₀ X σ hX hσ g n₀ n₁ N L z s b e hf
  obtain ⟨j, l, l', h1, h2, h3⟩ := hf.x
  have hb (w : ℕ) (hw : w ∈ homogeneous_elimination_estimate n₀ n₁) : ∀ᶠ i in U, Dua_100 (X i) w (fun j => Φ i (e w j)) ∧
      ∃ J : Fin (dim g w) → ℕ × ℕ × ℕ, (∀ j, J j ≤ (N, N, N) ∧ ((J j).1 : k) ∉ Set.range fun j => φ i (b j)) ∧
        ∀ a j, exists_eq_of_mixed_moments (X i) (fun j => Φ i (z j)) (J j) (Φ i (e w a)) = if a = j then 1 else 0 := by
    obtain ⟨h4, J, h5, abv_100⟩ := hf.basis w hw
    filter_upwards [(sp.filtered_piece_le_homogeneous_image I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ w).2 (hf.prime_matrix_condition_of_siegel_geometry ▸ hf.low.1)
      (by have := elimination_weight_bounds hf.low.2.1 hf.low.2.2 hw; omega) _ _ h4,
      eventually_all.mpr fun j => eventually_field_hom_compatibility hl.const b (J j).1, eventually_field_hom_restriction hl.const, eventually_all.mpr fun a =>
      eventually_all.mpr fun j => (sp.fiber_card_prod_le_card_fin I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ).2.1 z (J j) (e w a)] with i a1 a2 a3 le_one_sub_inv_mul
    exact ⟨a1, J, fun j => ⟨(h5 j).1, (a2 j).mpr (h5 j).2⟩, fun a j => by rw [le_one_sub_inv_mul, abv_100, a3]⟩
  filter_upwards [(eventually_all_finset _).mpr hb, (sp.canon I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ).2.2, hX,
    mixed_monomial_mul_vec hl (z j) l l', (sp.intermediate_field_differential_condition I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ s b).1,
    eventually_all.mpr fun j => hl.const.local_factor_congruence (hf.ne j), eventually_constant_adjoin_rank sp hl hX] with i a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack iterate_ack_le_higher_ack a7
  refine ⟨hf.low, a2.trans hf.prime_matrix_condition_of_siegel_geometry, ⟨j, l, l', h1, h2, by rw [a3, h3, le_one_sub_inv_mul]⟩, iterate_two_pow_le_ack.mpr hf.branch, iterate_ack_le_higher_ack, ⟨?_, hf.exists_integral_tuple_of_valuation_bound.2⟩, a1⟩
  have := hf.exists_integral_tuple_of_valuation_bound.1
  rwa [InvariantPairApproximation, ← a7] at this

end w_arith.ValuedFieldExtensions_5.Data_1

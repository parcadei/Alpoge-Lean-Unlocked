import P.NumberFieldCoordinateConditions_M92955
import P.CommuteOrBoundedCommonMultiple_M03498

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem finite_submodule_condition_holds : prime_ideal_condition_of_finite_submodule := by
  intro ⟨hC, hA⟩ h_arg_7840 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy E l hL N hP
  have hd := hL.deg N hP.1
  have hg : 2 * (prime_matrix_condition_of_siegel_geometry Ω F : ℤ) ≤ (E N).finrank_adjoin_le_card_of_galois_labels := by have := hP.2; rw [hd] at this; exact_mod_cast this
  refine ⟨by rw [commute_or_bounded_common_multiple, hd]; exact_mod_cast hC.field_algebra_condition_16 Ω F _ (by omega), fun ν U hI => ?_⟩
  have key : ∀ (b : AbsoluteValueExtensionPoint L t), ∀ a ∈ U, a ∈ galois_double_theta_translate Ω (E N) ∧
      ∀ P : Place_1 Ω F, b.1 (P.val (a * P.exists_bounded_homogeneous_reduction ^ E N P)) ≤ l N P b * ν b a := fun b a ha => by
    by_cases h0 : a = 0
    · refine ⟨h0 ▸ zero_mem _, fun P => ?_⟩
      rw [h0, zero_mul, ← map_zero (algebraMap Ω F), P.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31]
      simp
    obtain ⟨c, c0, hc⟩ := exists_nonzero_period_preimage (hI.1.1 b) ha h0
    obtain ⟨h1, h2⟩ := hL.val N hP.1 b (c⁻¹ • a) fun V hV => hI.2 b V hV _ (U.smul_mem _ ha) (by
      rw [period_pair_smul_1 (hI.1.1 b) _ ha, ← hc, map_inv₀, inv_mul_cancel₀ (by simpa using c0)])
    refine ⟨by simpa [c0] using (galois_double_theta_translate Ω (E N)).smul_mem c h1, fun P => ?_⟩
    have e : a * P.exists_bounded_homogeneous_reduction ^ E N P = algebraMap Ω F c * (c⁻¹ • a * P.exists_bounded_homogeneous_reduction ^ E N P) := by
      rw [← mul_assoc, ← Algebra.smul_def, smul_inv_smul₀ c0]
    rw [e, P.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (P.constant_regular_at_place hC.field_algebra_condition c) (place_reduction_bound hC h1 P),
      P.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31, map_mul, hc, mul_comm]
    exact mul_le_mul' (h2 P) le_rfl
  obtain ⟨b₀, -⟩ := h_arg_7840 L Ω t ht ⊤ fun _ => ValuationSubring.mem_top _
  exact ⟨fun a ha => (key b₀ a ha).1, fun b a ha => (key b a ha).2⟩

theorem intermediate_place_bound_2 : intermediate_field_valuation_bound_24 := by
  intro ⟨hC, hA⟩ h_arg_7840 h_loc_23754 h_loc_10724 h_loc_4534 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy Y ι _ _ _ _ Λ p N ν U hG hI
  obtain ⟨E, l, hL⟩ := h_loc_10724 L Ω K t x ht hx B hB F y hy
  have hD := h_loc_4534 L Ω K t x ht hx B hB F y hy E l hL
  obtain ⟨b₀, -⟩ := h_arg_7840 L Ω t ht ⊤ fun _ => ValuationSubring.mem_top _
  obtain ⟨ν', U', e1, e2, h⟩ := h_loc_23754 L Ω t ht Y F ι ν U p hI.1 fun φ hφ h0 => by
    by_contra hn
    obtain ⟨c, c0, hc⟩ := exists_nonzero_period_preimage (hI.1.1 b₀) hφ hn
    have := hI.2 b₀ ⊤ (fun _ _ => ValuationSubring.mem_top _) _ (U.smul_mem c⁻¹ hφ) (by
      rw [period_pair_smul_1 (hI.1.1 b₀) _ hφ, ← hc, map_inv₀, inv_mul_cancel₀ (by simpa using c0)])
    have := (hG ⊤ over_top _ this).1 fun i => by rw [map_smul, h0, smul_zero]
    exact hn (by simpa [c0] using this)
  have combine_arithmetic_bounds : ∀ i, sub_100 (exists_branched_fibers_and_pullback F (N i)) (ν' i) (U' i) := fun i => ⟨(h i).1, fun b V hV a ha hn => by
    obtain ⟨φ, m1, dot_product_singleton_words, rfl, ad_cube_apply_eq_ad_apply⟩ := (h i).2.2 b a ha
    exact (hG V hV.over φ (hI.2 b V hV φ m1 (ad_cube_apply_eq_ad_apply ▸ hn))).2 i dot_product_singleton_words⟩
  refine ⟨ν', U', e1, e2, fun i => ⟨combine_arithmetic_bounds i, (h i).2.1⟩, fun hP => ?_⟩
  have le : ∀ i, (finrank Ω (U' i) : ℝ) ≤ commute_or_bounded_common_multiple t y B (N i) := fun i => by
    have := hC.field_algebra_condition_18 Ω F (E (N i))
    rw [← (hD _ (hP i)).1]
    exact_mod_cast Submodule.finrank_mono ((hD _ (hP i)).2 _ _ (combine_arithmetic_bounds i)).1
  rw [e1]
  push_cast
  exact ⟨Finset.sum_le_sum fun i _ => le i, fun e i =>
    (Finset.sum_eq_sum_iff_of_le fun i _ => le i).mp e i (Finset.mem_univ i)⟩

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

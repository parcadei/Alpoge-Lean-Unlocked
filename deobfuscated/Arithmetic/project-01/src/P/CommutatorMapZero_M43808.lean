import P.LogNormLowerBound_M37230

noncomputable section
namespace w_arith.ridout_form_condition
open MvPolynomial NumberField w_arith.translated_modular_norm w_arith.F

namespace evaluation_of_height_and_degree_bounds

theorem eval_bivariate_map_zero_one {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) : eval_bivariate (map f G) 0 1 = f (eval_bivariate G 0 1) := by
  have h : (f ∘ ![(0 : R), 1]) = ![0, 1] := by funext i; fin_cases i <;> simp
  rw [eval_bivariate, eval_bivariate, eval_map, eval, coe_eval₂Hom, eval₂_comp_left, h, RingHom.comp_id]

theorem commutator_map_zero {F : Type} [Field F] [NumberField F] : lie_hom_of_commutator (0 : 𝓞 F) = 0 := by
  simp [lie_hom_of_commutator, house]

end evaluation_of_height_and_degree_bounds

open evaluation_of_height_and_degree_bounds in
theorem number_field_polynomial_reduction_of_height_data : evaluation_of_height_and_degree_bounds := by
  intro hAC h_le_13 h_loc_13804 F _ _ q G B' hq hG hsq hei_103 hB' h_loc_16179
  obtain ⟨h_arg_3677, h_arg_9348⟩ := hAC (𝓞 F) q G hG
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := RingOfIntegers.coe_injective
  have h_ne_zero_1021 : eval_bivariate (map (algebraMap (𝓞 F) F) G) 0 1 ≠ 0 := by
    rw [eval_bivariate_map_zero_one]
    exact fun h => hei_103 (hinj (h.trans (map_zero _).symm))
  obtain ⟨exists_weighted_homogeneous_monic_relation, hsep⟩ := h_le_13 F q _ (hG.map _) hsq h_ne_zero_1021
  rw [h_arg_9348] at exists_weighted_homogeneous_monic_relation hsep
  rw [Polynomial.natDegree_map_eq_of_injective hinj] at exists_weighted_homogeneous_monic_relation
  refine h_loc_13804 F q (bivariate_specialization G) B' hq exists_weighted_homogeneous_monic_relation hsep hB' fun i => ?_
  rw [h_arg_3677 i]
  split_ifs
  · exact h_loc_16179 _
  · rw [commutator_map_zero]; exact hB'

end w_arith.ridout_form_condition

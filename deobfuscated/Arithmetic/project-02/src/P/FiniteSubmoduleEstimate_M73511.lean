import P.Ground_M20203
import P.ExistsPeriodEndomorphism_M49711
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2.Local_1

open Module
open scoped NNReal Classical

theorem finite_submodule_estimate_2 : finite_submodule_hypothesis := by
  intro G hG
  constructor
  · intro L Ω F _ _ _ _ _ _ t hB X b S M hM i
    have hV := hM.toCompatibleValuationReductions
    obtain ⟨h1, h2⟩ := hG L Ω F t hB X b
    obtain ⟨hz, le⟩ := h1 _ _ (h2 S _ hV i).1
    choose up height_linear_forms_le h_loc_10644 using hV.exists_at_valuation i
    have key : ∀ f, M.v i f ≤ 1 → M.red i (X.D (up (M.red i f)) / X.D (M.z i)) = M.red i (X.D f / X.D (M.z i)) :=
      fun f hf => by
        rw [hV.witt_reduction_eq_iff ((le _).trans (height_linear_forms_le _)) ((le _).trans hf), ← sub_div, ← map_sub]
        exact (le _).trans_lt ((hV.witt_reduction_eq_iff (height_linear_forms_le _) hf).1 (h_loc_10644 _))
    have int : ∀ y, M.v i (X.D (up y) / X.D (M.z i)) ≤ 1 := fun y => (le _).trans (height_linear_forms_le y)
    let δ : Derivation L (S.K i) (S.K i) := Derivation.mk'
      { toFun := fun y => M.red i (X.D (up y) / X.D (M.z i))
        map_add' := fun y y' => by
          have := key _ (hV.valuation_add_le_one_1 (height_linear_forms_le y) (height_linear_forms_le y'))
          rwa [hV.residue_reduction_add _ _ _ (height_linear_forms_le y) (height_linear_forms_le y'), h_loc_10644, h_loc_10644, map_add, add_div,
            hV.residue_reduction_add _ _ _ (int y) (int y')] at this
        map_smul' := fun c y => by
          have := key (algebraMap L Ω c • up y) (by rw [hV.valuation_smul]; exact mul_le_one' (b.valuation_algebra_map_le_one c) (height_linear_forms_le y))
          rwa [hV.reduction_smul_1 (b.valuation_algebra_map_le_one c) (height_linear_forms_le y), h_loc_10644, Derivation.map_smul, smul_div_assoc,
            hV.reduction_smul_1 (b.valuation_algebra_map_le_one c) (int y), ← Algebra.smul_def, ← Algebra.smul_def] at this }
      fun y y' => by
        have := key _ (hV.valuation_mul_le_one_1 (height_linear_forms_le y) (height_linear_forms_le y'))
        rwa [hV.reduce_prime_pow_mul _ _ _ (height_linear_forms_le y) (height_linear_forms_le y'), h_loc_10644, h_loc_10644, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_div,
          mul_div_assoc, mul_div_assoc, hV.residue_reduction_add _ _ _ (hV.valuation_mul_le_one_1 (height_linear_forms_le y) (int y')) (hV.valuation_mul_le_one_1 (height_linear_forms_le y') (int y)),
          hV.reduce_prime_pow_mul _ _ _ (height_linear_forms_le y) (int y'), hV.reduce_prime_pow_mul _ _ _ (height_linear_forms_le y') (int y), h_loc_10644, h_loc_10644] at this
    have hx : δ (S.X i).x = 1 := by
      have := key _ (hV.frame i).1
      rwa [(hV.frame i).2, div_self hz, hV.pow_succ_le_sup] at this
    have e := G.has_100.field_algebra_condition_10 L _ (S.X i).D δ _ (S.X i).hD
    rw [hx, one_smul] at e
    intro f hf
    rw [← e, AnalyticLocalSection.cusp_norm_bounds, zpow_one]
    exact (key f hf).symm
  · intro L Ω F _ _ _ _ _ _ t hB X b S M hM i
    obtain ⟨h1, h2⟩ := hG L Ω F t hB X b
    obtain ⟨g, -, analytic_coordinates_of_denominator_ne_zero⟩ := h2 S _ hM.toCompatibleValuationReductions i
    refine ⟨fun f hf hn => ⟨analytic_coordinates_of_denominator_ne_zero f hf hn, ?_⟩, g, (h1 _ _ g).1⟩
    have le : ∀ z f, IntegralValuationPresentation b.1 (M.v i) z → M.v i f ≤ 1 → M.v i (X.D f) ≤ M.v i (X.D z) := fun z f hz hf => by
      have := ((h1 _ _ hz).2 f).trans hf
      rwa [map_div₀, div_le_one₀ (by simpa [pos_iff_ne_zero] using (h1 _ _ hz).1)] at this
    exact le_antisymm (le _ _ g hf) (le _ _ (analytic_coordinates_of_denominator_ne_zero f hf hn) g.valuation_eq_one_of_presentation.le)

end w_arith.IntermediateFieldIndependence_2.Local_1

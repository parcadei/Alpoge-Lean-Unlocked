import P.ExistsRationalShiftDiagonal_M83051

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

private theorem valuation_subring_eq_of_dvr_le {K : Type} [Field K] {R S : ValuationSubring K}
    (hR : IsDiscreteValuationRing R) (hS : S ≠ ⊤) (h : R ≤ S) : R = S := by
  have hbot : ∀ (I : Ideal R) [I.IsPrime], I = ⊥ → R.ofPrime I = ⊤ := by
    rintro I _ rfl
    exact ValuationSubring.ofPrime_bot R
  have hmax : ∀ (I : Ideal R) [I.IsPrime], I = IsLocalRing.maximalIdeal R → R.ofPrime I = R := by
    rintro I _ rfl
    exact ValuationSubring.ofPrime_top R
  have eva_108 : R.idealOfLE S h ≠ ⊥ := by
    intro h0
    apply hS
    rw [← ValuationSubring.ofPrime_idealOfLE R S h]
    exact hbot _ h0
  have hm : (R.idealOfLE S h).IsMaximal := IsPrime.to_maximal_ideal eva_108
  rw [← ValuationSubring.ofPrime_idealOfLE R S h]
  exact (hmax _ (IsLocalRing.eq_maximalIdeal hm)).symm

theorem valuation_ideal_criterion_4 : valued_extension_condition_8 := by
  intro hD hM hR k F _ _ _ _ P Q hPQ
  have hle : ¬ Q.R ≤ P.R := fun h =>
    hPQ (Place_1.function_ext (valuation_subring_eq_of_dvr_le (hD k F Q) P.ne_top h).symm)
  obtain ⟨b, h_loc_24222, h_le_4639⟩ := SetLike.not_le_iff_exists.mp hle
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := fun h => h_le_4639 (h ▸ P.R.zero_mem)
  have hPb : P.valuation_pow_degree_le_of_total_degree_le b < 0 := by
    have h1 : ¬ P.finrank_le_sum_local_contributions 0 b := fun h => h_le_4639 ((hR k F P b).mpr h)
    unfold Place_1.finrank_le_sum_local_contributions at h1
    push Not at h1
    exact h1.2
  have hQb : 0 ≤ Q.valuation_pow_degree_le_of_total_degree_le b := ((hR k F Q b).mp h_loc_24222).resolve_left analytic_polynomial_condition_of_special_linear
  refine ⟨b⁻¹, inv_ne_zero analytic_polynomial_condition_of_special_linear, ?_, ?_⟩
  · rw [P.valuation_exponent_inv_3 hM analytic_polynomial_condition_of_special_linear]
    omega
  · rw [Q.valuation_exponent_inv_3 hM analytic_polynomial_condition_of_special_linear]
    omega

end w_arith.IntermediateFieldIndependence_2

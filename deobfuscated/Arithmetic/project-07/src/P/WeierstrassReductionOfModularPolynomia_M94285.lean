module
public import P.TorsionComparisonOfCongruence_M92254
public import P.MapCurveOfCompEq_M48360
public import P.CurveConditionOfComplexEmbedding_M34536

@[expose] public section

namespace Corollaries_1

open Module

theorem weierstrass_reduction_of_modular_polynomial (h_loc_4848 : marked_residue_condition_1) (blo_104 : modular_value_eq_discriminant) :
    weierstrass_reduction_1 := by
  intro hU hF hS F _ _ W₁ W₂ p hΔ₁ h_loc_5479 hp h_loc_16619 hcong h_mem_2460 h_loc_15676
  simp only [weierstrass_curve_equivalence, not_forall] at h_mem_2460
  obtain ⟨σ, L₁, L₂, hL₁, hL₂, α, hα, hα0⟩ := h_mem_2460
  have hd : 0 < finrank ℚ F := Module.finrank_pos
  have five_le_prime_1 : 5 ≤ p := by omega
  by_cases commute_adjoin_of_commute_pow : complex_curve_condition W₁ σ
  · exact torsion_comparison_of_congruence hU hF W₁ W₂ hΔ₁ h_loc_5479 hp five_le_prime_1 hcong σ hL₁ hL₂ hα hα0 commute_adjoin_of_commute_pow
      (h_loc_15676 (curve_condition_of_complex_embedding hU hF W₁ hΔ₁ σ commute_adjoin_of_commute_pow))
  · exact curve_pair_bound_of_sharp_szpiro hU hF hS h_loc_4848 blo_104 W₁ W₂ hΔ₁ h_loc_5479 hp h_loc_16619 hcong σ hL₁ hL₂ hα hα0 commute_adjoin_of_commute_pow

end Corollaries_1

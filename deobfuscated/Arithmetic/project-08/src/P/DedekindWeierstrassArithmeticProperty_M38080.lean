module
public import P.LocalWeierstrassOfUniformityAndReducti_M94103

@[expose] public section

namespace Corollaries_1

open IsDedekindDomain NumberField

theorem dedekind_weierstrass_arithmetic_property : dedekind_weierstrass_hypothesis_3 := by
  intro h_loc_24474 h_loc_21843 F _ _ W p K hΔ hp h_le_6587 hK h_mem_2305
  by_cases h : ∃ v : HeightOneSpectrum (𝓞 F), v.valuation F (p : F) < 1 ∧ 1 < v.valuation F (jInv_1 W)
  · exact h_loc_24474 F W p K hΔ hp h_le_6587 hK h h_mem_2305
  · push Not at h
    exact h_loc_21843 F W p K hΔ hp h_le_6587 hK h h_mem_2305

end Corollaries_1

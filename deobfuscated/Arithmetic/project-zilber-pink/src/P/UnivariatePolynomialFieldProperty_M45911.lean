module
public import P.ResidueEvaluationCondition_M28601
public import P.PowModByMonicEqZeroOfVanishing_M30053

@[expose] public section

namespace w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.number_field_polynomial_criterion
open Polynomial

theorem univariate_polynomial_field_property : residue_polynomial_degree_condition := by
  intro R _ _ W f hW
  refine ⟨NilpotentMatrixIdeals.pow_mod_by_monic_eq_zero_of_vanishing hW, fun h K _ _ ϑ theta_pos_1 => ?_⟩
  rw [modByMonic_eq_zero_iff_dvd hW] at h
  obtain ⟨q, hq⟩ := h
  have h2 : aeval ϑ f ^ W.natDegree = 0 := by
    rw [← map_pow, hq, map_mul, theta_pos_1, zero_mul]
  exact pow_eq_zero_iff'.mp h2 |>.1

end w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.number_field_polynomial_criterion

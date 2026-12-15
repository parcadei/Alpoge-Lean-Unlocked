import P.PolynomialSizeBounds_M82975
import P.ExistsExponentialCountingParameters_M18120
set_option autoImplicit false

open MvPolynomial

namespace SmoothHypersurfaces_1

theorem valuation_bound_of_extension_1 : substitution_and_coefficient_derivation_laws → homogeneous_polynomial_valuation_tests := by
  intro exists_subst_hom_preserving_constant n d L _ O F hF
  refine ⟨?_, fun a b m h x u v => (h x u v).imp fun j l => ((map_mul _ _ _).trans_le (mul_le_of_le_one_right' ((O.valuation_le_one_iff b).2 m))).trans l,
    fun g a d3 m c lo lo' => multivariate_polynomial_condition_29.both O d3 hF ((exists_subst_hom_preserving_constant n L F).2.2.1 _ d hF) c g.inv_mul g.mul_inv m (fun x u v => (lo x u v).imp fun j l => ?_) fun x u v => (lo' x u v).imp fun j l => ?_⟩
  · rintro ⟨F₀, rfl, cont_diff_at_smul_fderiv_apply⟩ x u ⟨i, v⟩
    refine by_contra fun c => ?_
    have e := multivariate_polynomial_condition_29.residue_eval_of_small_pderiv O hF (fun i => ⟨x i, u i⟩) (fun j => not_le.1 fun l => c ⟨j, l⟩) i
    exact ((O.valuation_lt_one_iff ⟨x i, u i⟩).1 ((IsLocalRing.residue_eq_zero_iff _).1 (congrFun (cont_diff_at_smul_fderiv_apply _ _ _ e.1 e.2) i))).ne v
  · rwa [← (exists_subst_hom_preserving_constant n L _).2.2.2.2.2.2.2.1, (exists_subst_hom_preserving_constant n L F).2.1, g.mul_inv, (exists_subst_hom_preserving_constant n L F).1]
  · rwa [← (exists_subst_hom_preserving_constant n L F).2.2.2.2.2.2.2.1]

end SmoothHypersurfaces_1

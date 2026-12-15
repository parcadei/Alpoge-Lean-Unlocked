import P.ExistsBoundedRadicalCertificate_M02337
import P.IsIntegralOfPrimeLocalTests_M83647
set_option autoImplicit false

namespace SmoothHypersurfaces_1.centralizes_rational_vector
open Filter
theorem analytic_measure_of_contraction : EquivariantRadialContraction → ValuationIntegralityCriterion → analytic_integrability_hypothesis → analytic_function_measure_condition → radical_certificate_analytic_growth := by
  intro exists_bihomogeneous_coordinates exists_bounded_specializations inner_monomial_action cyc n S _ _ M g h a b le u
  obtain ⟨μ, hμ⟩ := exists_bounded_specializations n
  obtain ⟨fin, lim⟩ := cyc n S M
  have t := fun P => (lim P u).norm.pow 2
  have := le_of_tendsto_of_tendsto' (t g) (((tendsto_finsetSum Finset.univ fun i _ => t (h i)).const_mul a).add ((t 1).const_mul b)) fun k => by
    obtain ⟨s, p, q, v, wed_100, e⟩ := fin k u
    obtain ⟨f, pair_eq_code_of_equality, hf⟩ := IntegrableFunctions_1.isi_100 (μ := μ) (m := M.m) (m' := M.m') M.map_mem_of_mem_adjoin_1 (fun g h => ((exists_bihomogeneous_coordinates n S M).mm g h).2.1) p q v fun i j => IntegrableFunctions_1.exi_114 fun α β =>
      ⟨(hμ α β).1, by rw [inner_monomial_action n S M α β _ _ (wed_100 j) (wed_100 i), (hμ α β).2]; simp only [DFunLike.coe_fn_eq]⟩
    rw [← e] at hf
    exact IntegrableFunctions_1.prime_quotient_substitution_relations pair_eq_code_of_equality hf le
  simpa using this
end SmoothHypersurfaces_1.centralizes_rational_vector

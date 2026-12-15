import P.AnalyticLocalSection_M94713
import P.FilteredSpanBound_M78491
set_option autoImplicit false
open MvPolynomial
namespace ProjectiveVarieties_1
theorem uniform_extension_of_analytic_polynomial : polynomial_system_jacobian_and_base_change → uniform_extension_property := fun gb N E J _ _ _ G d hd => by
  obtain ⟨e, he⟩ := PolynomialIdeal_4.fil_101 (I := gen G) (S := exists_nsmul_mem_lattice_span (gen G)) (fun _ h => h) ((gb N E J G).2.1 d hd).1
  obtain ⟨l, hl⟩ := PolynomialIdeal_4.gram_form_eq_quadratic_of_sum (S := exists_nsmul_mem_lattice_span (gen G)) fun f h i => by
    obtain ⟨u, hu⟩ := h i i
    exact ⟨u + 1, by rwa [pow_succ, mul_assoc]⟩
  exact ⟨l, e, fun k hk f hf h => he k hk f (hl f fun _ => ⟨0, by simpa using h⟩) hf⟩
end ProjectiveVarieties_1

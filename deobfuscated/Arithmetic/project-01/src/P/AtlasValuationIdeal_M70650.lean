import P.BihomogeneousAtlasHypotheses_M32477
import P.FilteredSpanBound_M78914

set_option autoImplicit false
theorem ProjectiveVarieties_1.D.atlas_valuation_ideal : ProjectiveVarieties_1.D.BihomogeneousAtlasHypotheses → ProjectiveVarieties_1.D.specialization_valuation_extension_condition := fun _ N m _ _ O I => ProjectiveVarieties_1.D.uniform_lie_comparison.exists_integral_span_generators O (SmoothHypersurfaces_1.bounded_family_indices N m) (fun _ h α a =>
  Finset.mem_finsuppAntidiag.2 ⟨(Finsupp.degree_eq_sum α).symm.trans (by_contra fun q => MvPolynomial.mem_support_iff.1 a (h.coeff_eq_zero q)), Finset.subset_univ _⟩) I

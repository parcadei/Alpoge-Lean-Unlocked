import P.OrthogonalTripotentDecomposition_M32657
import P.AevalPderivPolynomialAeval_M33737
set_option autoImplicit false

theorem UniformBounds_1.ValuedFieldExtensions_2.dvd_of_locally_bounded_ratio : UniformBounds_1.valuation_comparison_principle_1 := by
  intro k K _ _ _ _ _ σ _ _ z D exists_valuation_comparison_family O h
  have := h.1
  exact (UniformBounds_1.ValuedFieldExtensions_2.exists_quartic_duplication_matrix z D exists_valuation_comparison_family.tb exists_valuation_comparison_family.dual O h.2).imp_left fun q a => (q a).imp fun u e => ⟨e.1, by rw [one_mul, pow_one]; exact e.2⟩

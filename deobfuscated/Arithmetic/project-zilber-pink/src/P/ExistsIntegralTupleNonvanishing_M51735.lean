import P.PairEqCodeOfEquality_M90806
import P.GeneratedFunctionAlgebra_M06266
import P.ExistsSmallKernelVector_M30844

theorem PolynomialMethods.J.exists_integral_tuple_nonvanishing {F : J.Sc} {S : finite_scale_index.DerivationEmbeddingInvariance} (g : GradedFractionGenerators F) (h : M.number_field_valuation_property F S) : X.number_field_valuation_property F S := fun D R s e =>
  (h D R s e).imp fun _ c => ⟨c.1, D.n, s.2.1.1.trans (J.id_le_prime_power_window g R), c.2⟩

module
public import P.IntermediateFieldHypothesis_M26425

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open AlgebraicGeometry

attribute [-instance] ProperIntegralSchemeData.witt_vector_char_zero

theorem scheme_field_criterion_1 : intermediate_field_extension_condition := by
  intro hz b
  obtain ⟨h, hpre, h_loc_1568, h_loc_18476⟩ := hz b
  refine ⟨h, ?_, h_loc_18476⟩
  rw [arithmetic_ideal_sheaf, Scheme.IdealSheafData.vanishingIdeal_ideal]
  refine (congrArg PrimeSpectrum.vanishingIdeal hpre).trans ?_
  rw [← PrimeSpectrum.zeroLocus_span]
  exact (PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical (Ideal.span {h})).trans h_loc_1568.radical

end w_arith.V.SchemeSetting_1

import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

theorem dedekind_number_field_property_16 : valuation_subring_mem_iff_finite_place_le_one := by
  intro F _ _ l a
  rw [Valuation.mem_valuationSubring_iff, NumberField.FinitePlace.mk_apply,
    NumberField.FinitePlace.norm_embedding]
  simp [NumberField.HeightOneSpectrum.adicAbv, IsDedekindDomain.HeightOneSpectrum.adicAbv,
    IsDedekindDomain.HeightOneSpectrum.adicAbvDef,
    WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal l)]

end w_arith.SmoothCurve_1

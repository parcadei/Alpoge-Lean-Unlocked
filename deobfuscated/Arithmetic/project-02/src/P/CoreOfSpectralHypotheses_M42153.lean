import P.CompactChartDensityGluing_M89898

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

theorem core_of_spectral_hypotheses (h1 : number_field_norm_condition_6) (h2 : arithmetic_height_condition_18) (h3 : number_field_absolute_value_laws) (h4 : absolute_height_condition_23) (h5 : absolute_value_extension_bound_7) (abv_100 : valuation_extension_condition_5)
    (c : IntermediateFieldIndependence_2.Bou_101) (p : AbsoluteValueExtensionLaws) (m : SpectralCoordinateHypotheses) (k : ArchimedeanFormConditions) : Core :=
  abv_100 p m k (h1 p) (h3 p k (h2 c k.eq)) (h4 p m k.matrix_condition_of_equivariant_contraction) (h5 p)

end w_arith.ValuedFieldExtensions_5.valued_extension_condition

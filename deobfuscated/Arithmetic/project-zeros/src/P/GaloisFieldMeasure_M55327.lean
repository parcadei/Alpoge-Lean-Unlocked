module

public import P.RiemannHypothesisOfLogAndResolution_M62467
public import P.DedekindZetaOfPlaceHypotheses_M13249

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1

theorem galois_field_measure : com_125.galois_field_measure_condition :=
  com_125.galois_measure_of_principle (com_125.galois_bound_of_measure_condition
    (com_125.galois_measure_condition_step (com_125.galois_measure_condition_of_log com_125.galois_log_estimate)))

theorem galois_field_measure_condition_1 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : com_125.Field.Quantitative_1.galois_field_measure_condition L :=
  com_125.Field.Quantitative_1.galois_measure_of_principle (com_125.Field.Quantitative_1.galois_bound_of_measure_condition L
    (com_125.Field.Quantitative_1.galois_measure_condition_step
      (com_125.Field.Quantitative_1.galois_measure_condition_of_log (com_125.Field.Quantitative_1.galois_log_estimate L))))

end ExtendedRiemannHypothesis_1

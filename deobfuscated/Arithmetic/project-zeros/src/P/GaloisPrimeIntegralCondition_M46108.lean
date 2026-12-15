module

public import P.FieldConditionOfGaloisMeasure_M68669
public import P.GaloisPrimeWeightIntegralCondition_M36324
public import P.GaloisFieldMeasure_M55327

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

theorem galois_prime_integral_condition (hw : com_125.Field.Quantitative_1.galois_number_field_condition_1 L) (hq : uniform_measure_condition) (hl : galois_block_weight_integral_estimate L) :
    shift_family_condition (com_125.galois_prime_weight L) :=
  galois_prime_weight_integral_condition L hw (galois_field_measure_condition_1 L) (field_condition_of_galois_measure L hq (galois_field_measure_condition_1 L)) hl

end ExtendedRiemannHypothesis_1

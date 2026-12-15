module

public import P.GaloisPrimeIntegralCondition_M46108
public import P.LogBoundOfAdmissiblePrimeWeight_M39771
public import P.GaloisEstimate_M26760
public import P.AdmissibleShiftOfExpansion_M44509

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem galois_prime_measure_integral (hw : com_125.Field.Quantitative_1.galois_number_field_condition_1 L) (hq : uniform_measure_condition)
    (hD : Nonempty (FiniteComplexExpansion (com_125.galois_prime_weight L))) : shift_family_condition (com_125.galois_prime_weight L) :=
  galois_prime_integral_condition L hw hq
    (log_bound_of_admissible_prime_weight L (galois_field_measure_condition_1 L) Sub_100.galois_estimate (admissible_shift_of_expansion (com_125.galois_prime_weight_condition L) hD))

end ExtendedRiemannHypothesis_1

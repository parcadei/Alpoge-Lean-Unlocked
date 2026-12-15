import P.ArtinHolomorphyOfPrimeMeasure_M18124
import P.GaloisPrimeMeasureIntegral_M92361
import P.DedekindZetaOfPlaceHypotheses_M13249

namespace ExtendedRiemannHypothesis_1.local_derivation_condition

theorem measure_prop_of_prime_weight_bound (h : com_125.Field.Quantitative_1.ArithmeticPlaceHypotheses) (hq : uniform_measure_condition) :
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (FiniteComplexExpansion (com_125.galois_prime_weight L)) → shift_family_condition (com_125.galois_prime_weight L) :=
  fun L _ _ _ hD => galois_prime_measure_integral L (com_125.Field.Quantitative_1.galois_field_of_place_hypotheses h L) hq hD

theorem artin_holomorphy_of_place_and_measure (h : com_125.Field.Quantitative_1.ArithmeticPlaceHypotheses) (hq : uniform_measure_condition) : artin_holomorphy :=
  ExtendedRiemannHypothesis_1.Classical.artin_holomorphy_of_prime_measure (com_125.Field.Quantitative_1.dedekind_zeta_of_place_hypotheses h) (measure_prop_of_prime_weight_bound h hq)

theorem dedekind_condition_of_place_hypotheses (h : com_125.Field.Quantitative_1.ArithmeticPlaceHypotheses) (hq : uniform_measure_condition) : dedekind_number_field_condition_16 :=
  ExtendedRiemannHypothesis_1.Classical.dedekind_condition_of_prime_measure (com_125.Field.Quantitative_1.dedekind_zeta_of_place_hypotheses h) (measure_prop_of_prime_weight_bound h hq)

theorem proved_ArtinHolomorphy_Statement (h : com_125.Field.Quantitative_1.ArithmeticPlaceHypotheses) (hq : uniform_measure_condition) : artin_holomorphy_1 :=
  ExtendedRiemannHypothesis_1.Classical.artin_condition_of_prime_measure (com_125.Field.Quantitative_1.dedekind_zeta_of_place_hypotheses h) (measure_prop_of_prime_weight_bound h hq)

end ExtendedRiemannHypothesis_1.local_derivation_condition

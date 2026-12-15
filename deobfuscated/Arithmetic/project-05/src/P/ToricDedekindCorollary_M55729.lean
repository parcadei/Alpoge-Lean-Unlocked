module
public import P.PrimeIdealBoundOfPolynomial_M71842
public import P.PolynomialPrimeConditionOfBounds_M68243
public import P.PrimePolynomialBoundSuccOfPrime_M87210
public import P.OneLePrimePolynomialBound_M81540
public import P.TowerStageMapCompatibility_M19904
public import P.ExistsIntegerOfRationalSize_M29695
public import P.PowerFreeCountConstant_M66634
public import P.EvalEqCoeffZeroOfNatDegreeEqZero_M43300
public import P.IntegerRingBoundOfPrimeWeights_M98771
public import P.SubstitutedMonomialBounds_M16959
public import P.PrimePolynomialBound_M61800
public import P.LogAbsNormNonneg_M29721
public import P.ExistsPolynomialGlCurveOfNilpotent_M03489
public import P.NumberFieldExtensionProperty_M20662
public import P.NumberFieldExtensionCriterion_M71583
public import P.NatDegreeAevalXOneLeTotalDegree_M92412
public import P.PolynomialSpecializationSpec_M70712
public import P.PolynomialPrimeResult_M64269
public import P.SqDvdPowOfDvd_M64664
public import P.ExistsPolynomialGlCurveOfNilpotent_M17049
public import P.EvalTopDifferentialForm_M78232
public import P.NumberFieldPolynomialSpec_M46976
public import P.PolynomialZeroSpec_M64570
public import P.PrimeNotDvdOfIsCoprime_M19740
public import P.SumMoebiusDivisors_M77756
public import P.GaloisEmbeddingEstimate_M00681
public import P.OneAddLogLeOfMulBound_M09466
public import P.LeScaledRootOfThreshold_M78623
public import P.SumRangeNegRpowLe_M47260
public import P.PolynomialCountAbsSubLe_M01761
public import P.IntegralMulShiftBound_M95127
public import P.FiniteSetBound_M59078
public import P.PeriodSeriesRelation_M31123
public import P.IntegralMulShiftBound_M70026
public import P.PrimeSqDvdPolynomialBound_M30259
public import P.SumResidueClassEqIndicator_M36553
public import P.LogFourLeTwo_M11856
public import P.OneLeNaturalRadical_M55813
public import P.OneLeNaturalRadical_M18567
public import P.FactorizationProdPrimes_M93306
public import P.FieldPolynomialTransfer_M77651
public import P.PolynomialRootModPrimeHolds_M12562
public import P.RootCountIsMultiplicative_M05877
public import P.PrimeConditionOfRootModPrime_M74561
public import P.PolynomialReductionConditionHolds_M04689
public import P.PrimePolynomialBoundSuccOfPrime_M17529
public import P.FiniteSumLogEstimate_M78718
public import P.NatDegreeCompAddConst_M43230
public import P.PolynomialFinsetCriterion_M19294
public import P.SeparableCompXAddConst_M40192
public import P.MulRegularizedRpowLe_M36122
public import P.FiniteIntegerSetBound_M13567
public import P.PolynomialPrimeEstimateHolds_M13850
public import P.AbsEvalLeOfCoeffBound_M88381
public import P.ValuationCoeEqIntValuation_M41871
public import P.PolynomialDegreeSpec_M64249
public import P.SieveCountBoundHolds_M35222

@[expose] public section

noncomputable section
namespace w_arith.FinitePolynomialEstimates
open Polynomial NumberField

theorem integer_ring_property : polynomial_sieve_condition :=
  integer_ring_estimate_of_weight_bounds (prime_divisor_of_reduction prime_reduction finite_integer_set_bound) (polynomial_coprime_of_prime_condition prime_polynomial_bound)
    (moebius_error_of_prime_condition polynomial_count_abs_sub_le) polynomial_count_abs_sub_le (prime_condition_of_root_mod_prime root_count_is_multiplicative polynomial_factor_mod_prime_spec polynomial_reduction_condition_holds_1 polynomial_root_mod_prime_holds)
    prime_factor_weight_estimate (finset_condition_transfer finite_set_bound_11) finite_set_bound_11

theorem integer_set_bound : prime_polynomial_condition_10 :=
  integer_count_bound_of_prime_estimates finite_sum_log_estimate nat_degree_shift_product_eq polynomial_finset_criterion polynomial_prime_result prime_polynomial_estimate_10

theorem integer_prime_property : infinite_primes_with_squarefree_values_1 :=
  prime_progression_of_mangoldt_bounds (prime_set_bound_of_polynomial_condition prime_residue_estimate_11 (prime_condition_of_root_mod_prime root_count_is_multiplicative polynomial_factor_mod_prime_spec polynomial_reduction_condition_holds_1
    polynomial_root_mod_prime_holds)) dirichlet_series_upper_estimate (prime_reduction_of_polynomial_condition (prime_condition_of_root_mod_prime root_count_is_multiplicative polynomial_factor_mod_prime_spec polynomial_reduction_condition_holds_1
    polynomial_root_mod_prime_holds)) mangoldt_progression_series_lower_bound_1 mangoldt_nonprime_series_estimate

theorem ridout_bound_of_prime_ideal_bound {n : ℕ} {δ A : ℝ} (hn : 1 ≤ n) (hF : w_arith.ridout_form_condition.prime_ideal_bound_condition_2 1 (n + 1) δ A) :
    polynomial_approximation_bound_1 n δ A :=
  log_bound_of_prime_ideal_bound number_field_polynomial_spec polynomial_zero_spec polynomial_solution_spec eval_top_differential_form polynomial_degree_spec polynomial_specialization_spec field_polynomial_transfer hn hF

theorem power_free_count_error_bound {f : ℤ[X]} (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree)
    {k : ℕ} (hk : 2 ≤ k) {A : ℝ} (hF : w_arith.ridout_form_condition.prime_ideal_bound_condition_2 1 (3 * f.natDegree + 1) (1 / 4) A) :
    ∃ C : ℝ, ∀ X : ℕ, |(polynomial_solution_count f k X : ℝ) - integer_polynomial_weight f k * X| ≤ C * (X : ℝ) ^ (1 - prime_polynomial_real_bound_1 f.natDegree A / 2) :=
  separable_sieve_of_ring_bound number_field_polynomial_spec polynomial_zero_spec polynomial_solution_spec eval_top_differential_form polynomial_degree_spec polynomial_specialization_spec field_polynomial_transfer
    prime_polynomial_condition_holds_2 integer_set_bound sieve_count_bound_holds integer_ring_property hsep hr hk hF

theorem infinite_squarefree_prime_values {f : ℤ[X]} (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree)
    (hl : avoids_prime_squares_on_units f) {A : ℝ} (hF : w_arith.ridout_form_condition.prime_ideal_bound_condition_2 1 (3 * f.natDegree + 1) (1 / 4) A) :
    {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite :=
  separable_sieve_of_prime_bound number_field_polynomial_spec polynomial_zero_spec polynomial_solution_spec eval_top_differential_form polynomial_degree_spec polynomial_specialization_spec
    field_polynomial_transfer prime_polynomial_condition_holds_2 integer_set_bound sieve_count_bound_holds integer_prime_property hsep hr hl hF

theorem exists_prime_value_density (h_arg_12415 : squarefree_value_condition) {f : ℤ[X]}
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree) {A : ℝ}
    (hF : w_arith.ridout_form_condition.prime_ideal_bound_condition_2 1 (3 * f.natDegree + 1) (1 / 4) A) :
    ∃ c : ℝ, (avoids_prime_squares_on_units f → 0 < c) ∧ Filter.Tendsto (polynomial_value_size f) Filter.atTop (nhds c) ∧
      Filter.Tendsto (fun X : ℕ => (prime_value_count f X : ℝ) * Real.log X / X) Filter.atTop (nhds c) :=
  polynomial_prime_sieve_of_density number_field_polynomial_spec polynomial_zero_spec polynomial_solution_spec eval_top_differential_form polynomial_degree_spec polynomial_specialization_spec
    field_polynomial_transfer prime_polynomial_condition_holds_2 integer_set_bound sieve_count_bound_holds
    (prime_value_density_of_sieve prime_value_condition_holds prime_input_condition_holds (prime_set_bound_of_polynomial_condition prime_residue_estimate_11
      (prime_condition_of_root_mod_prime root_count_is_multiplicative polynomial_factor_mod_prime_spec polynomial_reduction_condition_holds_1 polynomial_root_mod_prime_holds)))
    (prime_reduction_of_polynomial_condition (prime_condition_of_root_mod_prime root_count_is_multiplicative polynomial_factor_mod_prime_spec polynomial_reduction_condition_holds_1 polynomial_root_mod_prime_holds)) h_arg_12415 hsep hr hF

theorem field_bound_of_prime_ideal_bound {d n : ℕ} {δ A : ℝ} (hn : 2 ≤ n) (hδ : δ ≤ 1) (hA : 0 ≤ A)
    (hF : w_arith.ridout_form_condition.prime_ideal_bound_condition_2 d (n + 1) δ A) : number_field_estimate_at d n δ A :=
  field_bound_of_prime_ideal_bound_1 number_field_extension_criterion_12 dedekind_field_condition_holds_1 homogenization_coeff_bound_1 number_field_extension_property_20 eval_height_radical_estimate integral_fraction_criterion
    hn hδ hA hF

theorem separable_polynomial_bound_of_ridout {n : ℕ} {δ A : ℝ} (hn : 2 ≤ n) (hδ : δ ≤ 1) (hA : 0 ≤ A)
    (hF : w_arith.ridout_form_condition.prime_ideal_bound_condition_2 1 (n + 1) δ A) {g : ℤ[X]} (hg : g.natDegree = n)
    (hsep : (g.map (Int.castRingHom ℚ)).Separable) {B : ℝ} (hB : ∀ i, Real.log (max 1 |(g.coeff i : ℝ)|) ≤ B)
    {a b : ℤ} (hab : IsCoprime a b) (eva_108 : b * Corollaries_1.differential_exactness g a b ≠ 0) :
    Real.exp (-(((n : ℝ) - 1 - δ) * A * (1 + B))) * max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 1 - δ) ≤
      (AbcStatement_1.naturalRadical_1 (b * Corollaries_1.differential_exactness g a b).natAbs : ℝ) :=
  binary_form_radical_lower_bound_1 n δ A hn hδ hA (ridout_bound_of_prime_ideal_bound (by omega) hF) g hg hsep B hB a b hab eva_108

theorem prime_polynomial_implication (h : exists_nonneg_prime_ideal_bound) : exists_nonneg_polynomial_approximation_constant :=
  prime_polynomial_corollary_of_zero_estimate number_field_polynomial_spec polynomial_zero_spec polynomial_solution_spec eval_top_differential_form polynomial_degree_spec polynomial_specialization_spec
    field_polynomial_transfer h

theorem four_term_relation_of_prime_condition (h : exists_nonneg_prime_ideal_bound) : Corollaries_1.four_term_relation.prime_count_hypothesis := integral_ring_condition (prime_polynomial_implication h)

theorem toric_dedekind_corollary (h : exists_nonneg_prime_ideal_bound) : Corollaries_1.differential_exactness_dedekind_property :=
  prime_reduction_of_binary_form_radical_bound binary_form_radical_lower_bound_1 (prime_polynomial_implication h)

theorem four_term_prime_bound (h : exists_nonneg_prime_ideal_bound) : Corollaries_1.four_term_relation.local_prime_polynomial_condition :=
  polynomial_estimate_of_prime_reduction number_field_polynomial_spec polynomial_zero_spec polynomial_solution_spec eval_top_differential_form polynomial_degree_spec polynomial_specialization_spec
    field_polynomial_transfer prime_polynomial_condition_holds_2 integer_set_bound sieve_count_bound_holds integer_prime_property infinite_squarefree_values_of_constant prime_polynomial_condition_holds_3 h

theorem four_term_integer_bound (h : exists_nonneg_prime_ideal_bound) : Corollaries_1.four_term_relation.uniform_prime_polynomial_bound := by
  intro f hsep
  obtain ⟨η, hη, C, hC⟩ := combined_sieve_and_polynomial_estimate number_field_polynomial_spec polynomial_zero_spec polynomial_solution_spec eval_top_differential_form
    polynomial_degree_spec polynomial_specialization_spec field_polynomial_transfer prime_polynomial_condition_holds_2 integer_set_bound sieve_count_bound_holds integer_ring_property
    (integer_ring_bound_of_prime_weights root_count_is_multiplicative (prime_condition_of_root_mod_prime root_count_is_multiplicative polynomial_factor_mod_prime_spec polynomial_reduction_condition_holds_1 polynomial_root_mod_prime_holds) prime_factor_weight_estimate)
    polynomial_prime_estimate_holds (constant_power_free_count_of_prime_reduction prime_reduction) h f hsep
  refine ⟨η, hη, C, fun X hX => ?_⟩
  convert hC X hX using 4
  unfold Corollaries_1.four_term_relation.polynomial_prime_count
  congr 1

end w_arith.FinitePolynomialEstimates

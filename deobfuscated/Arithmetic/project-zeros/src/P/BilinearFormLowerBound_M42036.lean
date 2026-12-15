module

public import P.SmallRangeSequence_M22798
public import P.PrimeSpecializationOfUniformizer_M14906
public import P.UniformizationDistanceBound_M90437
public import P.BilinearFormLowerBound_M83736
public import P.SubgradientEstimateOfAntitone_M15734

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : com_125.Field.Quantitative_1.FlatUltrafilterModel L} {sc : RationalUltrascale} {c : ℕ} {B : ℝ}
  (R : EquivariantArithmeticFamily w sc c B)

theorem siegel_coordinate_bound {m q : ℕ} [NeZero q] {a a' : galois_weight_type L} (hc : 1 ≤ c) (nor_101 : 2 ≤ c) (ha : SublatticeShiftAndTailConditions w sc c B m a)
    (ha' : SublatticeShiftAndTailConditions w sc c B m a') (hq : SmallRangeSequence w sc m q) {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) :
    |matrix_family_bilinear_form (R.pow_100 a q X) (R.pow_100 a' q X) - galois_weight_pairing_2 m a a'| ≤ sc.e * sc.T ^ 2 := by
  apply PlaceMeasure_9.siegel_coordinate_bound R <;> assumption

theorem power_basis_different_norm_bound {m q : ℕ} [NeZero q] {a : galois_weight_type L} (hc : 1 ≤ c) (nor_101 : 2 ≤ c) (ha : SublatticeShiftAndTailConditions w sc c B m a) (hq : SmallRangeSequence w sc m q)
    {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) : isi_100 (R.pow_100 a q X) ^ 2 ≤ 2 * Fintype.card w.D * sc.T := by
  apply PlaceMeasure_9.power_basis_different_norm_bound R <;> assumption

theorem constant_radius_family_estimate {m q : ℕ} [NeZero q] {a a' : galois_weight_type L} (hc : 1 ≤ c) (nor_101 : 2 ≤ c) (ha : SublatticeShiftAndTailConditions w sc c B m a) (ha' : SublatticeShiftAndTailConditions w sc c B m a')
    (hq : SmallRangeSequence w sc m q) {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) :
    dist (R.pow_100 a q X) (R.pow_100 a' q X) ^ 2 ≤ galois_weight_pairing_1 m a a' + sc.e * sc.T ^ 2 := by
  apply PlaceMeasure_9.constant_radius_family_estimate R <;> assumption

theorem equivariant_weight_comparison {m q : ℕ} [NeZero q] {a a' : galois_weight_type L} (hc : 1 ≤ c) (nor_101 : 2 ≤ c) (ha : SublatticeShiftAndTailConditions w sc c B m a) (ha' : SublatticeShiftAndTailConditions w sc c B m a')
    (hq : SmallRangeSequence w sc m q) {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) :
    dist (R.pow_100 a q X) (R.pow_100 a' q X) ≤ √(galois_weight_pairing_1 m a a') + sc.e * sc.T ^ 2 := by
  apply PlaceMeasure_9.equivariant_weight_comparison R <;> assumption

theorem coordinate_extension_uniformization_2 {m q : ℕ} [NeZero q] {a a' : galois_weight_type L} (hc : 1 ≤ c) (ha : SublatticeShiftAndTailConditions w sc c B m a) (ha' : SublatticeShiftAndTailConditions w sc c B m a')
    (idempotent_1 : SublatticeShiftAndTailConditions w sc c B m (a + a')) (hq : SmallRangeSequence w sc m q) {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) :
    dist (R.pow_100 (a + a') q X) (R.pow_100 a q X ⊞₂ R.pow_100 a' q X) ≤ sc.e * sc.T ^ 2 := by
  apply FinitePlaceMeasure_1.coordinate_extension_uniformization_2 R <;> assumption

theorem uniformization_distance_bound {m q : ℕ} [NeZero q] {a : galois_weight_type L} {κ : ℝ≥0} (hκ : κ ≤ 1) (hc : 1 ≤ c) (ha : SublatticeShiftAndTailConditions w sc c B m a)
    (h_loc_9485 : SublatticeShiftAndTailConditions w sc c B m (κ • a)) (hq : SmallRangeSequence w sc m q) {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) :
    dist (R.pow_100 (κ • a) q X) (κ • R.pow_100 a q X) ≤ sc.e * sc.T ^ 2 := by
  apply FinitePlaceMeasure_1.uniformization_distance_bound R <;> assumption

theorem bounded_partial_sum_estimate {ν : Type} [Fintype ν] {m q : ℕ} [NeZero q] {a : ν → galois_weight_type L}
    (hν : (Fintype.card ν : ℝ) ≤ sc.T) (hc : 1 ≤ c) (ha : ∀ i, SublatticeShiftAndTailConditions w sc c B m (a i)) (hs : SublatticeShiftAndTailConditions w sc c B m (∑ i, a i))
    (shear_error_le_max : ∀ s : Finset ν, SublatticeShiftAndTailConditions w sc c B m (∑ i ∈ s, a i))
    (hq : SmallRangeSequence w sc m q) {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) :
    dist (R.pow_100 (∑ i, a i) q X) (prime_power_fiber_scaling_finset_sum Finset.univ fun i => R.pow_100 (a i) q X) ≤ sc.e * sc.T ^ 2 := by
  apply FinitePlaceMeasure_1.bounded_partial_sum_estimate R <;> assumption

theorem galois_pair_comparison {m m' q q' : ℕ} [NeZero q] [NeZero q'] {a a' : galois_weight_type L} (hc : 1 ≤ c) (ha : SublatticeShiftAndTailConditions w sc c B m a)
    (ha' : SublatticeShiftAndTailConditions w sc c B m' a') (hq : SmallRangeSequence w sc m q) (hq' : SmallRangeSequence w sc m' q') {X : characteristic_locus → mem_of_coordinate_extension w.D q}
    {X' : characteristic_locus → mem_of_coordinate_extension w.D q'} (hX : siegel_uniformization_1 X) (hX' : siegel_uniformization_1 X') :
    -(sc.e * sc.T ^ 2) ≤ matrix_family_bilinear_form (R.pow_100 a q X) (R.pow_100 a' q' X') := by
  apply AdelicIntegration_5.galois_pair_comparison R <;> assumption

theorem bilinear_form_lower_bound_1 {m q : ℕ} [NeZero q] {a : galois_weight_type L} (hc : 1 ≤ c) (ha : SublatticeShiftAndTailConditions w sc c B m a) (hq : SmallRangeSequence w sc m q)
    {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) {Δ : Type} [Fintype Δ] {Z : characteristic_locus → Δ} (int_109 : Loc Z)
    (hH : H Z ≤ sc.T ^ 2) :
    -(sc.e * sc.T ^ 2) ≤ matrix_family_bilinear_form (R.pow_100 a q X) (witt_lift_matrix_condition w.W Z) := by
  apply AdelicIntegration_5.bilinear_form_lower_bound_1 R <;> assumption

theorem power_basis_pairing_error {m q : ℕ} [NeZero q] {a : galois_weight_type L} (hc : 1 ≤ c) (nor_101 : 2 ≤ c) (ha : SublatticeShiftAndTailConditions w sc c B m a)
    (hq : SmallRangeSequence w sc m q) {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) :
    |matrix_family_bilinear_form (R.pow_100 a q X) (witt_lift_matrix_condition w.W X) - galois_weight_bound_2 m a| ≤ sc.e * sc.T ^ 2 := by
  apply ArithmeticVolume_2.power_basis_pairing_error R <;> assumption

theorem integral_bilinear_lower_bound {m q : ℕ} [NeZero q] {a : galois_weight_type L} (hc : 1 ≤ c) (ha : SublatticeShiftAndTailConditions w sc c B m a) (hq : SmallRangeSequence w sc m q)
    {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) (matrix_reindex_condition : FilteredNilpotentGenerators) (hB : isi_100 (matrix_reindex_condition.top w.W) ^ 2 ≤ sc.T ^ 2) :
    -galois_weight_bound_2 m a - sc.e * sc.T ^ 2 ≤ matrix_family_bilinear_form (R.pow_100 a q X) (matrix_reindex_condition.exi_106 w.W) := by
  apply AdelicIntegration_5.integral_bilinear_lower_bound R <;> assumption

theorem small_range_pairing_bound {m q : ℕ} [NeZero q] {a : galois_weight_type L} (hc : 1 ≤ c) (ha : SublatticeShiftAndTailConditions w sc c B m a) (hq : SmallRangeSequence w sc m q)
    {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) {Ω v : ℕ} (h_mem_1223 : q = Ω * v) (h_mem_2487 : SmallRangeSequence w sc m Ω) :
    matrix_family_bilinear_form (R.pow_100 a q X) (witt_lift_matrix_condition w.W fun o => optional_coordinate_row Ω (X o)) ≤ sc.e * sc.T ^ 2 := by
  apply ArithmeticVolume_2.small_range_pairing_bound R <;> assumption

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily

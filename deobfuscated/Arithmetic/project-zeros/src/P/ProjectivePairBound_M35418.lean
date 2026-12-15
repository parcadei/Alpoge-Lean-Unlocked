module

public import P.NormalizedFiltrationMeasureBound_M57972
public import P.SubmoduleLeOfPrimeScale_M81604
public import P.GradingOfComplementaryFiltration_M74278
public import P.WeightedFiltrationTransfer_M34042
import P.CardOnePointTriple_M93192
import P.WeightedFiberEstimate_M65763

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100 weighted_atlas_transform Matrix
variable {K : Type} [Field K] {M : Fin_101.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [Algebra (ZMod p) K] [IsAlgClosed K]

theorem CompatibleProjectiveFiltrations.projective_pair_bound {L : OnePoint K → BoundedLieFiltration M} (hL : CompatibleProjectiveFiltrations p L) (ha : one_point_filtration_condition p L)
    (j : ℕ) : ∃ S : SpecialLinearAction M, (∀ y, filtration_family_condition L y → ∀ a, S.UniformTestBounds (y.step a)) ∧
      ∀ s, dist (((p : ℝ≥0) ^ j)⁻¹ • S.exists_compatible_valuation_family (exists_intermediate_field_with_indep_generators p s)) (L (exists_intermediate_field_with_indep_generators p s)) ≤ 3 / 2 * √M.paired_integrals_eq_diagonal / p ^ j :=
  PrimeMass_1.projective_pair_bound p hL ha j

private theorem filtration_fiber_condition {L : OnePoint K → BoundedLieFiltration M} (hL : CompatibleProjectiveFiltrations p L) (ha : one_point_filtration_condition p L) :
    PrimeMass_1.FiltrationFiberCondition p L {y | filtration_family_condition L y} := by
  refine PrimeMass_1.FiltrationFiberCondition.tensor_growth_of_eventual_estimates fun ε hε => ?_
  have lim : Tendsto (fun j : ℕ => (3 / 2 * √M.paired_integrals_eq_diagonal / p ^ j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))
  obtain ⟨j, hj⟩ := (lim.eventually (eventually_le_nhds hε)).exists
  obtain ⟨S, der_100, mab_100⟩ := CompatibleProjectiveFiltrations.projective_pair_bound p hL ha j
  have exists_compatible_valuation_family : PrimeMass_1.FiltrationFiberCondition p S.exists_compatible_valuation_family {y | filtration_family_condition L y} := ⟨fun C y hy ω w hw s =>
    S.weighted_filtration_transfer p C y (fun v wed_100 => der_100 _ (hy v wed_100)) ω w hw s, fun y hy _ _ ne =>
    have h := (exists_intermediate_field_with_indep_generators p).injective.ne ne
    (S.valuation_family_comparison h).weighted_condition_iff_elimination.1 fun a => S.truncated_valuation_family_comparison (der_100 y hy a) h⟩
  exact (exists_compatible_valuation_family.filtration_fiber_inv_pow_smul j).approx fun s => (mab_100 s).trans hj

theorem projective_filtration_weight_bound (hM : M.paired_integrals_eq_diagonal = 1) {L : OnePoint K → BoundedLieFiltration M} (hL : CompatibleProjectiveFiltrations p L)
    (C : Finset (OnePoint (ZMod p))) (y : OnePoint K → BoundedLieFiltration M) (hy : ∀ v ∈ C, filtration_family_condition L (y (exists_intermediate_field_with_indep_generators p v)))
    (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (exists_intermediate_field_with_indep_generators p v) = ω v)
    (s : OnePoint (ZMod p)) :
    finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) (fun v => w v • L v ⊞₂ y v) (exists_intermediate_field_with_indep_generators p s) =
      projective_weight_sum_2 C ω • L (exists_intermediate_field_with_indep_generators p (weighted_point_map C ω s)) ⊞₂ finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) y (exists_intermediate_field_with_indep_generators p s) := by
  refine (PrimeMass_1.FiltrationFiberCondition.tensor_growth_of_eventual_estimates (Y := {y | filtration_family_condition L y}) fun ε hε => ?_).fibre C y hy ω w hw s
  obtain ⟨M', φ, hφ, L', hL', ha', mab_100, local_derivation_defect_le⟩ := CompatibleProjectiveFiltrations.normalized_filtration_measure_bound p hM hL hε
  refine PrimeMass_1.WeightedFiberEstimate.measure_preserving_map_bound (φ := φ) (hφ := hφ) <|
    ((filtration_fiber_condition p hL' ha').mono ?_).approx mab_100
  rintro _ ⟨y, hy, rfl⟩; exact local_derivation_defect_le y hy

end Ari_102.PrimeLocalAnalysis

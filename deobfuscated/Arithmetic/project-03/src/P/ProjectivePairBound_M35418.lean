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
variable {K : Type} [Field K] {M : Fin_101.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

theorem CompatibleProjectiveFiltrations.projective_pair_bound {L : OnePoint K → BoundedLieFiltration M} (hL : CompatibleProjectiveFiltrations p L) (ha : one_point_filtration_condition p L) (j : ℕ) :
    ∃ S : SpecialLinearAction M, (∀ y, filtration_family_condition L y → ∀ a, S.UniformTestBounds (y.step a)) ∧
      ∀ s, dist (((p : ℝ≥0) ^ j)⁻¹ • S.exists_compatible_valuation_family (exists_intermediate_field_with_indep_generators p s)) (L (exists_intermediate_field_with_indep_generators p s)) ≤ 3 / 2 * √M.paired_integrals_eq_diagonal / p ^ j :=
  PrimeMass_1.projective_pair_bound p hL ha j

private theorem uniform_tests_fiber_condition (S : SpecialLinearAction M) : PrimeMass_1.FiltrationFiberCondition p S.exists_compatible_valuation_family {y | ∀ a, S.UniformTestBounds (y.step a)} :=
  ⟨S.weighted_filtration_transfer p, fun _ hy _ _ ne => have ne' := (exists_intermediate_field_with_indep_generators p).injective.ne ne
    (S.valuation_family_comparison ne').weighted_condition_iff_elimination.1 fun a => S.truncated_valuation_family_comparison (hy a) ne'⟩

private theorem filtration_fiber_condition {L : OnePoint K → BoundedLieFiltration M} (hL : CompatibleProjectiveFiltrations p L) (ha : one_point_filtration_condition p L) :
    PrimeMass_1.FiltrationFiberCondition p L {y | filtration_family_condition L y} := by
  refine .tensor_growth_of_eventual_estimates fun ε hε => ?_
  have one_lt : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have lim := (tendsto_pow_atTop_atTop_of_one_lt one_lt).const_div_atTop (3 / 2 * √M.paired_integrals_eq_diagonal)
  obtain ⟨j, hj⟩ := (lim.eventually_le_const hε).exists
  obtain ⟨S, der_100, mab_100⟩ := hL.projective_pair_bound p ha j
  exact (((uniform_tests_fiber_condition p S).mono der_100).filtration_fiber_inv_pow_smul j).approx fun s => (mab_100 s).trans hj

private theorem filtration_family_fiber_condition (hM : M.paired_integrals_eq_diagonal = 1) {L : OnePoint K → BoundedLieFiltration M} (hL : CompatibleProjectiveFiltrations p L) :
    PrimeMass_1.FiltrationFiberCondition p L {y | filtration_family_condition L y} := by
  refine .tensor_growth_of_eventual_estimates fun ε hε => ?_
  obtain ⟨M', φ, hφ, L', hL', ha, mab_100, local_derivation_defect_le⟩ := hL.normalized_filtration_measure_bound p hM hε
  have h_loc_6623 : PrimeMass_1.FiltrationFiberCondition p L' (Fin_101.map_mem_cone_of_maps_generators φ hφ '' {y | filtration_family_condition L y}) :=
    (filtration_fiber_condition p hL' ha).mono (Set.forall_mem_image.2 local_derivation_defect_le)
  exact (h_loc_6623.approx (L := fun v => Fin_101.map_mem_cone_of_maps_generators φ hφ (L v)) mab_100).measure_preserving_map_bound

theorem projective_filtration_weight_bound (hM : M.paired_integrals_eq_diagonal = 1) {L : OnePoint K → BoundedLieFiltration M} (hL : CompatibleProjectiveFiltrations p L) (C : Finset (OnePoint (ZMod p)))
    (y : OnePoint K → BoundedLieFiltration M) (hy : ∀ v ∈ C, filtration_family_condition L (y (exists_intermediate_field_with_indep_generators p v))) (ω : OnePoint (ZMod p) → ℝ≥0)
    (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (exists_intermediate_field_with_indep_generators p v) = ω v) (s : OnePoint (ZMod p)) :
    finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) (fun v => w v • L v ⊞₂ y v) (exists_intermediate_field_with_indep_generators p s) =
      projective_weight_sum_2 C ω • L (exists_intermediate_field_with_indep_generators p (weighted_point_map C ω s)) ⊞₂ finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) y (exists_intermediate_field_with_indep_generators p s) :=
  (filtration_family_fiber_condition p hM hL).fibre C y hy ω w hw s
end Ari_102.PrimeLocalAnalysis

module

public import P.KappaBoundOfLogGap_M68131
public import P.ExistsIncompatibleOperator_M59450
public import P.IsSemisimpleAdOfCommuting_M62512
public import P.SmallRangeSequence_M63347
public import P.NormalizedMomentSumBound_M22662
public import P.SiegelFamilyUniformBound_M38226
public import P.FinitePolynomialSystemEstimate_M61676
public import P.InfinitePlaceWeightComparison_M75410
public import P.WeightedSequenceRelations_M40987
public import P.PadicComplexValuation_M68977
public import P.Value_M32970
public import P.Core_M71132

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition

def ResidueDerivationData.exists_uniform_growth_constants {R : UltrafilterScale} (S : ResidueDerivationData R) (hn : 0 < R.n) {a b c : ℕ → ℕ}
    (h : ∀ i, 0 < a i ∧ a i ≤ b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i)) (hc : R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations c)) :
    ValuedEquivariantCone R a b c :=
  have hac : ∀ i, 0 < a i ∧ a i ≤ c i := fun i => ⟨(h i).1, (h i).2.2.1 ▸ Nat.le_add_right _ _⟩
  { toEquivariantCone := S.valuation_estimate_of_local_coordinates
    valuation_bound_of_log_gap := S.valuation_bound_of_log_gap hn
    good := S.lie_word_functional_of_index_bounds hn
    weighted_sub_le := S.is_semisimple_ad_of_commuting
    S := S.rel_101
    score_le_add_dist_infty := S.relation_witness_lipschitz
    configuration_distance := S.configuration_distance
    sequence_pair_value := S.sequence_pair_value a c
    relation_of_depth_zero_mul_pow := S.relation_of_depth_zero_mul_pow
    vanishes_of_depth_zero := S.vanishes_of_depth_zero
    log_distance_eq_depth_mul := S.log_distance_eq_depth_mul hac hc
    abs_weighted_diff_le_dist_mul_dist := S.abs_weighted_diff_le_dist_mul_dist
    UniformBounds_1 := S.exists_eventual_simultaneous_approximation h hc
    κ₁ := S.κ₁
    kappa_bound_of_log_gap := S.kappa_bound_of_log_gap hn }

end Ari_102.number_field_zeta_condition

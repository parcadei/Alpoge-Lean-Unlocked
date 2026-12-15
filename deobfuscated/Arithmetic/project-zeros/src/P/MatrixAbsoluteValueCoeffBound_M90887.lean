module

public import P.WeightedChartCondition_M85788
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.DerivationEmbeddingInvariance_M21443
public import P.ExistsRootReflectionMatrix_M22305
public import P.ExistsValuationComparisonFamily_M93186

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 ExtendedRiemannHypothesis_1.PrimeReduction_3
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

private theorem matrix_absolute_value_coeff_bound {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
    {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (ok : AffineRelationSystem p (recursive_weight_bound U) lam) (ι : ℕ ↪ ℕ) (h : configuration_permutation_subgroup) {a : weighted_polynomial_submodule_of_lattice_pairs p m} (ha : matrix_absolute_value_condition_1 a)
    {j : ℕ} (hj : j ≤ m + 1) :
    h • S.blo_106 (recursive_weight_bound U) lam ι (homogeneous_gluing_base_change a j) = S.G (recursive_weight_bound U) (m + 1) j (prime_power_lift_condition_reindex h (exists_valuation_comparison_family ι a)) := by
  rw [S.submodule_constructions_eq_of_fg (homogeneous_base_change_fg a j), S.gluing_component_eq_comparison ok.pf ha hj, (S.equivariant_filtration_of_le ok.pf hj).eqv h _ (uniformization_of_residue_condition ha)]

theorem prime_bound_holds_3 : prime_residue_condition_19 := by
  intro p _ _ W _ D S U lam m _ _ ok ι h a a' j ha ha' hj wed_100
  rw [matrix_absolute_value_coeff_bound S ok ι h ha hj, wed_100]
  exact ((one_smul _ _).symm.trans (matrix_absolute_value_coeff_bound S ok ι 1 ha' hj)).symm

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound

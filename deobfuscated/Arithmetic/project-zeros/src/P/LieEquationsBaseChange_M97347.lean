module

public import P.WeightedChartCondition_M85788
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.DerivationEmbeddingInvariance_M21443
public import P.ExistsRootReflectionMatrix_M22305
public import P.CompareLocalMeasureProfiles_M75316
public import P.DisjointAverageNormDistBounds_M28661
public import P.AevalPreservesCongruence_M00706

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 ExtendedRiemannHypothesis_1.PrimeReduction_3
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

namespace weighted_chart_condition
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {U : Set ℝ}
  {lam : ℝ≥0}

theorem affine_relation_coordinate_bound (ok : AffineRelationSystem p (recursive_weight_bound U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (i : ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    S.blo_106 (recursive_weight_bound U) lam ι (homogeneous_gluing_base_change (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p m) k) = S.G (recursive_weight_bound U) (m + 1) k (exists_valuation_comparison_family ι (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p m)) := by
  rw [S.submodule_constructions_eq_of_fg (homogeneous_base_change_fg _ k), S.gluing_component_eq_comparison ok.pf weighted_integer_admissible hk]

theorem lie_equations_base_change (ok : AffineRelationSystem p (recursive_weight_bound U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (i : ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    PrimeLocalAnalysis.supported_on_variables {signed_matrix_term p m ι i} (S.blo_106 (recursive_weight_bound U) lam ι (homogeneous_gluing_base_change (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p m) k)) := by
  rw [affine_relation_coordinate_bound S ok ι i hk]
  exact ((S.equivariant_filtration_of_le ok.pf hk).eqv.exists_base_coordinates_of_galois_stable_line lie_equations_uniformization).supported_on_of_depends_on (depends_on_of_index_mem (Finset.mem_singleton_self _))

end weighted_chart_condition

theorem weighted_chart_criterion : weighted_chart_condition := by
  intro p _ _ W _ D S U lam m _ _ ok ι i k hk
  refine ⟨weighted_chart_condition.lie_equations_base_change S ok ι i hk, ?_⟩
  rw [map_aeval_eq_zero_of_ker_le, ← gluing_at_succ]
  exact weighted_chart_condition.lie_equations_base_change S ok ι i le_rfl

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound

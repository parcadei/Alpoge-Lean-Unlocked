import P.SmoothTransitionChainRule_M87777
import P.CompactChartDensityGluing_M21712
import P.IntegralFactorOfCommutingTransform_M78307

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.E.BlockNormalForm
open Ari_102 Ari_102.DenseRationalPlaceSystem MetricCone

theorem group_factorization_commutes_with_action {T : Closed_1} {Γ : Type} [Group Γ] (a : T.AdmissibleSubobjectAction Γ) (g : Γ) (φ : ℝ) {S : T.Sub Unit}
    (hS : S ∈ T.C Unit) : T.exists_group_factorization φ (a.app g S) = a.app g (T.exists_group_factorization φ S) := by
  unfold Closed_1.exists_group_factorization
  rw [a.sup g _ hS _ (T.iterate_mem_ratio_closure _ _ Closed_1.origin_mem_unit_cone_1), a.scaled_power_eq_sup]

theorem subspace_pair_weight_invariant (A : DenseRationalPlaceSystem) (ℓ : Nat.Primes) (g : configuration_permutation_subgroup prime_measure_index) (φ : ℝ) (U U' : A.M.Sub Unit) :
    FinitePrimeBounds_1.subspace_pair_weight ℓ φ (exists_bounded_metric_extension A g U) (exists_bounded_metric_extension A g U') = FinitePrimeBounds_1.subspace_pair_weight ℓ φ U U' := by
  have hU : A.disjoint_average_norm_dist_bounds ℓ U ∈ (A.pl ℓ).T.C Unit := (A.prime_congruence_1 ℓ U).1.1
  have hU' : A.disjoint_average_norm_dist_bounds ℓ U' ∈ (A.pl ℓ).T.C Unit := (A.prime_congruence_1 ℓ U').1.1
  have hW : (A.pl ℓ).T.exists_group_factorization φ (A.disjoint_average_norm_dist_bounds ℓ U') ∈ (A.pl ℓ).T.C Unit := by
    unfold Closed_1.exists_group_factorization
    exact ((A.pl ℓ).T.C Unit).sup_mem hU' ((A.pl ℓ).T.iterate_mem_ratio_closure _ _ Closed_1.origin_mem_unit_cone_1)
  unfold FinitePrimeBounds_1.subspace_pair_weight exists_bounded_metric_extension
  rw [← A.finite_set_identity_at_prime ℓ g Unit U, ← A.finite_set_identity_at_prime ℓ g Unit U', group_factorization_commutes_with_action (A.exists_universal_polynomial_system ℓ) g φ hU',
    (A.exists_universal_polynomial_system ℓ).rel g _ hU _ hW]

theorem prime_measure_estimate : prime_measure_bound_condition_1 := by
  intro A g m φ U U'
  unfold ArithmeticHypotheses.subobject_comparison_value
  exact Finset.sum_congr rfl fun ℓ _ => by rw [subspace_pair_weight_invariant]

end w_arith.E.BlockNormalForm

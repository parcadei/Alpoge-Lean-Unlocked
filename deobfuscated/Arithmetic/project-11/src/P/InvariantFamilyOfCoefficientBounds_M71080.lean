import P.PrimeLipschitzCriteria_M12104
import P.CompactChartDensityGluing_M21712
import P.Bounded_M58991
import P.IntegralFactorOfCommutingTransform_M78307

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.PrimeCounting_1
open Ari_102 Ari_102.DenseRationalPlaceSystem MetricCone

section h_arg_4545
variable {T : Closed_1} {Γ : Type} [Group Γ] (a : T.AdmissibleSubobjectAction Γ) (g : Γ)

private theorem relative_weight_invariant {S n : T.Sub Unit} (hS : S ∈ T.C Unit) (hn : n ∈ T.C Unit) :
    T.relative_subobject_weight (a.app g S) (a.app g n) = T.relative_subobject_weight S n := by
  unfold Closed_1.relative_subobject_weight Closed_1.exists_common_coordinate_indexing
  congr 1
  funext φ
  simp only [int_102.Sub.pow_unit_1]
  have hp := T.iterate_mem_ratio_closure (-φ) _ hS
  have hi := (T.C Unit).inf_mem hn hp
  rw [← a.exists_uniform_valuation_bound_of_is_algebraic g (-φ) S hS, ← a.log_quadratic_bound g hn hp, a.rel g _ hi _ hS, a.rel g _ hS _ hi]

private theorem action_finset_sup_mem {α : Type} (s : Finset α) (f : α → T.Sub Unit)
    (hf : ∀ i, f i ∈ T.C Unit) :
    s.sup (fun i => a.app g (f i)) = a.app g (s.sup f) ∧ s.sup f ∈ T.C Unit := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨(a.box_parametrization_bot g).symm, T.bot_mem' Unit⟩
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ih.1, a.sup g _ (hf i) _ ih.2]
    exact ⟨rfl, (T.C Unit).sup_mem (hf i) ih.2⟩

private theorem group_factorization_equivariant (φ : ℝ) {S : T.Sub Unit} (hS : S ∈ T.C Unit) :
    T.exists_group_factorization φ (a.app g S) = a.app g (T.exists_group_factorization φ S) := by
  unfold Closed_1.exists_group_factorization
  rw [a.sup g _ hS _ (T.iterate_mem_ratio_closure _ _ Closed_1.origin_mem_unit_cone_1), a.scaled_power_eq_sup]

end h_arg_4545

private theorem invariant_family_of_coefficient_bounds (A : DenseRationalPlaceSystem) (q : Nat.Primes) (S : A.M.Sub Unit) :
    A.disjoint_average_norm_dist_bounds q S ∈ (A.pl q).T.C Unit :=
  (A.prime_congruence_1 q S).1.1

private theorem local_subspace_mass_permute (A : DenseRationalPlaceSystem) (q : Nat.Primes) (g : configuration_permutation_subgroup prime_measure_index) (n : A.X q)
    (S : A.M.Sub Unit) : A.local_subspace_mass q (permute_subspace A g S) (g • n) = A.local_subspace_mass q S n := by
  unfold DenseRationalPlaceSystem.local_subspace_mass permute_subspace
  rw [← A.finite_set_identity_at_prime q g Unit S]
  exact relative_weight_invariant (A.exists_universal_polynomial_system q) g (invariant_family_of_coefficient_bounds A q S) ((A.pl q).T.matrix_card_le Unit n.pt.2)

private theorem gradient_estimate_invariant (A : DenseRationalPlaceSystem) (q : Nat.Primes) (g : configuration_permutation_subgroup prime_measure_index) (y z : A.M.F) :
    A.homogeneous_gradient_estimate q (A.toNormalizedMeasureAction.aeval_preserves_congruence g y) (A.toNormalizedMeasureAction.aeval_preserves_congruence g z) = A.homogeneous_gradient_estimate q y z := by
  unfold DenseRationalPlaceSystem.homogeneous_gradient_estimate
  congr 1
  funext c
  refine congrArg ENNReal.toReal (iInf_congr fun s => ?_)
  rw [← A.toNormalizedMeasureAction.action_map_add]
  simp only [NormalizedMeasureAction.action_step, ← map_inf, ← A.finite_set_identity_at_prime q g Unit]
  have h := action_finset_sup_mem (A.exists_universal_polynomial_system q) g s (fun a => A.disjoint_average_norm_dist_bounds q (y.step a ⊓ z.step (c - a)))
    fun _ => invariant_family_of_coefficient_bounds A q _
  rw [h.1, (A.exists_universal_polynomial_system q).rel g _ (invariant_family_of_coefficient_bounds A q _) _ h.2]

theorem finite_prime_bound_6 : prime_lattice_height_condition := by
  intro A d q g n
  refine ⟨local_subspace_mass_permute A q g n, fun S hS => ?_, fun y hy => ?_, gradient_estimate_invariant A q g⟩
  · rw [masked_submodule_weight, masked_submodule_weight, local_subspace_mass_permute, permute_subspace, d.act g S hS]
  · rw [prime_fiber_weight, prime_fiber_weight, d.degree_invariant_of_weight_parity g hy, (A.action_equivariant_and_weight_invariant q g y y n).2]

private theorem subspace_pair_weight_permute (A : DenseRationalPlaceSystem) (ℓ : Nat.Primes) (g : configuration_permutation_subgroup prime_measure_index) (φ : ℝ)
    (U U' : A.M.Sub Unit) :
    FinitePrimeBounds_1.subspace_pair_weight ℓ φ (permute_subspace A g U) (permute_subspace A g U') =
      FinitePrimeBounds_1.subspace_pair_weight ℓ φ U U' := by
  have hU' := invariant_family_of_coefficient_bounds A ℓ U'
  have hW : (A.pl ℓ).T.exists_group_factorization φ (A.disjoint_average_norm_dist_bounds ℓ U') ∈ (A.pl ℓ).T.C Unit :=
    ((A.pl ℓ).T.C Unit).sup_mem hU' ((A.pl ℓ).T.iterate_mem_ratio_closure _ _ Closed_1.origin_mem_unit_cone_1)
  unfold FinitePrimeBounds_1.subspace_pair_weight permute_subspace
  rw [← A.finite_set_identity_at_prime ℓ g Unit U, ← A.finite_set_identity_at_prime ℓ g Unit U', group_factorization_equivariant (A.exists_universal_polynomial_system ℓ) g φ hU',
    (A.exists_universal_polynomial_system ℓ).rel g _ (invariant_family_of_coefficient_bounds A ℓ U) _ hW]

theorem finite_prime_property : prime_period_derivation_condition := fun A g m φ U U' =>
  Finset.sum_congr rfl fun ℓ _ => by rw [subspace_pair_weight_permute]

end ExplicitBounds_1.PrimeCounting_1

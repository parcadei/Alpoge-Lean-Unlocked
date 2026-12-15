import P.AdjointGeneratingTriple_M27980
import P.CompactChartDensityGluing_M21712
import P.Bounded_M58991

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.E.BlockNormalForm
open Ari_102 Ari_102.DenseRationalPlaceSystem MetricCone

section h_arg_4545
variable {T : Closed_1} {Γ : Type} [Group Γ] (a : T.AdmissibleSubobjectAction Γ) (g : Γ)

theorem relative_weight_action_invariant {S n : T.Sub Unit} (hS : S ∈ T.C Unit) (hn : n ∈ T.C Unit) :
    T.relative_subobject_weight (a.app g S) (a.app g n) = T.relative_subobject_weight S n := by
  unfold Closed_1.relative_subobject_weight
  congr 1
  funext φ
  simp only [int_102.Sub.pow_unit_1]
  have hp : T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S ∈ T.C Unit := T.iterate_mem_ratio_closure _ _ hS
  have hi : n ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S ∈ T.C Unit := (T.C Unit).inf_mem hn hp
  rw [← a.exists_uniform_valuation_bound_of_is_algebraic g (-φ) S hS, ← a.log_quadratic_bound g hn hp]
  unfold Closed_1.exists_common_coordinate_indexing
  rw [a.rel g _ hi _ hS, a.rel g _ hS _ hi]

theorem finset_sup_action_and_mem {α : Type} (s : Finset α) (f : α → T.Sub Unit) (hf : ∀ i, f i ∈ T.C Unit) :
    s.sup (fun i => a.app g (f i)) = a.app g (s.sup f) ∧ s.sup f ∈ T.C Unit := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty]
    exact ⟨(a.box_parametrization_bot g).symm, T.bot_mem' Unit⟩
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ih.1, a.sup g _ (hf i) _ ih.2]
    exact ⟨rfl, (T.C Unit).sup_mem (hf i) ih.2⟩

end h_arg_4545

theorem local_average_mem (A : DenseRationalPlaceSystem) (q : Nat.Primes) (S : A.M.Sub Unit) : A.disjoint_average_norm_dist_bounds q S ∈ (A.pl q).T.C Unit :=
  (A.prime_congruence_1 q S).1.1

theorem local_subspace_mass_smul_1 (A : DenseRationalPlaceSystem) (q : Nat.Primes) (g : configuration_permutation_subgroup prime_measure_index) (n : A.X q) (S : A.M.Sub Unit) :
    A.local_subspace_mass q (exists_bounded_metric_extension A g S) (g • n) = A.local_subspace_mass q S n := by
  unfold DenseRationalPlaceSystem.local_subspace_mass exists_bounded_metric_extension
  rw [← A.finite_set_identity_at_prime q g Unit S]
  exact relative_weight_action_invariant (A.exists_universal_polynomial_system q) g (local_average_mem A q S) ((A.pl q).T.matrix_card_le Unit n.pt.2)

theorem gradient_estimate_action_invariant (A : DenseRationalPlaceSystem) (q : Nat.Primes) (g : configuration_permutation_subgroup prime_measure_index) (y z : A.M.F) :
    A.homogeneous_gradient_estimate q (A.toNormalizedMeasureAction.aeval_preserves_congruence g y) (A.toNormalizedMeasureAction.aeval_preserves_congruence g z) = A.homogeneous_gradient_estimate q y z := by
  unfold DenseRationalPlaceSystem.homogeneous_gradient_estimate
  congr 1
  funext c
  refine congrArg ENNReal.toReal (iInf_congr fun s => ?_)
  rw [← A.toNormalizedMeasureAction.action_map_add]
  simp only [NormalizedMeasureAction.action_step, ← map_inf, ← A.finite_set_identity_at_prime q g Unit]
  have h := finset_sup_action_and_mem (A.exists_universal_polynomial_system q) g s (fun a => A.disjoint_average_norm_dist_bounds q (y.step a ⊓ z.step (c - a))) fun a =>
      local_average_mem A q _
  rw [h.1, (A.exists_universal_polynomial_system q).rel g _ (local_average_mem A q _) _ h.2]

theorem adjoint_membership_and_neg_eigenvalue : adjoint_mem_and_neg_eigenvalue := by
  intro A d q g n
  refine ⟨fun S => local_subspace_mass_smul_1 A q g n S, fun S hS => ?_, fun y hy => ?_, fun y z =>
      gradient_estimate_action_invariant A q g y z⟩
  · unfold projective_residue_value
    rw [local_subspace_mass_smul_1, exists_bounded_metric_extension, d.act g S hS]
  · unfold prime_local_weight_1
    rw [d.degree_invariant_of_weight_parity g hy, (A.action_equivariant_and_weight_invariant q g y y n).2]

end w_arith.E.BlockNormalForm

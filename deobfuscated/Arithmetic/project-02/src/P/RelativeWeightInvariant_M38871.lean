import P.PrimeNormCondition_M71003

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

private theorem relative_weight_invariant {T : Closed_1} {Γ : Type} [Group Γ] (a : T.AdmissibleSubobjectAction Γ) (g : Γ) {S n : T.Sub Unit}
    (hS : S ∈ T.C Unit) (hn : n ∈ T.C Unit) : T.relative_subobject_weight (a.app g S) (a.app g n) = T.relative_subobject_weight S n := by
  unfold Closed_1.relative_subobject_weight
  congr 1
  funext φ
  have hX : n ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S ∈ T.C Unit := (T.C Unit).inf_mem hn (T.iterate_mem_ratio_closure _ _ hS)
  simp only [int_102.Sub.pow_unit_1]
  rw [← a.exists_uniform_valuation_bound_of_is_algebraic g _ S hS, ← a.log_quadratic_bound g hn (T.iterate_mem_ratio_closure _ _ hS)]
  unfold Closed_1.exists_common_coordinate_indexing
  rw [a.rel g _ hX S hS, a.rel g S hS _ hX]

private theorem local_subspace_mass_smul (A : MaskedCoefficientBounds) (q : Nat.Primes) (g : configuration_permutation_subgroup) (T : A.M.Sub Unit) (n : A.X q) :
    A.B.local_subspace_mass q (A.exists_bounded_metric_extension g T) (g • n) = A.B.local_subspace_mass q T n := by
  unfold PrimeLocalModels.local_subspace_mass
  rw [← A.B.finite_set_identity_at_prime q g Unit T]
  exact relative_weight_invariant (A.B.exists_universal_polynomial_system q) g (A.B.prime_congruence_1 q T).1.1 ((A.exi_101 q).T.matrix_card_le _ n.pt.2)

theorem prime_distribution_condition_holds : prime_distribution_condition := by
  intro A q g n
  refine ⟨fun T hT => ?_, fun y hy => ?_⟩
  · rw [MaskedCoefficientBounds.projective_residue_value, MaskedCoefficientBounds.projective_residue_value, A.rank_invariant_under_extension g hT, local_subspace_mass_smul]
  · rw [MaskedCoefficientBounds.prime_local_weight_1, MaskedCoefficientBounds.prime_local_weight_1]
    change A.D (A.toNormalizedMeasureAction.aeval_preserves_congruence g y) - Real.log q * (A.exi_101 q).b (A.toNormalizedMeasureAction.aeval_preserves_congruence g y) (g • n) = _
    rw [A.degree_invariant_of_weight_parity g hy, (A.action_equivariant_and_weight_invariant q g y y n).2]

end w_arith.AllDegreesForm_1.EquivariantRadialContraction

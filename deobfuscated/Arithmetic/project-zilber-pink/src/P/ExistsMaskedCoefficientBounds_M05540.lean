module
public import P.WeightedFiberEstimate_M51880
public import P.NumberFieldScalarExtension_M03944
public import P.ExistsExtensionWithDegree_M67163
public import P.PrimeIdealApproximationSpec_M39593
public import P.AdmissibleActionComparison_M54801

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NumberField
namespace com_125.Field
open Ari_102

theorem exists_masked_coefficient_bounds (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (A : DenseRationalPlaceSystem) (deg : SubspaceDegree A)
    (exists_bihomogeneous_coordinates : deg.UniformBoxBounds 2000) (exact : prime_component_map_sup A) (frob : dense_rational_place_system_condition A) (input : galois_compatibility) :
    ∃ h : MaskedCoefficientBounds L, h.A = A ∧ HEq h.deg deg := by
  classical
  obtain ⟨E, hA, exists_weighted_homogeneous_monic_relation⟩ := Ext.exists_extension_with_degree L A deg exists_bihomogeneous_coordinates exact frob input
  refine ⟨{ toExt := E
            eval_sum_elim_eq_algebra_map_mul := E.valuation_prime_model
            res := E.valuation_graded_system
            residue_specialization_of_le := ?_
            exists_universal_polynomial_system := fun p => (E.padic_prime_witness p).a
            average_equivariant := ?_
            admissible_action_comparison := ?_
            galois_compatibility_3 := ?_
            lift_eq_sum_outer_products := fun P s hs {_ _} _ _ t S => E.local_lifting_le_matrix_error P s hs t S }, hA, exists_weighted_homogeneous_monic_relation⟩
  · intro p κ _ _ S
    exact E.subspace_independent_of_decidable_eq p.1.ι _ _ S
  · intro p g κ _ S
    exact E.adic_lifting_estimate p (E.padic_prime_witness p).prime_ideal_data (E.padic_prime_witness p).ε (E.padic_prime_witness p).hε (E.padic_prime_witness p).congruent_one_pow (E.padic_prime_witness p).hε0
      (E.padic_prime_witness p).hu (E.padic_prime_witness p).hu' (E.padic_prime_witness p).hcard (E.padic_prime_witness p).a (E.padic_prime_witness p).ha g S
  · intro p g κ κ' _ _ t S hS
    exact RelativeMeasureTransfer.admissible_action_comparison (E.padic_prime_witness p).prime_ideal_data (E.A.exists_universal_polynomial_system p.1.P) (E.padic_prime_witness p).a (E.padic_prime_witness p).ha g t S hS
  · intro p U hU U' hU'
    exact E.adic_projection_estimate p (E.padic_prime_witness p).prime_ideal_data (E.padic_prime_witness p).ε (E.padic_prime_witness p).hε (E.padic_prime_witness p).congruent_one_pow (E.padic_prime_witness p).hε0
      (E.padic_prime_witness p).hu (E.padic_prime_witness p).hu' (E.padic_prime_witness p).hcard U U' hU hU'

end com_125.Field

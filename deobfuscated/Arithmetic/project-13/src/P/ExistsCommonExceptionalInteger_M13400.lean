import P.FiniteArithmeticCondition_M13222

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets Ari_102.weighted_atlas_transform

namespace finite_arithmetic_condition
variable {A : MaskedCoefficientBounds} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F}

theorem exists_common_exceptional_integer (C : A.FixedPairDecomposition k R H N z) {s : A.Pol_101} (hs : ∀ v, s ≠ N v) : C.E.uniform_polynomial_criterion ((s : A.F), 1) := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
  have e : C.E.polynomial_expression_bound_map_of_monomials v ((s : A.F), 1) = (s : A.F) - (N v : A.F) := by
    simp [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, C.E.cast v, C.exists_factorial_unit_threshold_of_std v, cast_int_matrix, PrimeResidues_4.prime_ideal_extension_step, sub_eq_add_neg]
  rw [e, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))

theorem fin (C : A.FixedPairDecomposition k R H N z) {s : A.Pol_101} (hs : ∀ v, s ≠ N v) : A.type_a_weight_parity_condition (C.exi_113 s) := by
  have hp := exists_common_exceptional_integer C hs
  rw [MaskedCoefficientBounds.FixedPairDecomposition.exi_113, ← C.E.fiber_value_eq_of_criterion hp]
  refine ⟨(C.E.finite_range_level_models.image (·.exi_113 ((s : A.F), 1))).subset
    (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [weighted_atlas_transform.Data_1.binary_monomial_pushforward, C.E.fiber_eq_map_binary_monomial_1 _ hp.1]
  exact int_102.GeneratedSublattice.map _ (C.E.generated_polynomial_filtrations (fun v => (C.E.fin v).2) _ _).1

theorem integral_filtration_double_weight (C : A.FixedPairDecomposition k R H N z) {s : A.Pol_101} (hs : ∀ v, s ≠ N v) :
    weighted_atlas_transform.is_bounded_integral_filtration (C.exi_113 s) (k * R) := by
  have hp := exists_common_exceptional_integer C hs
  have hR : C.E.arithmetic_compatibility_of_three_comparisons = k * R := by simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, C.range]
  rw [MaskedCoefficientBounds.FixedPairDecomposition.exi_113, ← C.E.fiber_value_eq_of_criterion hp, ← hR]
  exact C.E.integral_filtration_at_infty hp.1

end finite_arithmetic_condition

theorem finite_arithmetic_condition_holds : finite_arithmetic_condition := fun _ _ _ _ _ _ C _ hs =>
    ⟨finite_arithmetic_condition.fin C hs, finite_arithmetic_condition.integral_filtration_double_weight C hs⟩

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures

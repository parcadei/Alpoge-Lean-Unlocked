import P.PrimeConditionOverNumberFields_M35333

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets Ari_102.weighted_atlas_transform

def finite_arithmetic_condition : Prop :=
  ∀ (A : MaskedCoefficientBounds) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.FixedPairDecomposition k R H N z) (s : A.Pol_101),
      (∀ v, s ≠ N v) →
    A.type_a_weight_parity_condition (C.exi_113 s) ∧ weighted_atlas_transform.is_bounded_integral_filtration (C.exi_113 s) (k * R)

def finite_place_set_condition : Prop :=
  ∀ (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k) (p : A.F × A.F), E.uniform_polynomial_criterion p →
    A.D (E.exi_113 p) = -∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), A.finrank_adjoin_le_card_of_galois_labels ((E.map_111 (j + 1)).map (binary_monomial_row p (j + 1)))

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures

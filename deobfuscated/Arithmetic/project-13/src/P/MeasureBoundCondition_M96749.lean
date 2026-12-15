import P.ExistsFiniteFiberOffExceptionalSet_M60383

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

def measure_bound_condition : Prop :=
  ∀ (A : MaskedCoefficientBounds) (y z : A.M.F) (R : ℕ), 1 ≤ R → A.type_a_weight_parity_condition y → A.type_a_weight_parity_condition z → weighted_atlas_transform.is_bounded_integral_filtration y R → weighted_atlas_transform.is_bounded_integral_filtration z R →
    prime_weight_threshold_condition (fun ℓ => A.B.homogeneous_gradient_estimate ℓ y z) (A.D y + A.D z - A.D (y ⊞₂ z) + 2000 * R * Real.log (2 * R)) ∧
    A.rooted_direction_relation (fun P => dist (A.map_105 P (y ⊞₂ z)) (A.map_105 P y ⊞₂ A.map_105 P z) ^ 2)
        (fun ℓ => 8 * R * A.B.homogeneous_gradient_estimate ℓ y z) ∧
    A.rooted_direction_relation (fun P => matrix_family_bilinear_form (A.map_105 P y) (A.map_105 P z) - matrix_family_bilinear_form y z) (fun ℓ => 4 * R * A.B.homogeneous_gradient_estimate ℓ y z)

def local_meet_comparison : Prop :=
  ∀ (A : MaskedCoefficientBounds) (U U' : A.M.Sub Unit), A.GeneratedSublattice U → A.GeneratedSublattice U' →
    prime_weight_threshold_condition (fun ℓ => A.B.prime_local_discrepancy ℓ U U') (4 - A.finrank_adjoin_le_card_of_galois_labels U - A.finrank_adjoin_le_card_of_galois_labels U') ∧
    A.finrank_adjoin_le_card_of_galois_labels U + A.finrank_adjoin_le_card_of_galois_labels U' - 4 ≤ A.finrank_adjoin_le_card_of_galois_labels (U ⊔ U') ∧ A.finrank_adjoin_le_card_of_galois_labels U + A.finrank_adjoin_le_card_of_galois_labels U' - 4 ≤ A.finrank_adjoin_le_card_of_galois_labels (U ⊓ U') ∧
    A.rooted_direction_relation (fun P => Con_101.is_term_conditional_prod (A.dist_le_of_rare_residue_error P (U ⊔ U')) (A.dist_le_of_rare_residue_error P U ⊔ A.dist_le_of_rare_residue_error P U'))
        (fun ℓ => A.B.prime_local_discrepancy ℓ U U') ∧
    A.rooted_direction_relation (fun P => Con_101.is_term_conditional_prod (A.dist_le_of_rare_residue_error P (U ⊓ U')) (A.dist_le_of_rare_residue_error P U ⊓ A.dist_le_of_rare_residue_error P U'))
        (fun ℓ => A.B.prime_local_discrepancy ℓ U U')

def number_field_norm_bound_1 : Prop :=
  ∀ (A : MaskedCoefficientBounds) (y : A.M.F) (R : ℕ) (l : ℤ), A.type_a_weight_parity_condition y → weighted_atlas_transform.is_bounded_integral_filtration y R → -A.finrank_adjoin_le_card_of_galois_labels (y.step l) ≤ A.D y

def bounded_coordinate_comparison : Prop :=
  ∀ (A : MaskedCoefficientBounds) (y : A.A₀.M.F) (R : ℕ), A.A₀.type_a_weight_parity_condition y → weighted_atlas_transform.is_bounded_integral_filtration y R → A.ProbabilityAction R (A.d₀.D y) (A.B.extend_derivation_fraction_field y)

end w_arith.AllDegreesForm_1.EquivariantRadialContraction

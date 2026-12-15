import P.MeasureBoundCondition_M96749

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.Box
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

def nonnegative_height_bound : Prop :=
  ∀ (A : MaskedCoefficientBounds) (U U' : A.M.Sub Unit), A.GeneratedSublattice U → A.GeneratedSublattice U' →
    A.rooted_direction_relation (fun P => Con_101.is_term_conditional_prod (A.dist_le_of_rare_residue_error P (U ⊔ U')) (A.dist_le_of_rare_residue_error P U ⊔ A.dist_le_of_rare_residue_error P U')) (fun ℓ => A.B.prime_local_discrepancy ℓ U U') ∧
    A.rooted_direction_relation (fun P => Con_101.is_term_conditional_prod (A.dist_le_of_rare_residue_error P (U ⊓ U')) (A.dist_le_of_rare_residue_error P U ⊓ A.dist_le_of_rare_residue_error P U')) (fun ℓ => A.B.prime_local_discrepancy ℓ U U')

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.Box

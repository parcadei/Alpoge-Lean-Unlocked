module
public import P.JacobianSystem_M69832

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.PolynomialRelations_11
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33 w_arith.number_field_valuation_condition_1 Fintype
open scoped Nat

variable {g M : ℕ}
def relative_polynomial_of_index (g M : ℕ) : Option (Der_100 g M ⊕ Frame g M ⊕ (Fin g → Der_100 g M)) → relative_polynomial g :=
  fun o => algebraMap (polynomial_index_space_1 g) (relative_polynomial g)
    (o.elim (algebraMap ℂ (polynomial_index_space_1 g) (residue_character_component M)) (Sum.elim (theta_constant M) (Sum.elim (frame_index M) (rank_index_polynomial M))))

def frame_index_weight_1 (g M : ℕ) : Option (Der_100 g M ⊕ Frame g M ⊕ (Fin g → Der_100 g M)) → ℕ :=
  fun o => o.elim 0 (Sum.elim (fun _ => 1) (Sum.elim (fun _ => matrix_size_bound_3 g) fun _ => g + 2))

abbrev relative_level_subalgebra (g M : ℕ) : Subalgebra ℚ (relative_polynomial g) := Algebra.adjoin ℚ (Set.range (relative_polynomial_of_index g M))

abbrev level_subfield (g M : ℕ) : Subfield (relative_polynomial g) := Subfield.closure (Set.range (relative_polynomial_of_index g M))

end w_arith.AbelianHeights_1.PolynomialRelations_11

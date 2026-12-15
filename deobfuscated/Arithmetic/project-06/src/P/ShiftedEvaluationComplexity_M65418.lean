module

public import P.ExistsPolynomialLiftWithSupport_M32581

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.aeval_zero_of_universal_vanishing
variable {ι : Type} {l analytic_growth_bound_of_local_estimates : ℕ}

lemma shifted_evaluation_complexity (sh : Fin l → ι) (u : modular_matrix_space l → ι) :
    Mie_100 (1000 * (2 ^ l + 2 ^ l) * (l + 1 + 1) * (l + 1 + 1) ^ 2) fun x p => x (u (p + fun i => x (sh i))) := by
  have bounded_height_family_estimate := coordinate_dependence_card_bound (ι := ι ⊕ modular_matrix_space l) (σ := l + 1) (J := modular_matrix_space l) (K1 := Fin l) (K2 := Unit)
    (by simp [pow_succ]; omega) (fun p i => (depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inl (sh i))).map (p i + ·))
    (fun p _ => depends_on_one_coordinate.exists_complex_lattice_realization (.inr p)) fun p _ => depends_on_one_coordinate.exists_complex_lattice_realization (.inl (u p))
  refine bounded_height_family_estimate.mono (by simp) fun x => indicator_congr ?_
  simp only [funext_iff, forall_const]
  rfl

lemma indicator_constraint_complexity (h_loc_6176 : Fin analytic_growth_bound_of_local_estimates → ι) (c : Fin analytic_growth_bound_of_local_estimates → F) :
    Mie_100 (5 * analytic_growth_bound_of_local_estimates + 1) fun x (_ : Unit) => algebraic_independent_of_adjoin_eq_top ((fun i => x (h_loc_6176 i)) = c) := by
  have cmp := PolynomialEliminationData.h_arg_4220.carry_predicate_weight_bound analytic_growth_bound_of_local_estimates (ι := ι ⊕ Unit) (a := fun x i => x (.inl (h_loc_6176 i)) - c i) (b := fun _ => 0)
    (fun i => (depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inl (h_loc_6176 i))).map (· - c i)) (fun _ => depends_on_one_coordinate.const _) (depends_on_one_coordinate.const 1) (depends_on_one_coordinate.exists_complex_lattice_realization (.inr ()))
  refine joint_weight_filtration_congr cmp fun x => indicator_congr ?_
  have zero : integral_field_realization_norm_of_coords (0 : Fin analytic_growth_bound_of_local_estimates → F) = 0 := by simp [binary_encoding_eq_sum]
  have gate : integral_field_realization_norm_of_coords (fun i => x (.inl (h_loc_6176 i)) - c i) = integral_field_realization_norm_of_coords (0 : Fin analytic_growth_bound_of_local_estimates → F) ↔ (fun i => x (.inl (h_loc_6176 i))) = c := by
    simp only [binary_encoding_injective.eq_iff, funext_iff, Pi.zero_apply, sub_eq_zero]
  rw [gate, zero]
  simp [funext_iff, eq_indicator_iff_1, Unique.forall_iff]

end
end Ari_102.PolynomialEliminationData

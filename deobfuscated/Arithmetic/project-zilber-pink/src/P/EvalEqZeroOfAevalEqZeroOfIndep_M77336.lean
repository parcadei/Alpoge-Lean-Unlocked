import P.ZeroFreePolydiscIffRingBifiltration_M29731
import P.ExistsQuarticDuplicationMatrix_M53412
import P.FieldRangeLeOfRatiosGenerate_M08990

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list
open RankedValueSpace

instance : E.EtaleLiftingProperty := ⟨PolynomialSpecialization_13.exists_etale_factorization⟩
theorem bounded_aeval_of_common_denominator : polynomial_integrality_principle := fun _ _ _ _ _ _ _ _ _ c h _ a m => E.bounded_aeval_of_common_denominator c h a m
theorem ex : uni_109 := fun _ _ _ _ _ => E.ex
theorem eval_eq_zero_of_aeval_eq_zero_of_indep : bounded_presentation_embedding := fun _ _ _ _ _ _ _ _ _ => E.eval_eq_zero_of_aeval_eq_zero_of_indep
theorem exi_112 : mv_polynomial_integrality_condition_1 := fun _ _ _ _ => E.exi_112
def RingExtensionWithParameters.exists_invariant_of_bounded_degree {p m : ℕ} {W V : Type} [CommRing W] [CommRing V] (U : RingExtensionWithParameters p W m) (π : U.S →+* V) (c : comm_ring_condition p V) (h : ring_hom_condition_1 p π) : RingExtensionWithParameters p W m where
  S := V
  j := π.comp U.j
  t i := π (U.t i)
  pad := c
  exists_unique_adic_variable_lift := MvPolynomial.comp_eval₂Hom U.j U.t π ▸ E.SplitInvariantFrame.comp U.exists_unique_adic_variable_lift h
theorem finite_list_principle : analytic_polynomial_family_condition_2 := fun _ _ _ _ U w => ⟨E.is_noetherian_ring w U.pad U.exists_unique_adic_variable_lift, E.inv_product_pos_and_le_inv_mul_pow w U.exists_unique_adic_variable_lift, fun _ => E.field_range_le_of_ratios_generate w U.pad U.exists_unique_adic_variable_lift,
  fun f d => E.exi_145 w U.pad U.exists_unique_adic_variable_lift f fun z a => d z a trivial,
  fun h => let ⟨_, _, π, a, b, c⟩ := E.exists_column_choice_for_det_product U.pad.1 h; ⟨U.exists_invariant_of_bounded_degree π a b, π, ⟨rfl, fun _ => rfl⟩, c⟩, E.exists_orthogonal_idempotents_with_prime_spans w U.pad U.exists_unique_adic_variable_lift⟩

end finite_scale_index.period_coordinate_list

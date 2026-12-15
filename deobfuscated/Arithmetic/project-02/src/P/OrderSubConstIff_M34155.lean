import P.CommuteOrBoundedCommonMultiple_M03498
import P.NumberFieldCoordinateConditions_M92955

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace valuation_of_polynomial_relations

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F] (hC : Bou_101)

def residue_pairing_2 (E : CartierDivisor Ω F) (Z : Finset (Place_1 Ω F)) : galois_double_theta_translate Ω E →ₗ[Ω] Z → Ω where
  toFun a P := P.1.val ((a : F) * P.1.exists_bounded_homogeneous_reduction ^ E P.1)
  map_add' a b := funext fun P => by
    simp only [Submodule.coe_add, add_mul, Pi.add_apply]
    exact P.1.has_value_at_add hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (place_reduction_bound hC a.2 P.1)
      (place_reduction_bound hC b.2 P.1)
  map_smul' c a := funext fun P => by
    simp only [Submodule.coe_smul, Algebra.smul_def, mul_assoc, RingHom.id_apply, Pi.smul_apply]
    rw [P.1.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (P.1.constant_regular_at_place hC.field_algebra_condition c)
      (place_reduction_bound hC a.2 P.1), P.1.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31]
    simp

include hC in
theorem valuation_exponent_mul_uniformizer_pow (P : Place_1 Ω F) {a : F} (ha : a ≠ 0) (n : ℤ) :
    P.valuation_pow_degree_le_of_total_degree_le (a * P.exists_bounded_homogeneous_reduction ^ n) = P.valuation_pow_degree_le_of_total_degree_le a + n := by
  rw [hC.intermediate_field_polynomial_condition_holds_6 Ω F P a _ ha (zpow_ne_zero n (P.homogeneous_reduction_ne_zero hC.algebraic_extension_condition_3)),
    P.valuation_exponent_zpow_1 hC.intermediate_field_polynomial_condition_holds_6 (P.homogeneous_reduction_ne_zero hC.algebraic_extension_condition_3), P.rec_101 hC.algebraic_extension_condition_3, mul_one]

include hC in
theorem order_sub_const_iff (P : Place_1 Ω F) (a : F) (n : ℤ) :
    P.finrank_le_sum_local_contributions 1 (a * P.exists_bounded_homogeneous_reduction ^ n) ↔ P.finrank_le_sum_local_contributions (-(n - 1)) a := by
  by_cases ha : a = 0
  · simp [ha, Place_1.finrank_le_sum_local_contributions]
  have h0 : a * P.exists_bounded_homogeneous_reduction ^ n ≠ 0 :=
    mul_ne_zero ha (zpow_ne_zero n (P.homogeneous_reduction_ne_zero hC.algebraic_extension_condition_3))
  rw [P.filtration_iff_le_valuation h0, P.filtration_iff_le_valuation ha, valuation_exponent_mul_uniformizer_pow hC P ha]
  omega

omit [IsCurveFunctionField Ω F] in
theorem sum_single_divisor_apply (Z : Finset (Place_1 Ω F)) (Q : Place_1 Ω F) :
    (∑ P ∈ Z, Finsupp.single P 1 : CartierDivisor Ω F) Q = if Q ∈ Z then 1 else 0 := by
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

end valuation_of_polynomial_relations

theorem valuation_of_polynomial_relations : valued_intermediate_field_reduction := by
  intro hB Ω F _ _ _ _ E Z
  have hC := hB.1
  have := hC.field_algebra_condition_18 Ω F E
  obtain ⟨ev, exi_115⟩ := LinearMap.exists_extend (valuation_of_polynomial_relations.residue_pairing_2 hC E Z)
  have com_102 : ∀ a ∈ galois_double_theta_translate Ω E, ∀ P : Z, ev a P = P.1.val (a * P.1.exists_bounded_homogeneous_reduction ^ E P) :=
    fun a ha P => by
    have := congrArg (fun g => g ⟨a, ha⟩ P) exi_115
    simpa [valuation_of_polynomial_relations.residue_pairing_2] using this
  set D : CartierDivisor Ω F := ∑ P ∈ Z, Finsupp.single P 1 with hD
  have exists_weighted_homogeneous_monic_relation : (E - D).finrank_adjoin_le_card_of_galois_labels = E.finrank_adjoin_le_card_of_galois_labels - Z.card := by rw [CartierDivisor.total_degree_aeval_le_of_affine_1, hD, degree_sum_single_eq_card]
  have exists_det_difference_representation : galois_double_theta_translate Ω E ⊓ LinearMap.ker ev = galois_double_theta_translate Ω (E - D) := by
    ext a
    constructor
    · rintro ⟨h_mem_2379, hk⟩
      have hk : ev a = 0 := hk
      have h_mem_2379 : a ∈ galois_double_theta_translate Ω E := h_mem_2379
      rw [hC.algebraic_extension_condition_1 Ω F] at h_mem_2379 ⊢
      intro Q
      rw [Finsupp.sub_apply, hD, valuation_of_polynomial_relations.sum_single_divisor_apply]
      by_cases hQ : Q ∈ Z
      · rw [if_pos hQ, ← valuation_of_polynomial_relations.order_sub_const_iff hC]
        have h0 : Q.val (a * Q.exists_bounded_homogeneous_reduction ^ E Q) = 0 := by
          have := congrFun hk ⟨Q, hQ⟩
          rwa [com_102 a ((hC.algebraic_extension_condition_1 Ω F E a).mpr h_mem_2379)] at this
        have := Q.sub_residue_mem_next hC.field_extension_condition_31 (place_reduction_bound hC ((hC.algebraic_extension_condition_1 Ω F E a).mpr h_mem_2379) Q)
        rwa [h0, map_zero, sub_zero] at this
      · rw [if_neg hQ, sub_zero]
        exact h_mem_2379 Q
    · intro ha
      have h_mem_2379 : a ∈ galois_double_theta_translate Ω E := by
        rw [hC.algebraic_extension_condition_1 Ω F] at ha ⊢
        intro Q
        refine Q.place_order_antitone ?_ (ha Q)
        rw [Finsupp.sub_apply, hD, valuation_of_polynomial_relations.sum_single_divisor_apply]
        split_ifs <;> omega
      refine ⟨h_mem_2379, ?_⟩
      show ev a = 0
      funext P
      rw [com_102 a h_mem_2379 P, Pi.zero_apply]
      apply P.1.transfer_of_surjective_reindexing hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31
      rw [map_zero, sub_zero, valuation_of_polynomial_relations.order_sub_const_iff hC]
      have := (hC.algebraic_extension_condition_1 Ω F _ a).mp ha P.1
      rwa [Finsupp.sub_apply, hD, valuation_of_polynomial_relations.sum_single_divisor_apply, if_pos P.2] at this
  refine ⟨ev, com_102, exists_det_difference_representation, fun h => ?_, exists_weighted_homogeneous_monic_relation⟩
  have := hC.field_algebra_condition_18 Ω F (E - D)
  have hE := hC.field_algebra_condition_16 Ω F E (by omega)
  have hle_121 := hC.field_algebra_condition_16 Ω F (E - D) (by omega)
  have hrn := LinearMap.finrank_range_add_finrank_ker (ev.domRestrict (galois_double_theta_translate Ω E))
  rw [LinearMap.range_domRestrict] at hrn
  have hk : Module.finrank Ω (LinearMap.ker (ev.domRestrict (galois_double_theta_translate Ω E))) =
      Module.finrank Ω (galois_double_theta_translate Ω (E - D)) := by
    rw [← Submodule.finrank_map_subtype_eq, ← exists_det_difference_representation, ← Submodule.map_comap_subtype]
    rfl
  rw [hk] at hrn
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  omega

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

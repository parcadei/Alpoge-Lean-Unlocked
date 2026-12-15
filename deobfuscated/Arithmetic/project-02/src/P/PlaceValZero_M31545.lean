import P.CommuteOrBoundedCommonMultiple_M03498
import P.NumberFieldCoordinateConditions_M92955

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace valuation_restriction_condition_holds_1

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F]

theorem place_val_zero (hL : Bou_101) (P : Place_1 Ω F) : P.val (0 : F) = 0 := by
  simpa using P.constant_mem_and_eval hL.intermediate_field_polynomial_condition_holds_6 hL.to_add_valuation_1 hL.field_algebra_condition hL.field_extension_condition_31 (0 : Ω)

theorem local_bound_of_inverse_bound (hL : Bou_101) (P : Place_1 Ω F) (b : Valuation Ω ℝ≥0) {a : F}
    (ha : a ≠ 0) (h : ¬P.finrank_le_sum_local_contributions 0 a⁻¹) : P.finrank_le_sum_local_contributions 0 a ∧ b (P.val a) ≤ 1 := by
  have hi : a⁻¹ ≠ 0 := inv_ne_zero ha
  rw [P.filtration_iff_le_valuation hi, P.valuation_exponent_inv_3 hL.intermediate_field_polynomial_condition_holds_6 ha] at h
  have h1 : P.finrank_le_sum_local_contributions 1 a := (P.filtration_iff_le_valuation ha).2 (by omega)
  have wed_100 : P.val a = 0 :=
    P.transfer_of_surjective_reindexing hL.intermediate_field_polynomial_condition_holds_6 hL.to_add_valuation_1 hL.field_algebra_condition hL.field_extension_condition_31 (c := 0) (by simpa using h1)
  exact ⟨P.place_order_antitone (by norm_num) h1, by simp [wed_100]⟩

def ring (hL : Bou_101) (P : Place_1 Ω F) (b : Valuation Ω ℝ≥0) : ValuationSubring F where
  carrier := {a | P.finrank_le_sum_local_contributions 0 a ∧ b (P.val a) ≤ 1}
  zero_mem' := ⟨P.local_contribution_bound_zero 0, by simp [place_val_zero hL P]⟩
  one_mem' := by
    refine ⟨by simpa using P.constant_regular_at_place hL.field_algebra_condition (1 : Ω), ?_⟩
    have := P.constant_mem_and_eval hL.intermediate_field_polynomial_condition_holds_6 hL.to_add_valuation_1 hL.field_algebra_condition hL.field_extension_condition_31 (1 : Ω)
    rw [map_one] at this
    simp [this]
  add_mem' := by
    rintro a c ⟨ha, ha'⟩ ⟨hc, hc'⟩
    refine ⟨hL.to_add_valuation_1 Ω F P 0 a c ha hc, ?_⟩
    rw [P.has_value_at_add hL.intermediate_field_polynomial_condition_holds_6 hL.to_add_valuation_1 hL.field_algebra_condition hL.field_extension_condition_31 ha hc]
    exact (b.map_add _ _).trans (max_le ha' hc')
  mul_mem' := by
    rintro a c ⟨ha, ha'⟩ ⟨hc, hc'⟩
    refine ⟨by simpa using P.place_bound_const_mul hL.intermediate_field_polynomial_condition_holds_6 ha hc, ?_⟩
    rw [P.residue_congr_mul hL.intermediate_field_polynomial_condition_holds_6 hL.to_add_valuation_1 hL.field_algebra_condition hL.field_extension_condition_31 ha hc, map_mul]
    exact mul_le_one' ha' hc'
  neg_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨P.local_bound_neg hL.intermediate_field_polynomial_condition_holds_6 ha, ?_⟩
    have wed_100 : P.val (-a) = -P.val a := by
      apply P.transfer_of_surjective_reindexing hL.intermediate_field_polynomial_condition_holds_6 hL.to_add_valuation_1 hL.field_algebra_condition hL.field_extension_condition_31
      have h := P.local_bound_neg hL.intermediate_field_polynomial_condition_holds_6 (P.sub_residue_mem_next hL.field_extension_condition_31 ha)
      convert h using 1
      rw [map_neg]; ring
    rw [wed_100, Valuation.map_neg]
    exact ha'
  mem_or_inv_mem' := by
    intro a
    by_cases h0 : a = 0
    · left
      subst h0
      exact ⟨P.local_contribution_bound_zero 0, by simp [place_val_zero hL P]⟩
    by_cases h1 : P.finrank_le_sum_local_contributions 0 a⁻¹
    · by_cases h2 : P.finrank_le_sum_local_contributions 0 a
      · have wed_100 : P.val a * P.val a⁻¹ = 1 := by
          rw [← P.residue_congr_mul hL.intermediate_field_polynomial_condition_holds_6 hL.to_add_valuation_1 hL.field_algebra_condition hL.field_extension_condition_31 h2 h1, mul_inv_cancel₀ h0]
          simpa using P.constant_mem_and_eval hL.intermediate_field_polynomial_condition_holds_6 hL.to_add_valuation_1 hL.field_algebra_condition hL.field_extension_condition_31 (1 : Ω)
        have hb : b (P.val a) * b (P.val a⁻¹) = 1 := by rw [← map_mul, wed_100, map_one]
        rcases le_total (b (P.val a)) 1 with h | h
        · exact Or.inl ⟨h2, h⟩
        · refine Or.inr ⟨h1, ?_⟩
          calc b (P.val a⁻¹) = 1 * b (P.val a⁻¹) := (one_mul _).symm
            _ ≤ b (P.val a) * b (P.val a⁻¹) := mul_le_mul_of_nonneg_right h zero_le
            _ = 1 := hb
      · right
        refine local_bound_of_inverse_bound hL P b (inv_ne_zero h0) ?_
        rwa [inv_inv]
    · exact Or.inl (local_bound_of_inverse_bound hL P b h0 h1)

end valuation_restriction_condition_holds_1

theorem valuation_restriction_condition_holds_1 : four_term_growth_of_base := by
  unfold four_term_growth_of_base four_term_growth_condition scalar_tower_condition field_tower_predicate_condition
  intro hB L Ω K _ _ _ _ _ t x ht hx F _ _ _ _ _ P b
  obtain ⟨hL, -⟩ := hB
  let A := valuation_restriction_condition_holds_1.ring hL P b.1
  let f := algebraMap F K
  obtain ⟨V, hV⟩ := (LocalSubring.map f A.toLocalSubring).exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := hV
  have is_unit_of_matrix_base_change : ∀ a ∈ A, f a ∈ V := fun a ha => hle (Subring.mem_map.2 ⟨a, ha, rfl⟩)
  refine ⟨V, ?_, ?_⟩
  · intro c hc
    have h_loc_24499 : algebraMap Ω F c ∈ A := by
      refine ⟨P.constant_regular_at_place hL.field_algebra_condition c, ?_⟩
      rw [P.constant_mem_and_eval hL.intermediate_field_polynomial_condition_holds_6 hL.to_add_valuation_1 hL.field_algebra_condition hL.field_extension_condition_31]
      exact hc
    rw [IsScalarTower.algebraMap_apply Ω F K]
    exact is_unit_of_matrix_base_change _ h_loc_24499
  · intro a
    constructor
    · intro ha
      by_contra hna
      change a ∉ A at hna
      have a0 : a ≠ 0 := fun h => hna (h ▸ A.zero_mem)
      have hi : a⁻¹ ∈ A := (A.mem_or_inv_mem a).resolve_left hna
      let y : (LocalSubring.map f A.toLocalSubring).toSubring :=
        ⟨f a⁻¹, Subring.mem_map.2 ⟨_, hi, rfl⟩⟩
      have period_pairing_add_left_1 : f a ≠ 0 := (map_ne_zero f).2 a0
      have hu : IsUnit (Subring.inclusion hle y) := by
        refine IsUnit.of_mul_eq_one ⟨f a, ha⟩ (Subtype.ext ?_)
        change f a⁻¹ * f a = 1
        rw [map_inv₀, inv_mul_cancel₀ period_pairing_add_left_1]
      obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 (hloc.map_nonunit y hu)
      obtain ⟨c, hc, h_loc_8932⟩ := Subring.mem_map.1 w.2
      have h1 : f (a⁻¹ * c) = f 1 := by
        rw [map_mul, h_loc_8932, map_one]
        exact congrArg Subtype.val hw
      have h2 : a⁻¹ * c = 1 := f.injective h1
      have h3 : c = a := by
        rw [← mul_right_inj' (inv_ne_zero a0), h2, inv_mul_cancel₀ a0]
      exact hna (h3 ▸ hc)
    · intro ha
      exact is_unit_of_matrix_base_change a ha

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

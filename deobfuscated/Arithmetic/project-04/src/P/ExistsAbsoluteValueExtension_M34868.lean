import P.ModelLiftingPrinciples_M96061

namespace w_arith.dyadic_derivation_condition.ValuationIdeals

private noncomputable def valuation_group_unit {L : Type} [Field L] (h_loc_18207 : ValuationSubring L) (y : L) :
    (h_loc_18207.ValueGroup)ˣ := by
  classical
  exact if hy : y = 0 then 1 else Units.mk0 (h_loc_18207.valuation y) ((map_ne_zero _).mpr hy)

private lemma coe_unit_valuation {L : Type} [Field L] (h_loc_18207 : ValuationSubring L) {y : L} (hy : y ≠ 0) :
    (valuation_group_unit h_loc_18207 y : h_loc_18207.ValueGroup) = h_loc_18207.valuation y := by
  simp [valuation_group_unit, hy]

theorem absolute_value_inverse_coordinate_bound {L : Type} [Field L] (h_loc_18207 : ValuationSubring L) {x : L} (hx : x ≠ 0)
    (wed_100 : h_loc_18207.valuation x ≠ 1) : ∃ l : L → ℚ, valuation_subring_functional_condition h_loc_18207 l ∧ l x ≠ 0 := by
  let g : Additive (h_loc_18207.ValueGroup)ˣ := Additive.ofMul (valuation_group_unit h_loc_18207 x)
  have hi : Function.Injective (zmultiplesHom _ g) := by
    refine (injective_iff_map_eq_zero _).mpr fun n hn => ?_
    have h1 : (valuation_group_unit h_loc_18207 x) ^ n = 1 := congrArg Additive.toMul hn
    have h2 : (h_loc_18207.valuation x) ^ n = 1 := by
      rw [← coe_unit_valuation h_loc_18207 hx, ← Units.val_zpow_eq_zpow_val, h1, Units.val_one]
    exact (zpow_eq_one_iff_right₀ zero_le wed_100).mp h2
  obtain ⟨f, hf⟩ := (Module.Baer.of_divisible ℚ).extension_property_addMonoidHom _ hi
    (Int.castAddHom ℚ)
  refine ⟨fun y => f (Additive.ofMul (valuation_group_unit h_loc_18207 y)), ⟨fun y z hy hz => ?_, fun y hy => ?_⟩, ?_⟩
  · have : valuation_group_unit h_loc_18207 (y * z) = valuation_group_unit h_loc_18207 y * valuation_group_unit h_loc_18207 z := by
      ext
      simp [coe_unit_valuation h_loc_18207 (mul_ne_zero hy hz), coe_unit_valuation h_loc_18207 hy, coe_unit_valuation h_loc_18207 hz]
    simp only [this, ofMul_mul, map_add]
  · have : valuation_group_unit h_loc_18207 y = 1 := by
      by_cases hy0 : y = 0
      · simp [valuation_group_unit, hy0]
      · ext
        simp [coe_unit_valuation h_loc_18207 hy0, hy]
    simp [this]
  · have := DFunLike.congr_fun hf 1
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, zmultiplesHom_apply, one_smul,
      Int.coe_castAddHom, Int.cast_one] at this
    simp [g, this]

theorem exists_absolute_value_extension {K L : Type} [Field K] [Field L] [Algebra K L] (O : ValuationSubring K) :
    ∃ h_loc_18207 : ValuationSubring L, ∀ x : K, algebraMap K L x ∈ h_loc_18207 ↔ x ∈ O := by
  obtain ⟨B, hle, hloc⟩ := (O.toLocalSubring.map (algebraMap K L)).exists_le_valuationSubring
  refine ⟨B, fun x => ⟨fun hx => ?_, fun hx => hle ⟨x, hx, rfl⟩⟩⟩
  by_contra h_loc_13692
  have hx0 : x ≠ 0 := by rintro rfl; exact h_loc_13692 O.zero_mem
  have hinv : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left h_loc_13692
  let y : (O.toLocalSubring.map (algebraMap K L)).toSubring :=
    ⟨algebraMap K L x⁻¹, ⟨x⁻¹, hinv, rfl⟩⟩
  have hy : IsUnit (Subring.inclusion hle y) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨algebraMap K L x, hx⟩, Subtype.ext ?_⟩
    change algebraMap K L x⁻¹ * algebraMap K L x = 1
    rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
  obtain ⟨⟨z, w, hw, rfl⟩, hz⟩ := isUnit_iff_exists_inv.mp (hloc.map_nonunit y hy)
  have : algebraMap K L x⁻¹ * algebraMap K L w = 1 := congrArg Subtype.val hz
  rw [← map_mul, ← map_one (algebraMap K L), (algebraMap K L).injective.eq_iff,
    inv_mul_eq_iff_eq_mul₀ hx0, mul_one] at this
  exact h_loc_13692 (this ▸ hw)

end w_arith.dyadic_derivation_condition.ValuationIdeals

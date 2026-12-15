import P.WeightedIrreducibilityBounds_M10298
import P.ExistsResidueSpecialization_M55267
import P.PrimeSpecializationOfUniformizer_M98016
import P.RankedValueSpaceOfPolynomialRelations_M49435
set_option autoImplicit false

open Module
theorem CanonicalHeights_1.P.val (he : CanonicalHeights_1.weighted_polynomial_atlas_transform) : CanonicalHeights_1.prime_field_principle := by
  intro F D fd hD
  have : NumberField F := ⟨⟩
  have hI : CanonicalHeights_1.P.DedekindArithmetic_8.RelativelyClosedPullbackField F := fun _ n _ h => CanonicalHeights_1.P.Pad_200.abs_le_one_of_is_integral n h
  have hL : CanonicalHeights_1.P.DedekindArithmetic_8.finite_place_sum F := fun _ _ h => ValuedFieldExtensions_6.log_height_place_expansion h
  refine ⟨fun p v h => ?_, fun z m z0 P v wed_100 => ?_⟩
  · obtain ⟨a, π, h_loc_21154, h_loc_14093, b⟩ := CanonicalHeights_1.P.DedekindArithmetic_8.val (algebraMap F CanonicalHeights_1.Q) hI hL hD h
    exact ⟨fun z m => a ⟨z, m⟩, π, π.2, fun e => h_loc_21154 (Subtype.ext e), h_loc_14093, fun z m z0 => b ⟨z, m⟩ fun e => z0 (congrArg Subtype.val e)⟩
  · have k := CanonicalHeights_1.P.DedekindArithmetic_8.sum_abs_log_finite_places_le (algebraMap F CanonicalHeights_1.Q) hI hL (z := ⟨z, m⟩) (fun e => z0 (congrArg Subtype.val e)) P v wed_100
    have n0 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
    have e : ![1, z] = algebraMap F CanonicalHeights_1.Q ∘ ![1, ⟨z, m⟩] := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    refine k.trans ?_
    rw [e, he (Fin 2) F _ _, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    exact (mul_div_cancel₀ _ n0.ne').ge.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hD) (div_nonneg (Height.logHeight_nonneg _) n0.le))

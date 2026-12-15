module
public import P.GeneratingPointData_M79251

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.generating_point_field_extension_condition
open MvPolynomial

theorem exists_specialization_nonvanishing {k K F n : Type} [Field k] [Field K] [Field F] [Algebra k K] [Algebra k F]
    (ξ : n → K) (x : n → F) (hx : ∀ p : MvPolynomial n k, aeval ξ p = 0 → aeval x p = 0)
    (q : MvPolynomial n k) (hq : aeval x q ≠ 0) :
    ∃ z : w_arith.V.FieldValuedPoint K F, (aeval ξ q)⁻¹ ∈ z.A ∧ ∀ p : MvPolynomial n k, aeval ξ p ∈ z.A ∧ z.val (aeval ξ p) = aeval x p := by
  classical
  have h_loc_10213 : aeval ξ q ≠ 0 := fun h => hq (hx q h)
  let L := Localization.Away q
  let h_loc_16835 : L →+* K := IsLocalization.Away.lift q (g := (aeval ξ).toRingHom) (isUnit_iff_ne_zero.mpr h_loc_10213)
  let h_loc_11764 : L →+* F := IsLocalization.Away.lift q (g := (aeval x).toRingHom) (isUnit_iff_ne_zero.mpr hq)
  have hY : ∀ a, h_loc_16835 (algebraMap _ L a) = aeval ξ a := fun a => IsLocalization.Away.lift_eq _ _ a
  have hX : ∀ a, h_loc_11764 (algebraMap _ L a) = aeval x a := fun a => IsLocalization.Away.lift_eq _ _ a
  have exists_det_difference_representation : RingHom.ker h_loc_16835.rangeRestrict ≤ RingHom.ker h_loc_11764 := by
    intro h hh
    rw [RingHom.mem_ker] at hh ⊢
    have hh' : h_loc_16835 h = 0 := by
      have := congrArg Subtype.val hh
      simpa using this
    obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj q h
    have h_loc_20638 := congrArg h_loc_16835 ha
    have h_loc_2332 := congrArg h_loc_11764 ha
    rw [map_mul, hh', zero_mul, hY] at h_loc_20638
    have ha0 : aeval x a = 0 := hx a h_loc_20638.symm
    rw [map_mul, map_pow, hX, hX, ha0] at h_loc_2332
    exact (mul_eq_zero.mp h_loc_2332).resolve_right (pow_ne_zero _ hq)
  let φ : h_loc_16835.range →+* F := h_loc_16835.rangeRestrict.liftOfSurjective h_loc_16835.rangeRestrict_surjective ⟨h_loc_11764, exists_det_difference_representation⟩
  have hφ : ∀ a, φ (h_loc_16835.rangeRestrict a) = h_loc_11764 a := fun a =>
    RingHom.liftOfSurjective_comp_apply _ _ _ a
  refine ⟨⟨h_loc_16835.range, φ⟩, ⟨IsLocalization.Away.invSelf q, ?_⟩, fun p => ⟨⟨algebraMap _ L p, hY p⟩, ?_⟩⟩
  · have h1 : aeval ξ q * h_loc_16835 (IsLocalization.Away.invSelf q) = 1 := by
      rw [← hY, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
    exact eq_inv_of_mul_eq_one_right h1
  · have hmem : aeval ξ p ∈ h_loc_16835.range := ⟨algebraMap _ L p, hY p⟩
    simp only [w_arith.V.FieldValuedPoint.val, dif_pos hmem]
    have : (⟨aeval ξ p, hmem⟩ : h_loc_16835.range) = h_loc_16835.rangeRestrict (algebraMap _ L p) :=
      Subtype.ext (hY p).symm
    rw [this, hφ, hX]

end Corollaries_1.LogCotangent_1.generating_point_field_extension_condition

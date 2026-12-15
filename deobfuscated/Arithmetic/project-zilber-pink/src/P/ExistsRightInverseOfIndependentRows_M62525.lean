import Mathlib
import P.CubicSplittingHeightData_M33870

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace valuation_matches_extension

open NumberField NumberField.InfinitePlace Filter Topology

variable {Q : Type*} [CommMonoid Q] [Finite Q] [IsCancelMul Q]

private theorem exists_right_inverse_of_independent_rows (x : Q) : ∃ y, x * y = 1 := by
  have hinj : Function.Injective (fun y : Q => x * y) := fun a b h => mul_left_cancel h
  exact (Finite.injective_iff_surjective.mp hinj) 1

private theorem is_unit_of_quotient (x : Q) : IsUnit x := by
  obtain ⟨y, hy⟩ := exists_right_inverse_of_independent_rows x
  exact ⟨⟨x, y, hy, by rw [mul_comm]; exact hy⟩, rfl⟩

private noncomputable def units_equiv_characters (R : Type*) [CommMonoid R] [Finite R] [IsCancelMul R] :
    Rˣ ≃* R :=
  MulEquiv.ofBijective (Units.coeHom R)
    ⟨fun _ _ h => Units.ext h, fun x => ⟨(is_unit_of_quotient x).unit, rfl⟩⟩

omit [IsCancelMul Q] in
private theorem finite_quotient_units : Finite Qˣ :=
  Finite.of_injective (fun u : Qˣ => (u : Q)) Units.val_injective

omit [IsCancelMul Q] in
private theorem complex_has_enough_roots_of_unity_1 : HasEnoughRootsOfUnity ℂ (Monoid.exponent Qˣ) := by
  have := finite_quotient_units (Q := Q)
  have : NeZero ((Monoid.exponent Qˣ : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  infer_instance

private theorem card_units_eq_card : Nat.card Qˣ = Nat.card Q :=
  Nat.card_congr (units_equiv_characters Q).toEquiv

theorem finite_unramified_algebra_homs : Finite (Q →* ℂˣ) := by
  have := finite_quotient_units (Q := Q)
  have := complex_has_enough_roots_of_unity_1 (Q := Q)
  apply Nat.finite_of_card_ne_zero
  rw [Nat.card_congr ((units_equiv_characters Q).monoidHomCongrLeft (N := ℂˣ)).symm.toEquiv,
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity, card_units_eq_card]
  exact Nat.card_pos.ne'

theorem card_complex_characters : Nat.card (Q →* ℂˣ) = Nat.card Q := by
  have := finite_quotient_units (Q := Q)
  have := complex_has_enough_roots_of_unity_1 (Q := Q)
  rw [Nat.card_congr ((units_equiv_characters Q).monoidHomCongrLeft (N := ℂˣ)).symm.toEquiv,
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity, card_units_eq_card]

theorem norm_finite_character_eq_one_1 (χ : Q →* ℂˣ) (x : Q) : ‖(χ x : ℂ)‖ = 1 := by
  have := finite_quotient_units (Q := Q)
  have hu : (is_unit_of_quotient x).unit ^ Nat.card Qˣ = 1 := pow_card_eq_one'
  have hx : x ^ Nat.card Q = 1 := by
    rw [← card_units_eq_card (Q := Q), ← (is_unit_of_quotient x).unit_spec, ← Units.val_pow_eq_pow_val, hu,
      Units.val_one]
  have h2 : (χ x : ℂ) ^ Nat.card Q = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hx, map_one, Units.val_one]
  exact Complex.norm_eq_one_of_pow_eq_one h2 Nat.card_pos.ne'

open scoped Classical in
theorem finsum_characters_eq_ite (x : Q) :
    ∑ᶠ χ : Q →* ℂˣ, (χ x : ℂ) = if x = 1 then (Nat.card Q : ℂ) else 0 := by
  have := finite_quotient_units (Q := Q)
  have := complex_has_enough_roots_of_unity_1 (Q := Q)
  have := finite_unramified_algebra_homs (Q := Q)
  have : Fintype (Q →* ℂˣ) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  split_ifs with hx
  · subst hx
    simp only [map_one, Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [← Nat.card_eq_fintype_card, card_complex_characters]
  · set u := (is_unit_of_quotient x).unit with h_arg_6372
    have h_loc_24253 : (u : Q) = x := (is_unit_of_quotient x).unit_spec
    have hu : u ≠ 1 := by
      intro h
      apply hx
      rw [← h_loc_24253, h, Units.val_one]
    obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Qˣ ℂ hu
    set ψ : Q →* ℂˣ := φ.comp (units_equiv_characters Q).symm.toMonoidHom with h_arg_14695
    have hsymm : (units_equiv_characters Q).symm x = u := by
      rw [MulEquiv.symm_apply_eq]
      exact h_loc_24253.symm
    have hψ : ψ x ≠ 1 := by
      simp only [h_arg_14695, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply, hsymm]
      exact hφ
    have key : (ψ x : ℂ) * ∑ χ : Q →* ℂˣ, (χ x : ℂ) = ∑ χ : Q →* ℂˣ, (χ x : ℂ) := by
      rw [Finset.mul_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft ψ) _ _
        (fun χ => by simp [MonoidHom.mul_apply, Units.val_mul])
    have h0 : ((ψ x : ℂ) - 1) * ∑ χ : Q →* ℂˣ, (χ x : ℂ) = 0 := by
      rw [sub_mul, key, one_mul, sub_self]
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd (Units.val_eq_one.mp (sub_eq_zero.mp h)) hψ
    · exact h

end valuation_matches_extension

end two_operator_vanishing_principle

end Deduction_1

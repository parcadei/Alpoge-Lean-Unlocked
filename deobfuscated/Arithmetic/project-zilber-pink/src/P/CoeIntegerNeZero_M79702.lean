import Mathlib
import P.CubicSplittingHeightData_M33870
import P.ExistsAevalCompatibleSpecialization_M00242
import P.RealPlaceProductMulSelf_M92638

namespace Deduction_1

namespace graded_family_bound_2

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open Ideal Classical in
noncomputable def principal_character_value (c : IdealCharacterData K) (a : 𝓞 K) : ℂ :=
  if a = 0 then (if c.modulus = ⊤ then 1 else 0) else c.toFun (span {a}) * real_place_product c.real_places (a : K)

noncomputable def ideal_character_value_2 (c : IdealCharacterData K) : ℂ :=
  (Nat.card (𝓞 K ⧸ c.modulus) : ℂ)⁻¹ * ∑ᶠ x : 𝓞 K ⧸ c.modulus, principal_character_value c (Quotient.out x)

open Ideal in
private theorem character_span_of_modulus_top (c : IdealCharacterData K) (h : c.modulus = ⊤) {b : 𝓞 K} (hb : b ≠ 0) :
    c.toFun (span {b}) = real_place_product c.real_places (b : K) := by
  have hm : b - 1 ∈ c.modulus := by rw [h]; exact Submodule.mem_top
  rw [c.map_span b hb hm]
  rfl

omit [NumberField K] in
private theorem coe_integer_ne_zero_1 {a : 𝓞 K} (ha : a ≠ 0) : (a : K) ≠ 0 := by
  exact_mod_cast ha

open Ideal Classical in
theorem principal_character_mul (c : IdealCharacterData K) (a b : 𝓞 K) : principal_character_value c (a * b) = principal_character_value c a * principal_character_value c b := by
  by_cases ha : a = 0
  · subst ha
    by_cases hb : b = 0
    · subst hb
      simp only [principal_character_value, mul_zero, ite_true]
      split_ifs <;> simp
    · simp only [principal_character_value, zero_mul, ite_true, if_neg hb]
      split_ifs with h
      · rw [character_span_of_modulus_top c h hb, real_place_product_mul_self _ (coe_integer_ne_zero_1 hb), one_mul]
      · simp
  · by_cases hb : b = 0
    · subst hb
      simp only [principal_character_value, mul_zero, ite_true, if_neg ha]
      split_ifs with h
      · rw [character_span_of_modulus_top c h ha, real_place_product_mul_self _ (coe_integer_ne_zero_1 ha), mul_one]
      · simp
    · have hab : a * b ≠ 0 := mul_ne_zero ha hb
      simp only [principal_character_value, if_neg ha, if_neg hb, if_neg hab]
      rw [← Ideal.span_singleton_mul_span_singleton, c.map_mul]
      have : ((a * b : 𝓞 K) : K) = (a : K) * (b : K) := by push_cast; rfl
      rw [this, real_place_product_mul _ (coe_integer_ne_zero_1 ha) (coe_integer_ne_zero_1 hb)]
      ring

open Ideal Classical in
theorem principal_character_unit_mul (c : IdealCharacterData K) (ε : (𝓞 K)ˣ) (a : 𝓞 K) :
    principal_character_value c ((ε : 𝓞 K) * a) = real_place_product c.real_places ((ε : 𝓞 K) : K) * principal_character_value c a := by
  have he : (ε : 𝓞 K) ≠ 0 := Units.ne_zero ε
  by_cases ha : a = 0
  · subst ha
    simp only [principal_character_value, mul_zero, ite_true]
    split_ifs with h
    · have h1 := character_span_of_modulus_top c h he
      rw [Ideal.span_singleton_eq_top.mpr ε.isUnit, c.map_top] at h1
      rw [← h1, mul_one]
    · simp
  · have h_loc_7203 : (ε : 𝓞 K) * a ≠ 0 := mul_ne_zero he ha
    simp only [principal_character_value, if_neg ha, if_neg h_loc_7203]
    rw [Ideal.span_singleton_mul_left_unit ε.isUnit a]
    have : (((ε : 𝓞 K) * a : 𝓞 K) : K) = ((ε : 𝓞 K) : K) * (a : K) := by push_cast; rfl
    rw [this, real_place_product_mul _ (coe_integer_ne_zero_1 he) (coe_integer_ne_zero_1 ha)]
    ring

open Classical in
theorem norm_principal_character_le_one (c : IdealCharacterData K) (a : 𝓞 K) : ‖principal_character_value c a‖ ≤ 1 := by
  unfold principal_character_value
  split_ifs with h1 h2
  · simp
  · simp
  · rw [norm_mul, norm_real_place_product _ (coe_integer_ne_zero_1 h1), mul_one]
    exact c.norm_le_one _

open Ideal Classical in
theorem character_span_eq_principal_mul_real (c : IdealCharacterData K) {a : 𝓞 K} (ha : a ≠ 0) :
    c.toFun (span {a}) = principal_character_value c a * real_place_product c.real_places (a : K) := by
  simp only [principal_character_value, if_neg ha]
  rw [mul_assoc, real_place_product_mul_self _ (coe_integer_ne_zero_1 ha), mul_one]

end graded_family_bound_2

end Deduction_1

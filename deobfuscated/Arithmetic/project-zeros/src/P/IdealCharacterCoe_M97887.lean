import Mathlib
import P.CubicSplittingHeightData_M33870
import P.ExistsAevalCompatibleSpecialization_M00242
import P.CoprimeSpanIffExistsInverse_M32659

namespace Deduction_1

namespace graded_family_bound_2

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open Classical in
noncomputable def ideal_character_value_1 (c : IdealCharacterData K) (J : Ideal (𝓞 K)) (x : K) : ℂ :=
  if h : ∃ a : 𝓞 K, (a : K) = x then principal_character_value c h.choose / c.toFun J else 0

theorem ideal_character_coe (c : IdealCharacterData K) (J : Ideal (𝓞 K)) (a : 𝓞 K) :
    ideal_character_value_1 c J (a : K) = principal_character_value c a / c.toFun J := by
  have h : ∃ b : 𝓞 K, (b : K) = (a : K) := ⟨a, rfl⟩
  have hb : h.choose = a := RingOfIntegers.ext h.choose_spec
  unfold ideal_character_value_1
  rw [dite_eq_left h, hb]

theorem ideal_weight_mul_unit (c : IdealCharacterData K) (J : Ideal (𝓞 K)) (ε : (𝓞 K)ˣ) (x : K) :
    ideal_character_value_1 c J ((ε : 𝓞 K) * x) * real_place_product c.real_places ((ε : 𝓞 K) : K) = ideal_character_value_1 c J x := by
  have hε : ((ε : 𝓞 K) : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr ε.ne_zero
  by_cases hx : ∃ a : 𝓞 K, (a : K) = x
  · obtain ⟨a, rfl⟩ := hx
    have e : ((ε : 𝓞 K) : K) * (a : K) = (((ε : 𝓞 K) * a : 𝓞 K) : K) := by push_cast; rfl
    rw [e, ideal_character_coe, ideal_character_coe, principal_character_unit_mul]
    have hs := real_place_product_mul_self c.real_places hε
    calc real_place_product c.real_places ((ε : 𝓞 K) : K) * principal_character_value c a / c.toFun J * real_place_product c.real_places ((ε : 𝓞 K) : K)
        = (real_place_product c.real_places ((ε : 𝓞 K) : K) * real_place_product c.real_places ((ε : 𝓞 K) : K)) * principal_character_value c a
            / c.toFun J := by ring
      _ = principal_character_value c a / c.toFun J := by rw [hs, one_mul]
  · have hx' : ¬ ∃ a : 𝓞 K, (a : K) = (ε : 𝓞 K) * x := by
      rintro ⟨b, hb⟩
      apply hx
      refine ⟨((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * b, ?_⟩
      have h1 : (((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * ((ε : 𝓞 K) : K) = 1 := by
        rw [← map_mul (algebraMap (𝓞 K) K), Units.inv_mul, map_one]
      calc ((((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * b : 𝓞 K) : K)
          = (((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * (b : K) := map_mul (algebraMap (𝓞 K) K) _ _
        _ = (((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * ((ε : 𝓞 K) : K) * x := by rw [hb, mul_assoc]
        _ = x := by rw [h1, one_mul]
    unfold ideal_character_value_1
    rw [dite_eq_right hx', dite_eq_right hx, zero_mul]

theorem ideal_weight_periodic (c : IdealCharacterData K) (J : Ideal (𝓞 K)) {x m : K}
    (hx : x ∈ (J : FractionalIdeal (𝓞 K)⁰ K))
    (hm : m ∈ ((c.modulus * J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)) :
    ideal_character_value_1 c J (x + m) = ideal_character_value_1 c J x := by
  obtain ⟨x', h_arg_2639, hxe⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mp hx
  obtain ⟨m', hm', h_loc_1208⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mp hm
  have hle : c.modulus * J ≤ c.modulus := Ideal.mul_le_left
  have hm1 : m' ∈ c.modulus := hle hm'
  have ex : ((x' : 𝓞 K) : K) = x := hxe
  have e : (((x' + m' : 𝓞 K)) : K) = x + m := by
    rw [← hxe, ← h_loc_1208]
    exact map_add (algebraMap (𝓞 K) K) x' m'
  have hs : (x' + m') - x' ∈ c.modulus := by
    rw [add_sub_cancel_left]
    exact hm1
  rw [← e, ← ex, ideal_character_coe, ideal_character_coe, principal_character_congr c hs]

theorem norm_ideal_weight_le (c : IdealCharacterData K) (J : Ideal (𝓞 K)) (x : K) :
    ‖ideal_character_value_1 c J x‖ ≤ ‖c.toFun J‖⁻¹ := by
  unfold ideal_character_value_1
  split_ifs with h
  · rw [norm_div, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.2 (norm_nonneg _)) (norm_principal_character_le_one c _)
  · rw [norm_zero]
    exact inv_nonneg.2 (norm_nonneg _)

end graded_family_bound_2

end Deduction_1

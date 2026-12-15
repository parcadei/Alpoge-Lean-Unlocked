import Mathlib
import P.CubicSplittingHeightData_M33870
import P.ExistsAevalCompatibleSpecialization_M00242
import P.CoprimeIdealComparison_M52887

namespace Deduction_1

namespace graded_family_bound_2

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open Ideal in
theorem class_group_representative_sum (c : IdealCharacterData K)
    (hc : ∀ a : 𝓞 K, a ≠ 0 → IsCoprime (span {a}) c.modulus → c.toFun (span {a}) = 1)
    (hnp : ¬ c.ideal_character_condition) {ι : Type*} [Fintype ι] (J : ι → (Ideal (𝓞 K))⁰)
    (blo_104 : Function.Bijective fun i ↦ ClassGroup.mk0 (J i))
    (hcop : ∀ i, IsCoprime (J i : Ideal (𝓞 K)) c.modulus) :
    ∑ i, (c.toFun (J i))⁻¹ = 0 := by
  classical
  let e := Equiv.ofBijective _ blo_104
  have key : ∀ I : (Ideal (𝓞 K))⁰, IsCoprime (I : Ideal (𝓞 K)) c.modulus →
      c.toFun I = c.toFun (J (e.symm (ClassGroup.mk0 I))) := by
    intro I hI
    exact coprime_ideal_comparison c hc (e.apply_symm_apply (ClassGroup.mk0 I)).symm hI (hcop _)
  obtain ⟨field_absolute_value, hI0, h_loc_13028, eva_108⟩ :
      ∃ I : Ideal (𝓞 K), I ≠ ⊥ ∧ IsCoprime I c.modulus ∧ c.toFun I ≠ 1 := by
    unfold IdealCharacterData.ideal_character_condition at hnp
    push Not at hnp
    exact hnp
  have h_mem_429 : field_absolute_value ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero hI0
  let h_loc_4307 : (Ideal (𝓞 K))⁰ := ⟨field_absolute_value, h_mem_429⟩
  have hsum : ∑ i, (c.toFun (J i))⁻¹ = ∑ C : ClassGroup (𝓞 K), (c.toFun (J (e.symm C)))⁻¹ :=
    (e.symm.sum_comp (fun i => (c.toFun (J i))⁻¹)).symm
  have hshift : ∀ C : ClassGroup (𝓞 K), c.toFun (J (e.symm (ClassGroup.mk0 h_loc_4307 * C))) =
      c.toFun field_absolute_value * c.toFun (J (e.symm C)) := by
    intro C
    have height_bound_prod : IsCoprime ((h_loc_4307 * J (e.symm C) : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) c.modulus := by
      rw [Submonoid.coe_mul]
      exact IsCoprime.mul_left h_loc_13028 (hcop _)
    have h1 := key (h_loc_4307 * J (e.symm C)) height_bound_prod
    have h2 : ClassGroup.mk0 (J (e.symm C)) = C := e.apply_symm_apply C
    rw [map_mul, h2] at h1
    rw [← h1, Submonoid.coe_mul, c.map_mul]
  have hS : ∑ C : ClassGroup (𝓞 K), (c.toFun (J (e.symm C)))⁻¹ =
      (c.toFun field_absolute_value)⁻¹ * ∑ C : ClassGroup (𝓞 K), (c.toFun (J (e.symm C)))⁻¹ := by
    calc ∑ C : ClassGroup (𝓞 K), (c.toFun (J (e.symm C)))⁻¹
        = ∑ C : ClassGroup (𝓞 K), (c.toFun (J (e.symm (ClassGroup.mk0 h_loc_4307 * C))))⁻¹ :=
          (Equiv.sum_comp (Equiv.mulLeft (ClassGroup.mk0 h_loc_4307))
            (fun C => (c.toFun (J (e.symm C)))⁻¹)).symm
      _ = ∑ C : ClassGroup (𝓞 K), (c.toFun field_absolute_value)⁻¹ * (c.toFun (J (e.symm C)))⁻¹ := by
          refine Finset.sum_congr rfl fun C _ => ?_
          rw [hshift, mul_inv]
      _ = (c.toFun field_absolute_value)⁻¹ * ∑ C : ClassGroup (𝓞 K), (c.toFun (J (e.symm C)))⁻¹ := by
          rw [Finset.mul_sum]
  have hne' : (c.toFun field_absolute_value)⁻¹ ≠ 1 := fun h => eva_108 (inv_eq_one.1 h)
  rw [hsum]
  have h0 : (1 - (c.toFun field_absolute_value)⁻¹) * ∑ C : ClassGroup (𝓞 K), (c.toFun (J (e.symm C)))⁻¹ = 0 := by
    rw [sub_mul, one_mul, ← hS, sub_self]
  rcases mul_eq_zero.1 h0 with h | h
  · exact absurd (sub_eq_zero.1 h).symm hne'
  · exact h

end graded_family_bound_2

end Deduction_1

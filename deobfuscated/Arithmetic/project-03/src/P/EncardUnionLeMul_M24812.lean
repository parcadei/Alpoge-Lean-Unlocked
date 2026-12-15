module
public import P.ExponentGrowthCondition_M95752
import Mathlib.Data.Set.Card.Arithmetic

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion
open Module

namespace number_field_adjoin_of_valuation

theorem encard_union_le_mul {ι α : Type*} (Z : Set ι) (s : ι → Set α) (n : ℕ)
    (hs : ∀ a ∈ Z, (s a).encard ≤ n) : (⋃ a ∈ Z, s a).encard ≤ n * Z.encard := by
  rcases Z.finite_or_infinite with int_109 | int_109
  · obtain ⟨t, rfl⟩ := int_109.exists_finset_coe
    calc (⋃ a ∈ (t : Set ι), s a).encard = (⋃ a ∈ t, s a).encard := by simp
      _ ≤ ∑ a ∈ t, (s a).encard := t.set_encard_biUnion_le s
      _ ≤ ∑ _a ∈ t, (n : ℕ∞) := Finset.sum_le_sum fun a ha => hs a (by simpa using ha)
      _ = n * (t : Set ι).encard := by
        rw [Set.encard_coe_eq_coe_finsetCard, Finset.sum_const, nsmul_eq_mul, mul_comm]
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hempty : (⋃ a ∈ Z, s a) = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun x hx => ?_
        obtain ⟨a, ha, hx⟩ := Set.mem_iUnion₂.mp hx
        have h0 := hs a ha
        simp only [Nat.cast_zero, nonpos_iff_eq_zero, Set.encard_eq_zero] at h0
        simp [h0] at hx
      simp [hempty]
    · rw [Set.encard_eq_top_iff.mpr int_109, ENat.mul_top (by exact_mod_cast hn.ne')]
      exact le_top

end number_field_adjoin_of_valuation

theorem intermediate_number_field_condition_holds : number_field_adjoin_of_valuation := by
  intro hP F K _ _ _ hK t n ht hn Z
  refine le_trans (Set.encard_le_encard ?_) (number_field_adjoin_of_valuation.encard_union_le_mul Z
    (fun a => {O ∈ stable_lift_count_estimate F K | t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1}) n
    fun a _ => (hP F K hK t ht a).trans (by exact_mod_cast hn))
  rintro O ⟨hO, a, ha, h_mem_1748, com_102⟩
  exact Set.mem_biUnion ha ⟨hO, h_mem_1748, com_102⟩

end w_arith.tower_pairing_criterion

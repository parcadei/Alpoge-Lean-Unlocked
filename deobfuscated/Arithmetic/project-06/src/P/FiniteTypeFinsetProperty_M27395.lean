module
public import P.DualNumberValuationCondition_M86713

@[expose] public section

namespace w_arith.V.number_field_polynomial_2
open Fintype (card)

private theorem sum_card_eq_sum_card_filter {α δ : Type} [Fintype α] [DecidableEq α]
    (S : Finset δ) (good : δ → Finset α) :
    ∑ d ∈ S, (good d).card = ∑ a : α, (S.filter fun d => a ∈ good d).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private theorem exists_mem_at_least_half {α δ : Type} [Fintype α] [Nonempty α]
    [DecidableEq α] (S : Finset δ) (good : δ → Finset α)
    (hlo_168 : ∀ d ∈ S, card α ≤ 2 * (good d).card) :
    ∃ a : α, S.card ≤ 2 * (S.filter fun d => a ∈ good d).card := by
  by_contra! h
  have hei_109 : S.card * card α ≤ 2 * ∑ d ∈ S, (good d).card := by
    rw [Finset.mul_sum]
    simpa using Finset.card_nsmul_le_sum S (fun d => 2 * (good d).card) (card α) hlo_168
  have h_loc_13721 : 2 * ∑ a : α, (S.filter fun d => a ∈ good d).card < card α * S.card := by
    rw [Finset.mul_sum]
    calc ∑ a : α, 2 * (S.filter fun d => a ∈ good d).card < ∑ _a : α, S.card :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ => h a
      _ = card α * S.card := by simp [Finset.card_univ]
  rw [sum_card_eq_sum_card_filter] at hei_109
  rw [Nat.mul_comm] at hei_109
  exact absurd h_loc_13721 (not_lt.mpr hei_109)

theorem finite_type_finset_property : small_hitting_set_of_half_density := by
  intro α δ _ _ N
  induction N with
  | zero =>
    intro S good hS _
    refine ⟨∅, by simp, fun d hd => ?_⟩
    have : S = ∅ := Finset.card_eq_zero.mp (by simpa using hS)
    simp [this] at hd
  | succ N ih =>
    intro S good hS hlo_168
    classical
    obtain ⟨a, ha⟩ := exists_mem_at_least_half S good hlo_168
    have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun d => a ∈ good d)
    have h_loc_5986 : (S.filter fun d => a ∉ good d).card < 2 ^ N := by
      rw [pow_succ] at hS
      omega
    obtain ⟨𝓕, h_arg_11808, h𝓕⟩ := ih _ good h_loc_5986
      fun d hd => hlo_168 d (Finset.filter_subset _ _ hd)
    refine ⟨insert a 𝓕, (Finset.card_insert_le a 𝓕).trans (by omega), fun d hd => ?_⟩
    by_cases eventually_det_norm_controls_sum : a ∈ good d
    · exact ⟨a, Finset.mem_insert_self a 𝓕, eventually_det_norm_controls_sum⟩
    · obtain ⟨b, hb, noe_100⟩ := h𝓕 d (Finset.mem_filter.mpr ⟨hd, eventually_det_norm_controls_sum⟩)
      exact ⟨b, Finset.mem_insert_of_mem hb, noe_100⟩

end w_arith.V.number_field_polynomial_2

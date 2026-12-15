module
public import P.NumberFieldValuationHypothesis_M79652
public import P.ExistsAnalyticInverseAdd_M62924
public import P.FinitePlaceApplyIntegerLeOne_M90612

@[expose] public section

namespace w_arith.MonotoneChainCompleteness
open ProperIntegralVariety

theorem place_compatibility_holds : place_compatibility_2 := by
  intro hL k _ _ V ι t f hf
  induction hf using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    exact fun N => ⟨N, fun F _ _ _ P w hreg hb => ⟨hreg j, hb j⟩⟩
  | algebraMap c =>
    intro N
    obtain ⟨N', hN'⟩ := place_compatibility_2.place_norm_algebra_map_le k c
    exact ⟨N', fun F _ _ _ P w _ _ => ⟨formal_relation_constant _ c, P.stalk_closed_point_to_apply c ▸ hN' F w⟩⟩
  | add x y _ _ hx hy =>
    intro N
    obtain ⟨N₁, h₁⟩ := hx N
    obtain ⟨N₂, h₂⟩ := hy N
    refine ⟨2 * (N₁ * N₂), fun F _ _ _ P w hreg hb => ?_⟩
    obtain ⟨r₁, b₁⟩ := h₁ F P w hreg hb
    obtain ⟨r₂, b₂⟩ := h₂ F P w hreg hb
    obtain ⟨-, -, -, -, log_height_add_le_of_finrank_le⟩ := (hL F).1 w (P.value_1 x) (P.value_1 y)
    obtain ⟨h2, h_loc_21190, -, -⟩ := (hL F).2.1 w 2 (N₁ * N₂)
    obtain ⟨h_loc_2294, h_arg_12575, -, -⟩ := (hL F).2.1 w N₁ N₂
    have h_loc_23699 := ((hL F).2.1 w N₂ 1).1
    refine ⟨(localRing_1 P.pt).add_mem r₁ r₂, ?_⟩
    rw [P.value_derivation_add r₁ r₂, h_loc_21190, h_arg_12575]
    refine log_height_add_le_of_finrank_le.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans h2))
    exact max_le (b₁.trans (le_mul_of_one_le_right (zero_le_one.trans h_loc_2294) h_loc_23699))
      (b₂.trans (le_mul_of_one_le_left (zero_le_one.trans h_loc_23699) h_loc_2294))
  | mul x y _ _ hx hy =>
    intro N
    obtain ⟨N₁, h₁⟩ := hx N
    obtain ⟨N₂, h₂⟩ := hy N
    refine ⟨N₁ * N₂, fun F _ _ _ P w hreg hb => ?_⟩
    obtain ⟨r₁, b₁⟩ := h₁ F P w hreg hb
    obtain ⟨r₂, b₂⟩ := h₂ F P w hreg hb
    obtain ⟨hmul, -, hnn, -, -⟩ := (hL F).1 w (P.value_1 x) (P.value_1 y)
    obtain ⟨-, h_arg_12575, -, -⟩ := (hL F).2.1 w N₁ N₂
    have h_loc_2294 := ((hL F).2.1 w N₁ 1).1
    refine ⟨(localRing_1 P.pt).mul_mem r₁ r₂, ?_⟩
    rw [P.theta_eq_base_mul_eval r₁ r₂, hmul, h_arg_12575]
    exact mul_le_mul b₁ b₂ ((hL F).1 w (P.value_1 y) 0).2.2.1 (zero_le_one.trans h_loc_2294)

end w_arith.MonotoneChainCompleteness

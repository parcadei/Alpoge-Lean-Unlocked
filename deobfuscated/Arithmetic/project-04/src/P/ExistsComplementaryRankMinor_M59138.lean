import P.DiscriminantErrorAbsorption_M28670
import P.NormLeTwiceError_M72515

namespace w_arith.ValuedPolynomialExtensions

open V.EffectiveForm_1 HeightTransfer_1 ArithmeticExtensions_1

theorem exists_complementary_rank_minor (mono : ProjectiveHeights_1.filtration_extension_condition) {m : ℕ} (hm : 16 ≤ m) (levels : FiltrationBreakpoints fun n => n * 2 ^ 2 ^ (n + 12))
    {P : (ℕ → ℕ) → Prop} (step : ∀ G G', Lift G G' → log_height_bound_of_nonvanishing G → P G') :
    (height_discriminant_alternative fun g => ack (m + 3) (g + 5)) ∧ (log_height_bound_of_nonvanishing fun g => ack (m + 5) (g + 5)) ∧
      P fun g => ack (m + 5) (g + 5) := by
  have k := ProjectiveHeights_1.normal_level_of_ackermann_iterate hm
  have k' := ProjectiveHeights_1.normal_level_of_ackermann_iterate (hm.trans m.le_succ)
  have hK' : Num_100 (ack (m + 1))^[5] := prime_power_window_ack (by omega)
  have up : ∀ b, jump_1 (ack m)^[5] b ≤ (ack (m + 1))^[5] b := jump_le_iterate_ack (by omega) fun _ => le_rfl
  have top : ∀ b, jump_1 (jump_1 (jump_1 (ack (m + 1))^[5])) b ≤ ack (m + 5) (b + 5) := fun b =>
    (jump_le_iterate_ack (by omega) (jump_le_iterate_ack (by omega) (jump_le_iterate_ack (m := m + 1) (by omega) fun _ => le_rfl)) b).trans
      (ProjectiveHeights_1.norm_le_twice_error _ b)
  have two := ProjectiveHeights_1.double_jump_ack_le (m := m) (by omega)
  have le := ProjectiveHeights_1.stable_lift_ack_iterate mono hm
  have mid := hK'.iterate_pow_le_jump (i := 2) (by norm_num)
  generalize jump_1 (ack m)^[5] = G at *
  generalize (ack (m + 1))^[5] = K at *
  have hG := k.good
  have group_action_of_lie_data := hG.stable_lift_family_succ 1 fun _ h => exists_countable_alg_closed_coeff_field levels (fun n hn => Nat.mul_pos hn (Nat.two_pow_pos _))
    (fun n => hG.up (hG.mat_101 (hG.le_iterate_of_growth 5 n) (hG.two_pow_succ_le_of_scale_separation (hG.two_pow_succ_le_of_scale_separation (hG.lev_100 (hG.le_iterate_of_growth 2 n)
      (le_trans (by norm_num) (hG.thousand_le_majorant n)))))) (by norm_num)) h (le.at hG 1)
  have hH := k'.good.jump_1
  have chart_linear_comp_eq_transition := hH.stable_lift_family_succ 0 fun _ h => valuation_bound_of_relation k'.good k'.good.le_jump_of_two_iterate_bounds h k'.exists_bihomogeneous_coordinates k'.exists_supported_symplectic_reduction
    (group_action_of_lie_data _ fun b => (hG.1.iterate_le_of_le up _ b).trans (mid b))
  exact ⟨group_action_of_lie_data.next hG (by norm_num) _ two, chart_linear_comp_eq_transition.next hH (by norm_num) _ top,
    (hH.stable_lift_family_succ 1 fun _ h => step _ _ h (chart_linear_comp_eq_transition.at hH 1)).next hH (by norm_num) _ top⟩

end w_arith.ValuedPolynomialExtensions

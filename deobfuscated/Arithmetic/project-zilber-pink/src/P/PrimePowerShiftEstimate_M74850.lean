module
public import P.ResiduePairLift_M41975
public import P.ScaledEntropyErrorLeInvPow_M44968
public import P.AdjointResidualLtPrimePow_M14505

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis

theorem ResiduePairLift.prime_power_shift_estimate {p n H N' H' : ℕ} [Fact p.Prime] (hH : 2 ≤ H) (hN : 2 ≤ N') (hHp : H ≤ p) {v : ℤ}
    (wed_100 : |v| ≤ H') (hv' : |v + p - H| ≤ 2 * H') (h_le_7456 : H' ≤ H) (hQ : p ^ (n + 1) ≤ H * N')
    {h_arg_9710 h_arg_7136 : characteristic_locus → ZMod (p ^ n)} (h_loc_23810 : siegel_uniformization_1 (exi_114 h_arg_9710 h_arg_7136)) {τ : ℝ} (h_loc_6163 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (L : ResiduePairLift p n H N' v h_arg_9710 h_arg_7136 τ) {K : Type} [Field K] (W : NormalizedMeasureAction K) :
    dist (witt_lift_matrix_condition W (integer_residue_observable H N' v)) (witt_lift_matrix_condition W (exi_114 L.E₁ L.R)) ≤ 2 * int_to_lex_product τ (2 * Real.log (H * N') + 2) ∧
      dist (witt_lift_matrix_condition W (integer_residue_observable H N' (v + p)))
        (witt_lift_matrix_condition W (exi_114 (fun o => L.E₁ o + (p : ZMod (p ^ (n + 1))) * L.E₂ o) L.R')) ≤
          2 * int_to_lex_product τ (2 * Real.log (H * N') + 2) ∧
      dist (witt_lift_matrix_condition W (fin_110 (prime_index_window H N'))) (witt_lift_matrix_condition W fun o => (L.E₁ o, h_arg_7136 o, L.R o, L.R' o)) ≤
        2 * int_to_lex_product τ (2 * Real.log (H * N') + 2) := by
  have h_loc_23998 : (H' : ℤ) ≤ H := by exact_mod_cast h_le_7456
  have h_ne_zero_173 : (0 : ℤ) ≤ H := by positivity
  have measure_consistency : (0 : ℤ) ≤ H' := by positivity
  have hc : p ^ (n + 1) * residue_pair_lift_bound p n H N' ≤ H * N' := Nat.mul_div_le (H * N') (p ^ (n + 1))
  have hv1 : |v| ≤ 3 * (H : ℤ) := by linarith
  have polynomial_span_condition_holds : |v + (p : ℤ)| ≤ 3 * (H : ℤ) := by
    obtain ⟨a, b⟩ := abs_le.mp hv'
    rw [abs_le]
    constructor <;> linarith
  refine ⟨?_, ?_, ?_⟩
  · exact bounded_integer_observable_estimate W hH hN (loc_integer_residue_observable H N' v) (integer_residue_observable_mem_icc hH hN hv1) (E := L.E₁) (R := L.R)
      (ResidueSums.loc_map_two L.eventually_norm_sub_fderiv_le_second_variable.1 (ResidueSums.loc_const ()) fun t _ => (t.1, t.2.2.1)) hc h_loc_6163 L.dec
  · exact bounded_integer_observable_estimate W hH hN (loc_integer_residue_observable H N' (v + p)) (integer_residue_observable_mem_icc hH hN polynomial_span_condition_holds)
      (E := fun o => L.E₁ o + (p : ZMod (p ^ (n + 1))) * L.E₂ o) (R := L.R')
      (ResidueSums.loc_map_two L.eventually_norm_sub_fderiv_le_second_variable.1 (ResidueSums.loc_const ()) fun t _ => (t.1 + (p : ZMod (p ^ (n + 1))) * t.2.1, t.2.2.2)) hc h_loc_6163
      L.exists_weight_space_decomposition
  · obtain ⟨f, g, hf, hg⟩ := L.top
    have hT : Loc (fin_110 (prime_index_window H N')) := ⟨prime_index_window H N', by
      intro x y h
      exact funext fun m => h m m.2⟩
    have hX : Loc fun o => (L.E₁ o, h_arg_7136 o, L.R o, L.R' o) :=
      ResidueSums.loc_map_two L.eventually_norm_sub_fderiv_le_second_variable.1 h_loc_23810.1 fun t e => (t.1, e.2, t.2.2.1, t.2.2.2)
    have hM : 1 ≤ H * N' := by nlinarith
    have exh_100 : ∀ k : ℕ, k ≤ 3 * (H * N') * (H * N') → Real.log k ≤ 2 * Real.log (H * N') + 2 := by
      intro k hk
      have := log_le_twice_log_add_two hM hk
      push_cast at this
      exact this
    refine finite_range_comparison W hT hX f g Finset.univ Finset.univ (fun _ => Finset.mem_univ _)
      (fun _ => Finset.mem_univ _) h_loc_6163 hf hg (exh_100 _ ?_) (exh_100 _ ?_)
    · rw [Finset.card_univ, card_prime_window_functions hH hN]
      calc H * (N' * N') = (H * N') * N' := by ring
        _ ≤ (H * N') * (H * N') := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left N' (by omega))
        _ ≤ 3 * (H * N') * (H * N') := (by rw [mul_assoc 3]; exact Nat.le_mul_of_pos_left _ (by norm_num))
    · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card,
        Fintype.card_fin]
      have hpn : p ^ n ≤ p ^ (n + 1) := Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne p)) (Nat.le_succ n)
      have h1 : p ^ n * residue_pair_lift_bound p n H N' ≤ H * N' := (Nat.mul_le_mul_right _ hpn).trans hc
      have h2 := Nat.mul_le_mul hc h1
      calc p ^ (n + 1) * (p ^ n * (residue_pair_lift_bound p n H N' * residue_pair_lift_bound p n H N'))
          = (p ^ (n + 1) * residue_pair_lift_bound p n H N') * (p ^ n * residue_pair_lift_bound p n H N') := by ring
        _ ≤ (H * N') * (H * N') := h2
        _ ≤ 3 * (H * N') * (H * N') := (by rw [mul_assoc 3]; exact Nat.le_mul_of_pos_left _ (by norm_num))

end com_125

import P.MemSupMultiplesIff_M70776
import P.PowLePrimeWindowCard_M23878

open scoped BigOperators
noncomputable section

namespace w_arith.E.FlatUltrafilterModel
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws

theorem prime_window_bounds_1 {J : ℝ} (blo_104 : 0 ≤ J) {P : Nat.Primes} (hP : P ∈ prime_window_2 J) :
    ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  have hP' : (P : ℕ) ∈ (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime :=
      Finset.mem_subtype.1 hP
  rw [Finset.mem_filter, Finset.mem_Icc] at hP'
  obtain ⟨⟨h1, h2⟩, -⟩ := hP'
  exact ⟨h1, Nat.ceil_le.1 h1, (Nat.le_floor_iff (by positivity)).1 h2⟩

theorem card_prime_window (J : ℝ) : (prime_window_2 J).card = finite_place_sum_bound J := by
  unfold prime_window_2
  convert Finset.card_subtype Nat.Prime ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter
      Nat.Prime) using 1
  all_goals first
    | rfl
    | (simp only [finite_place_sum_bound, Finset.filter_filter, and_self])
    | (simp [finite_place_sum_bound, Finset.filter_filter])
    | (congr 1; ext; simp)

end w_arith.E.FlatUltrafilterModel

namespace w_arith.E.FlatUltrafilterModel.InseparableResidueComparison
open w_arith.E Ari_102 Ari_102.number_field_zeta_condition Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws

theorem prime_residue_condition_holds_2 : prime_residue_condition_66 := by
  intro J blo_104
  have h1 : (1 : ℝ) ≤ J := le_trans (by norm_num) blo_104
  have hx : (1 : ℝ) ≤ J ^ 10 := one_le_pow₀ h1
  set m := ⌊J ^ 10⌋₊ with hm
  have hlt : J ^ 10 < m + 1 := Nat.lt_floor_add_one _
  have hle : (m : ℝ) ≤ J ^ 10 := Nat.floor_le (le_trans zero_le_one hx)
  have hsub : Ari_102.PrimeLocalAnalysis.RationalUltrascale.prime_window m ⊆
      (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime := by
    refine Finset.filter_subset_filter _ fun q hq => ?_
    obtain ⟨tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one⟩ := Finset.mem_Ioc.1 hq
    refine Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hlt.le.trans (by exact_mod_cast tangent_size_one_of_height_axioms)), Nat.le_floor ?_⟩
    have : (q : ℝ) ≤ 2 * m := by exact_mod_cast rat_norm_inv_two_le_one
    linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  have h_le_902 : J ^ 10 ≤ 2 * (m : ℝ) := by linarith
  exact (Ari_102.PrimeLocalAnalysis.RationalUltrascale.pow_le_prime_window_card blo_104 h_le_902).trans
      (Nat.cast_le.2 (Finset.card_le_card hsub))

theorem prime_residue_condition_holds_12 : prime_residue_hypothesis_1 := by
  intro hW J blo_104 B hB
  have h1 : (1 : ℝ) ≤ J := le_trans (by norm_num) blo_104
  have h_loc_16021 : (0 : ℝ) < J := lt_of_lt_of_le one_pos h1
  have h_loc_9291 : (0 : ℝ) < J ^ 10 := pow_pos h_loc_16021 10
  refine ⟨?_, ?_⟩
  · have hn : (prime_window_2 J).card ≤ ((prime_window_2 J) \ B).card + B.card := Finset.card_le_card_sdiff_add_card
    have hr : ((prime_window_2 J).card : ℝ) ≤ (((prime_window_2 J) \ B).card : ℝ) + B.card := by exact_mod_cast hn
    rw [card_prime_window] at hr
    have h_loc_102 := hW J blo_104
    have h4 : (3 : ℝ) ≤ J ^ 4 := le_trans (by linarith) (le_self_pow₀ h1 (by norm_num))
    have h5 : 3 * J ^ 5 ≤ J ^ 9 := by
      calc 3 * J ^ 5 ≤ J ^ 4 * J ^ 5 := mul_le_mul_of_nonneg_right h4 (pow_pos h_loc_16021 5).le
        _ = J ^ 9 := by ring
    linarith
  · intro P hP
    obtain ⟨ha, hA, submodule_independence⟩ := prime_window_bounds_1 h_loc_16021.le hP
    refine ⟨hA, submodule_independence, ha, ?_⟩
    have hP0 : 0 < ((P : ℕ) : ℝ) := lt_of_lt_of_le h_loc_9291 hA
    have exc_100 : Real.log 2 ≤ Real.log J := Real.log_le_log (by norm_num) (by linarith)
    calc Real.log ((P : ℕ) : ℝ) ≤ Real.log (2 * J ^ 10) := Real.log_le_log hP0 submodule_independence
      _ = Real.log 2 + 10 * Real.log J := by
        rw [Real.log_mul (by norm_num) h_loc_9291.ne', Real.log_pow]; push_cast; ring
      _ ≤ 11 * Real.log J := by linarith

end w_arith.E.FlatUltrafilterModel.InseparableResidueComparison

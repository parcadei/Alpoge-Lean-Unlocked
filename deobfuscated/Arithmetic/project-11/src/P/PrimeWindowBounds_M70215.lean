import P.AbsPowerBound_M23956
import P.PowLePrimeWindowCard_M23878

noncomputable section
namespace ExplicitBounds_1
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws

def prime_subspace_condition : Prop := ∀ J : ℝ, (361 : ℝ) ^ 2 ≤ J → J ^ 9 ≤ (finite_place_sum_bound J : ℝ)

def prime_window_sdiff_card_and_member_bounds : Prop := ∀ J : ℝ, (361 : ℝ) ^ 2 ≤ J → ∀ B : Finset Nat.Primes,
  (B.card : ℝ) ≤ (finite_place_sum_bound J : ℝ) / 50 + J ^ 5 → J ^ 9 / 2 ≤ ((prime_window_1 J) \ B).card ∧
    ∀ P ∈ prime_window_1 J, J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 ∧
      ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ Real.log (P : ℕ) ≤ 11 * Real.log J

def prime_window_condition : Prop := prime_subspace_condition → prime_window_sdiff_card_and_member_bounds

private theorem card_prime_window_1 (J : ℝ) : (prime_window_1 J).card = finite_place_sum_bound J :=
  (Finset.card_subtype Nat.Prime _).trans (by simp [finite_place_sum_bound, Finset.filter_filter])

private theorem prime_window_bounds_2 {J : ℝ} {P : Nat.Primes}
    (hP : P ∈ prime_window_1 J) :
    ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_subtype.1 hP)).1
  exact ⟨h₁, Nat.ceil_le.1 h₁, (Nat.le_floor_iff (by positivity)).1 h₂⟩

theorem finite_prime_comparison : prime_subspace_condition := by
  intro J blo_104
  have hx : (1 : ℝ) ≤ J ^ 10 := one_le_pow₀ (le_trans (by norm_num) blo_104)
  set m := ⌊J ^ 10⌋₊
  have hlt : J ^ 10 < m + 1 := Nat.lt_floor_add_one _
  have hle : (m : ℝ) ≤ J ^ 10 := Nat.floor_le (by positivity)
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  have hsub : Ari_102.PrimeLocalAnalysis.RationalUltrascale.prime_window m ⊆
      (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime := by
    refine Finset.filter_subset_filter _ fun q hq => ?_
    obtain ⟨hq₁, hq₂⟩ := Finset.mem_Ioc.1 hq
    have h₁ : (m : ℝ) + 1 ≤ q := by exact_mod_cast Nat.succ_le_of_lt hq₁
    have h₂ : (q : ℝ) ≤ 2 * m := by exact_mod_cast hq₂
    exact Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (by linarith), Nat.le_floor (by linarith)⟩
  exact (Ari_102.PrimeLocalAnalysis.RationalUltrascale.pow_le_prime_window_card blo_104 (by linarith)).trans
    (Nat.cast_le.2 (Finset.card_le_card hsub))

theorem finite_prime_estimate : prime_window_condition := by
  intro hW J blo_104 B hB
  have h₁ : (1 : ℝ) ≤ J := le_trans (by norm_num) blo_104
  have h_loc_9291 : (0 : ℝ) < J ^ 10 := by positivity
  refine ⟨?_, fun P hP => ?_⟩
  · have hr : (finite_place_sum_bound J : ℝ) ≤ ((prime_window_1 J \ B).card : ℝ) + B.card := by
      rw [← card_prime_window_1]
      exact_mod_cast Finset.card_le_card_sdiff_add_card
    have h₄ : (3 : ℝ) ≤ J ^ 4 := le_trans (by linarith) (le_self_pow₀ h₁ (by norm_num))
    have h₅ : 3 * J ^ 5 ≤ J ^ 9 :=
      calc 3 * J ^ 5 ≤ J ^ 4 * J ^ 5 := by gcongr
        _ = J ^ 9 := by ring
    linarith [hW J blo_104]
  · obtain ⟨hc, hA, hB₂⟩ := prime_window_bounds_2 hP
    refine ⟨hA, hB₂, hc, ?_⟩
    have hl : Real.log 2 ≤ Real.log J := Real.log_le_log (by norm_num) (by linarith)
    calc Real.log (P : ℕ) ≤ Real.log (2 * J ^ 10) := Real.log_le_log (h_loc_9291.trans_le hA) hB₂
      _ = Real.log 2 + 10 * Real.log J := by
        rw [Real.log_mul two_ne_zero h_loc_9291.ne', Real.log_pow]
        push_cast
        ring
      _ ≤ 11 * Real.log J := by linarith

end ExplicitBounds_1

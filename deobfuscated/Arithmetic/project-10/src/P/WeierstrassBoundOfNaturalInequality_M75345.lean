module
public import P.GlobalArithmeticCondition_M17286
public import P.WeierstrassStatement_M74234
public import P.SzpiroPairingConditionHolds_M86726
public import P.DedekindWeierstrassTheorem_M63382
public import P.SzpiroConjecture_M15763
public import P.SzpiroConjectureHolds_M72165
public import P.DedekindPrimeSetCondition_M47223

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real

private theorem weierstrass_bound_of_natural_inequality {ε K : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 5) (hK : 1 ≤ K)
    (h : NaturalInequalityAt_1 ε K) : szpiro_bound_with_loss_and_constant ε K :=
  dedekind_weierstrass_theorem_2 ε K hε hε' hK szpiro_conjecture
    (szpiro_conjecture_holds_1 ε K hε hε' hK (szpiro_pairing_condition_holds ε K h))

private theorem size_root_mono_1 {ε K : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 5) (hK : 1 ≤ K) {a b : ℕ}
    (hab : a ≤ b) :
    sizeRoot_1 ε K a ≤ sizeRoot_1 ε K b := by
  have he : 0 ≤ 1 / (2 * (1 - 5 * ε)) := by
    have : 0 < 2 * (1 - 5 * ε) := by linarith
    positivity
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have h_loc_21707 : (0 : ℝ) ≤ 36 * (a : ℝ) := by positivity
  unfold sizeRoot_1
  gcongr

private theorem size_root_pos {ε K : ℝ} (hK : 1 ≤ K) {a : ℕ} (ha : 1 ≤ a) :
    0 < sizeRoot_1 ε K a := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have : 0 < K * (36 * (a : ℝ)) ^ (1 + ε) :=
    mul_pos (by linarith) (rpow_pos_of_pos (by positivity) _)
  unfold sizeRoot_1
  positivity

private theorem size_root_pow_twelve {ε K : ℝ} (hε' : ε < 1 / 5) (hK : 1 ≤ K) (a : ℕ) :
    sizeRoot_1 ε K a ^ 12 = 6 ^ 12 * (K * (36 * (a : ℝ)) ^ (1 + ε)) ^ (6 / (1 - 5 * ε)) := by
  have hX : 0 ≤ K * (36 * (a : ℝ)) ^ (1 + ε) :=
    mul_nonneg (by linarith) (rpow_nonneg (by positivity) _)
  have eva_108 : (1 - 5 * ε) ≠ 0 := by linarith
  rw [sizeRoot_1, mul_pow, ← rpow_natCast (_ ^ _), ← rpow_mul hX]
  congr 2
  push_cast
  field_simp
  ring

private theorem log_size_root {ε K : ℝ} (hK : 1 ≤ K) {a : ℕ} (ha : 1 ≤ a) :
    log (sizeRoot_1 ε K a) =
      log 6 + (log K + (1 + ε) * log (36 * (a : ℝ))) / (2 * (1 - 5 * ε)) := by
  have ha' : (0 : ℝ) < 36 * a := by
    have : (0 : ℝ) < a := by exact_mod_cast ha
    positivity
  have hK0 : 0 < K := by linarith
  have hX : 0 < K * (36 * (a : ℝ)) ^ (1 + ε) := mul_pos hK0 (rpow_pos_of_pos ha' _)
  rw [sizeRoot_1, log_mul (by norm_num) (rpow_pos_of_pos hX _).ne', log_rpow hX,
    log_mul hK0.ne' (rpow_pos_of_pos ha' _).ne', log_rpow ha']
  ring

theorem real_nat_estimate : global_arithmetic_condition := by
  intro hT hD ε K hε hε' hK h_loc_4785 W hΔ stable_subspace_of_commuting_span N hN
  obtain ⟨hN1, hdvd⟩ := hT W hΔ stable_subspace_of_commuting_span
  rw [← hN] at hN1 hdvd
  have h_loc_4764 : weierstrass_conductor_1 W ≤ N := Nat.le_of_dvd (by omega) hdvd
  have mem_base_of_mem_dvr_localizations : 1 ≤ weierstrass_conductor_1 W := Nat.pos_of_dvd_of_pos hdvd (by omega)
  have hmono := size_root_mono_1 hε hε' hK h_loc_4764
  have hS0 : 0 ≤ sizeRoot_1 ε K (weierstrass_conductor_1 W) := (size_root_pos hK mem_base_of_mem_dvr_localizations).le
  have h_loc_18029 : ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤
      sizeRoot_1 ε K N ^ 12 := by
    refine ((weierstrass_bound_of_natural_inequality hε hε' hK h_loc_4785) W hΔ stable_subspace_of_commuting_span).trans ?_
    rw [← size_root_pow_twelve hε' hK]
    exact pow_le_pow_left₀ hS0 hmono 12
  refine ⟨h_loc_18029, ?_, ?_⟩
  · refine (weierstrass_equation_identity ε K hε hε' hK h_loc_4785 W hΔ stable_subspace_of_commuting_span).trans ?_
    rw [← log_size_root hK mem_base_of_mem_dvr_localizations]
    exact log_le_log (size_root_pos hK mem_base_of_mem_dvr_localizations) hmono
  · intro k hk
    have h_loc_15685 : 0 ≤ sizeRoot_1 ε K N := hS0.trans hmono
    have h_le_4522 : (W.Δ.natAbs : ℝ) ≤ sizeRoot_1 ε K N ^ 12 := by
      refine le_trans ?_ h_loc_18029
      rw [Nat.cast_natAbs]
      push_cast
      have h0 : (0 : ℝ) ≤ |(W.Δ : ℝ)| := abs_nonneg _
      exact le_trans (by linarith) (le_max_right _ _)
    calc (tamagawaProduct_1 W : ℝ) ≤ (W.Δ.natAbs.divisors.card : ℝ) := by
          exact_mod_cast (hD W hΔ stable_subspace_of_commuting_span).2
      _ ≤ ((2 * k) ^ 2 ^ k : ℕ) * (W.Δ.natAbs : ℝ) ^ (1 / (k : ℝ)) :=
          dedekind_number_field_estimate_5 k _ hk
      _ ≤ ((2 * k) ^ 2 ^ k : ℕ) * (sizeRoot_1 ε K N ^ 12) ^ (1 / (k : ℝ)) := by
          gcongr
      _ = (2 * k) ^ 2 ^ k * sizeRoot_1 ε K N ^ (12 / k : ℝ) := by
          rw [← rpow_natCast (sizeRoot_1 ε K N), ← rpow_mul h_loc_15685]
          push_cast
          ring_nf

end Corollaries_1

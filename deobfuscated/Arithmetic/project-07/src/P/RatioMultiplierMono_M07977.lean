module

public import P.ExistsBoundedColumnMap_M32845

@[expose] public section

namespace Ari_102.PolynomialEliminationData.DifferentialGenerators_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Fintype (card)
noncomputable section

lemma ratio_multiplier_pos (w : ℕ) : 0 < eta_100 w := pow_pos (Nat.succ_pos _) 3

lemma ratio_multiplier_mono {w w' : ℕ} (e : w ≤ w') : eta_100 w ≤ eta_100 w' :=
  Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.log_mono_right e)) 3

lemma rank_double_le_eight_mul (w : ℕ) : eta_100 (2 * w) ≤ 8 * eta_100 w := by
  have : Nat.log 2 (2 * w) ≤ Nat.log 2 w + 1 := by
    rcases w.eq_zero_or_pos with rfl | hw
    · simp
    · rw [mul_comm, Nat.log_mul_base one_lt_two hw.ne']
  calc eta_100 (2 * w) ≤ (2 * (Nat.log 2 w + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ = 8 * eta_100 w := by rw [mul_pow, eta_100]; norm_num

lemma pow_clog_double_succ_le {a : ℕ} (h : 0 < a) : 2 ^ Nat.clog 2 a ≤ 2 * a := by
  rcases Nat.eq_or_lt_of_le h with e | e
  · simp [← e]
  · have := Nat.pow_pred_clog_lt_self one_lt_two e
    rw [← Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two e), pow_succ]; omega

variable [V : Val] {DifferentialGeneratingSystem : Frame} {T h i : ℕ} {p q : FiniteCountingParameters} {W N τ u W' N' τ' u' k b η m : ℕ}

lemma weighted_norm_bound_of_flat (H : weighted_norm_bound DifferentialGeneratingSystem T h i p W N τ u) (e : p.Le q) (hF : DifferentialGeneratingSystem.Flat i (i + q.f670928) h) : weighted_norm_bound DifferentialGeneratingSystem T h i q W N τ u :=
  fun Q J PrimeAdicLiftingHypotheses Kv _ _ _ _ a b c d => (H Q J PrimeAdicLiftingHypotheses Kv a b c d).mono e hF

lemma even_power_bound (H : fin_108 DifferentialGeneratingSystem T h i p N τ u) (e : p.Le q) (hF : DifferentialGeneratingSystem.Flat i (i + q.f670928) h) : fin_108 DifferentialGeneratingSystem T h i q N τ u :=
  fun J PrimeAdicLiftingHypotheses Kv _ _ _ b c d => (H J PrimeAdicLiftingHypotheses Kv b c d).mono e hF

lemma weighted_norm_bound_transfer (H : weighted_norm_bound DifferentialGeneratingSystem T h i p W N τ u) (a : W' ≤ W) (b : N' ≤ N) (c : τ' ≤ τ) (d : u' ≤ u) :
    weighted_norm_bound DifferentialGeneratingSystem T h i p W' N' τ' u' :=
  fun Q J PrimeAdicLiftingHypotheses Kv _ _ _ _ a' b' c' d' => H Q J PrimeAdicLiftingHypotheses Kv (a'.trans a) (b'.trans b) (c'.trans c) (d'.trans d)

lemma differential_system_complexity_bound (hN : N ≤ 2 ^ k) (hb : τ + u + 2 * k + 4 ≤ b) :
    weighted_norm_bound DifferentialGeneratingSystem T h i ⟨0, 0, W * (1002 * (N * b * (k + 1) ^ 2)), 0, 0⟩ W N τ u := by
  intro Q J PrimeAdicLiftingHypotheses Kv _ _ _ _ hQ blo_104 hτ hu
  refine Box.reindex_bounded_family ?_ fun x => is_admissible_scalar.witt_filtration_finset_prod fun g => is_admissible_scalar.witt_filtration_finset_prod fun q => is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _
  let := Val.aeval_zero_of_universal_vanishing
  have one : joint_weight_filtration (1002 * (N * b * (k + 1) ^ 2)) (IntegralFieldRealization (J := J) (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := Kv)) := joint_weight_bound blo_104 hN (by omega)
  exact differential_height_family_condition.exists_column_choice_for_det_product (growth_le_of_power_bound (joint_weight_filtration_prod fun q : Q => joint_weight_filtration_reindex one (q, ·)) (Nat.mul_le_mul_right _ hQ))

lemma generating_system_enlargement (hN : N ≤ 2 ^ (2 * η)) (hu : (τ + η + 1) ^ 5 ≤ u) (hm : W * 2 ^ (2 * η) * u ≤ m)
    (H : weighted_norm_bound DifferentialGeneratingSystem T h i p (W * (2 * 2 ^ η)) (3 * 2 ^ η) η u) :
    weighted_norm_bound DifferentialGeneratingSystem T h i (p + ⟨0, 40 * m, 2 * 10 ^ 15 * m + 40 * m, 0, 0⟩) W N τ u := by
  intro Q J PrimeAdicLiftingHypotheses Kv _ _ _ _ hQ blo_104 hτ wed_100
  have h5 : (card PrimeAdicLiftingHypotheses + η + 1) ^ 5 ≤ u := (Nat.pow_le_pow_left (by omega) 5).trans hu
  have h1 : card PrimeAdicLiftingHypotheses + η + 1 ≤ u := (Nat.le_self_pow (by norm_num) _).trans h5
  have h_monic_31 : card Q * 2 ^ (2 * η) * u ≤ m := le_trans (by gcongr) hm
  refine Box.use ((finite_family_complexity_estimate T η Q J PrimeAdicLiftingHypotheses Kv (blo_104.trans hN)).mono ?_ le_rfl ?_) (H _ _ _ _ ?_ ?_ ?_ wed_100)
  · calc 10 ^ 15 * card Q * 2 ^ (2 * η) * (card Kv + (card PrimeAdicLiftingHypotheses + η + 1) ^ 5)
        ≤ 10 ^ 15 * card Q * 2 ^ (2 * η) * (2 * u) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * 10 ^ 15 * (card Q * 2 ^ (2 * η) * u) := by ring
      _ ≤ 2 * 10 ^ 15 * m := Nat.mul_le_mul_left _ h_monic_31
  · calc 20 * card Q * 2 ^ (2 * η) * (card Kv + card PrimeAdicLiftingHypotheses + η + 1)
        ≤ 20 * card Q * 2 ^ (2 * η) * (2 * u) := Nat.mul_le_mul_left _ (by omega)
      _ = 40 * (card Q * 2 ^ (2 * η) * u) := by ring
      _ ≤ 40 * m := Nat.mul_le_mul_left _ h_monic_31
  · simpa [modular_matrix_space] using hQ
  · simp [modular_matrix_space]
  · simp

lemma configuration_complexity_increment (hT : 10 ^ 8 ≤ T) (hN : N ≤ N') (h1 : 2 ^ (T / 2 + 1) ≤ N') (hu : (τ + T) ^ 12 ≤ u) (hm : N' * u ≤ m)
    (hm' : m ≤ 2 ^ T) (H : weighted_norm_bound DifferentialGeneratingSystem T h i p 3 (16 * N') T u) :
    fin_108 DifferentialGeneratingSystem T h i (p + ⟨0, 200 * m, 200 * m + 200 * m, N' * (τ + T) ^ 11, 0⟩) N τ u := by
  intro J PrimeAdicLiftingHypotheses Kv _ _ _ blo_104 hτ wed_100
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ e ≤ 12, (card PrimeAdicLiftingHypotheses + T) ^ e ≤ u := fun e he =>
    (Nat.pow_le_pow_right (by omega) he).trans ((Nat.pow_le_pow_left (by omega) 12).trans hu)
  have submodule_dimension_bound_of_span : ∀ r ≤ u, 100 * N' * (card Kv + r) ≤ 200 * m := fun r hr =>
    calc 100 * N' * (card Kv + r) ≤ 100 * N' * (2 * u) := Nat.mul_le_mul_left _ (by omega)
      _ = 200 * (N' * u) := by ring
      _ ≤ 200 * m := Nat.mul_le_mul_left _ hm
  refine Box.use ((joint_complexity_of_power_bound T N' J PrimeAdicLiftingHypotheses Kv hT (blo_104.trans hN) h1 ?_).mono (submodule_dimension_bound_of_span _ (exists_uniform_valuation_bound_of_is_algebraic 12 le_rfl)) ?_ ?_)
    (H _ _ _ _ (by simp) (by simp) (by simp) wed_100)
  · exact (Nat.mul_le_mul_left _ (exists_uniform_valuation_bound_of_is_algebraic 8 (by norm_num))).trans (hm.trans hm')
  · exact Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (by omega) 10).trans (Nat.pow_le_pow_right (by omega) (by norm_num)))
  · rw [add_assoc]; exact submodule_dimension_bound_of_span _ (by simpa using exists_uniform_valuation_bound_of_is_algebraic 1 (by norm_num))

end
end Ari_102.PolynomialEliminationData.DifferentialGenerators_1

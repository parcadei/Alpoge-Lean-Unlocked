module
public import P.ExistsBoundedColumnMap_M32845

@[expose] public section

namespace Ari_102.PolynomialEliminationData.DifferentialGenerators_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Fintype (card)
noncomputable section

lemma ratio_multiplier_pos (w : ℕ) : 0 < eta_100 w := by
  unfold eta_100; positivity

lemma ratio_multiplier_mono {w w' : ℕ} (e : w ≤ w') : eta_100 w ≤ eta_100 w' := by
  unfold eta_100; gcongr

lemma rank_double_le_eight_mul (w : ℕ) : eta_100 (2 * w) ≤ 8 * eta_100 w := by
  unfold eta_100
  have h : Nat.log 2 (2 * w) ≤ Nat.log 2 w + 1 := by
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · simp
    · rw [mul_comm, Nat.log_mul_base (by norm_num) hw.ne']
  calc (Nat.log 2 (2 * w) + 1) ^ 3 ≤ (2 * (Nat.log 2 w + 1)) ^ 3 := by gcongr; omega
    _ = 8 * (Nat.log 2 w + 1) ^ 3 := by ring

lemma pow_clog_double_succ_le {a : ℕ} (h : 0 < a) : 2 ^ Nat.clog 2 a ≤ 2 * a := by
  rcases Nat.lt_or_ge 1 a with ha | ha
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) ha
    have h2 := Nat.clog_pos (b := 2) (by norm_num) ha
    have : 2 ^ Nat.clog 2 a = 2 * 2 ^ (Nat.clog 2 a).pred := by
      rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel h2]
    omega
  · obtain rfl : a = 1 := by omega
    simp

variable [V : Val] {DifferentialGeneratingSystem : Frame} {T h i : ℕ} {p q : FiniteCountingParameters} {W N τ u W' N' τ' u' k b η m : ℕ}

lemma weighted_norm_bound_of_flat (H : weighted_norm_bound DifferentialGeneratingSystem T h i p W N τ u) (e : p.Le q) (hF : DifferentialGeneratingSystem.Flat i (i + q.f670928) h) : weighted_norm_bound DifferentialGeneratingSystem T h i q W N τ u := by
  intro Q J PrimeAdicLiftingHypotheses Kv _ _ _ _ a b c d
  exact (H Q J PrimeAdicLiftingHypotheses Kv a b c d).mono e hF

lemma even_power_bound (H : fin_108 DifferentialGeneratingSystem T h i p N τ u) (e : p.Le q) (hF : DifferentialGeneratingSystem.Flat i (i + q.f670928) h) : fin_108 DifferentialGeneratingSystem T h i q N τ u := by
  intro J PrimeAdicLiftingHypotheses Kv _ _ _ a b c
  exact (H J PrimeAdicLiftingHypotheses Kv a b c).mono e hF

lemma weighted_norm_bound_transfer (H : weighted_norm_bound DifferentialGeneratingSystem T h i p W N τ u) (a : W' ≤ W) (b : N' ≤ N) (c : τ' ≤ τ) (d : u' ≤ u) :
    weighted_norm_bound DifferentialGeneratingSystem T h i p W' N' τ' u' := by
  intro Q J PrimeAdicLiftingHypotheses Kv _ _ _ _ h1 h2 h3 h4
  exact H Q J PrimeAdicLiftingHypotheses Kv (h1.trans a) (h2.trans b) (h3.trans c) (h4.trans d)

lemma differential_system_complexity_bound (hN : N ≤ 2 ^ k) (hb : τ + u + 2 * k + 4 ≤ b) :
    weighted_norm_bound DifferentialGeneratingSystem T h i ⟨0, 0, W * (1002 * (N * b * (k + 1) ^ 2)), 0, 0⟩ W N τ u := by
  intro Q J PrimeAdicLiftingHypotheses Kv _ _ _ _ hQ blo_104 h_le_1872 h_loc_7200
  refine Box.reindex_bounded_family ?_ fun x => is_admissible_scalar.witt_filtration_finset_prod fun g => is_admissible_scalar.witt_filtration_finset_prod fun q => is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _
  let := Val.aeval_zero_of_universal_vanishing
  exact differential_height_family_condition.exists_column_choice_for_det_product (growth_le_of_power_bound (joint_weight_filtration_prod fun q => joint_weight_filtration_reindex (joint_weight_bound (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := Kv) blo_104 hN (by omega)) fun p => (q, p))
    (Nat.mul_le_mul_right _ hQ))

lemma generating_system_enlargement (hN : N ≤ 2 ^ (2 * η)) (hu : (τ + η + 1) ^ 5 ≤ u) (hm : W * 2 ^ (2 * η) * u ≤ m)
    (H : weighted_norm_bound DifferentialGeneratingSystem T h i p (W * (2 * 2 ^ η)) (3 * 2 ^ η) η u) :
    weighted_norm_bound DifferentialGeneratingSystem T h i (p + ⟨0, 40 * m, 2 * 10 ^ 15 * m + 40 * m, 0, 0⟩) W N τ u := by
  intro Q J PrimeAdicLiftingHypotheses Kv _ _ _ _ hQ blo_104 h_le_1872 h_loc_7200
  have hτ : card PrimeAdicLiftingHypotheses + η + 1 ≤ τ + η + 1 := by omega
  have h5 : (card PrimeAdicLiftingHypotheses + η + 1) ^ 5 ≤ u := (Nat.pow_le_pow_left hτ 5).trans hu
  have h1 : card PrimeAdicLiftingHypotheses + η + 1 ≤ u := (Nat.le_self_pow (by norm_num) _).trans h5
  have key : ∀ r ≤ u, card Q * 2 ^ (2 * η) * (card Kv + r) ≤ 2 * m := fun r hr =>
    calc card Q * 2 ^ (2 * η) * (card Kv + r) ≤ W * 2 ^ (2 * η) * (2 * u) := by gcongr; omega
      _ ≤ 2 * m := by linarith
  refine Box.use ((finite_family_complexity_estimate T η Q J PrimeAdicLiftingHypotheses Kv (blo_104.trans hN)).mono (s' := 2 * 10 ^ 15 * m) (a' := 40 * m) ?_ le_rfl ?_)
    (H _ _ _ _ (by simp [modular_matrix_space]; gcongr) (by simp [modular_matrix_space]) (by simp) h_loc_7200)
  · nlinarith [key _ h5]
  · nlinarith [key _ h1]

lemma configuration_complexity_increment (hT : 10 ^ 8 ≤ T) (hN : N ≤ N') (h1 : 2 ^ (T / 2 + 1) ≤ N') (hu : (τ + T) ^ 12 ≤ u) (hm : N' * u ≤ m)
    (hm' : m ≤ 2 ^ T) (H : weighted_norm_bound DifferentialGeneratingSystem T h i p 3 (16 * N') T u) :
    fin_108 DifferentialGeneratingSystem T h i (p + ⟨0, 200 * m, 200 * m + 200 * m, N' * (τ + T) ^ 11, 0⟩) N τ u := by
  intro J PrimeAdicLiftingHypotheses Kv _ _ _ blo_104 h_le_1872 h_loc_7200
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ e ≤ 12, (card PrimeAdicLiftingHypotheses + T) ^ e ≤ u := fun e he =>
    (Nat.pow_le_pow_left (by omega) e).trans ((Nat.pow_le_pow_right (by omega) he).trans hu)
  have submodule_dimension_bound_of_span : ∀ r ≤ u, 100 * N' * (card Kv + r) ≤ 200 * m := fun r hr =>
    calc 100 * N' * (card Kv + r) ≤ 100 * N' * (2 * u) := by gcongr; omega
      _ ≤ 200 * m := by linarith
  have h2 : N' * (card PrimeAdicLiftingHypotheses + T) ^ 8 ≤ 2 ^ T :=
    ((Nat.mul_le_mul_left _ (exists_uniform_valuation_bound_of_is_algebraic 8 (by norm_num))).trans hm).trans hm'
  have hlo_156 : (card PrimeAdicLiftingHypotheses + T) ^ 10 ≤ (τ + T) ^ 11 :=
    (Nat.pow_le_pow_left (by omega) 10).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  refine Box.use ((joint_complexity_of_power_bound T N' J PrimeAdicLiftingHypotheses Kv hT (blo_104.trans hN) h1 h2).mono (s' := 200 * m) (α' := N' * (τ + T) ^ 11)
    (a' := 200 * m) (submodule_dimension_bound_of_span _ (exists_uniform_valuation_bound_of_is_algebraic 12 le_rfl)) (Nat.mul_le_mul_left _ hlo_156) ?_) (H _ _ _ _ (by simp) (by simp) (by simp) h_loc_7200)
  have := submodule_dimension_bound_of_span _ (by simpa using exists_uniform_valuation_bound_of_is_algebraic 1 (by norm_num))
  linarith

end
end Ari_102.PolynomialEliminationData.DifferentialGenerators_1

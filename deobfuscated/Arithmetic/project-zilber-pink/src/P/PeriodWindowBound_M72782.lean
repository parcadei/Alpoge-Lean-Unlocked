module
public import P.IntervalIndexUnique_M35480

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped BigOperators
namespace com_125
open Ari_102 MeasureTheory

theorem period_window_bound {σ : Type} [Fintype σ] {g : FiniteSetWithZeroAndFinset} {L : ℕ} (exists_common_period_mod_ideal : σ → Tow_100 g L) (iA is_term_binary_apply : σ → ℕ)
    (hK : g.K ≤ 2 * L) (hL : ∀ α, L ≤ iA α ∧ iA α ≤ is_term_binary_apply α ∧ is_term_binary_apply α ≤ g.K)
    (h1 : ∀ α i, iA α ≤ i → i < is_term_binary_apply α → (exists_common_period_mod_ideal α).exists_common_period_mod_ideal i = 1) (h0 : ∀ α i, is_term_binary_apply α ≤ i → (exists_common_period_mod_ideal α).exists_common_period_mod_ideal i = 0)
    {r : σ → ℝ} {F : σ → ℝ → ℝ} {m c M j₀ vr w a infinite_place_bounds_1 B top ϑ : ℝ}
    (hD : ∀ α, IntegralTailHypotheses (r α) (exists_common_period_mod_ideal α).n (F α) (exists_common_period_mod_ideal α).real_scale_1 m c M j₀ vr a top)
    (h_loc_306 : vr = Real.exp (L * g.η)) (degree_budget : j₀ = g.β * vr) (hH : ∀ α, r α * a = g.β * Real.exp (is_term_binary_apply α * g.η))
    (hw : 0 < w) (hm : 0 < m) (ha : a = m ^ 2 * w) (h_ne_zero_697 : 0 ≤ infinite_place_bounds_1) (h_arg_4729 : infinite_place_bounds_1 * j₀ / w ≤ 1) (hB : 0 ≤ B)
    (hF : ∀ μ, 2 * j₀ ≤ μ → (∑ α, r α) * infinite_place_bounds_1 * real_measure_profile (μ / w) - Fintype.card σ * B ≤
      ∑ α, r α * F α (r α * μ))
    (ht : ∀ μ, 2 * j₀ ≤ μ → ∑ α, r α * (exists_common_period_mod_ideal α).real_scale_1 (r α * μ) ≤
      (∑ α, r α) * infinite_place_bounds_1 * real_measure_profile (μ / w) + Fintype.card σ * B)
    (hn : ∑ α, r α * ((exists_common_period_mod_ideal α).n : ℝ) ≤ 4 * (∑ α, r α) * infinite_place_bounds_1 + Fintype.card σ * B)
    (Ps : Finset Nat.Primes) (hP : ∀ P ∈ Ps, ∀ α, 4 * (r α * a) / (P : ℕ) ≤ g.β * Real.exp (iA α * g.η))
    (theta_pos_1 : 0 ≤ ϑ) (s : σ → Nat.Primes → ℝ)
    (hs : ∀ α, ∀ P ∈ Ps, s α P = depth (F α) (exists_common_period_mod_ideal α).real_scale_1 j₀ vr (r α * a / (P : ℕ)) ∨
      (s α P = 0 ∧ depth (F α) (exists_common_period_mod_ideal α).real_scale_1 j₀ vr (r α * a / (P : ℕ)) ≤ ϑ)) :
    (∑ α, r α) * infinite_place_bounds_1 * a * ∑ P ∈ Ps, Real.log (P : ℕ) *
        (prime_scale_1 (m ^ 2 / (P : ℕ)) / m ^ 2 -
          prime_scale_1 (vr * m ^ 2 / (P : ℕ)) / (vr * m ^ 2)) -
      ∑ P ∈ Ps, Real.log (P : ℕ) * (∑ α, (4 * (exists_common_period_mod_ideal α).n * (g.β * Real.exp (iA α * g.η)) / (P : ℕ) +
          ϑ * Real.log (r α * a / g.β) + 4 * g.η * s α P * (g.K * g.η)) +
        Fintype.card σ * (2 * B + 100) * a / (P : ℕ)) ≤
    ∑ P ∈ Ps, Real.log (P : ℕ) * ∑ α, ((g.rank_one_bounds_of_indices (iA α) (is_term_binary_apply α)).local_exponent_sum_sub_correction (r α * a) (s α P) (P : ℕ) +
      ((exists_common_period_mod_ideal α).rank_one_bounds_1 (iA α)).local_exponent_sum_sub_correction (g.β * Real.exp (iA α * g.η)) (s α P) (P : ℕ) -
      s α P * Real.log (P : ℕ)) := by
  have hper : ∀ P ∈ Ps, (∑ α, r α) * infinite_place_bounds_1 * a *
        (prime_scale_1 (m ^ 2 / (P : ℕ)) / m ^ 2 -
          prime_scale_1 (vr * m ^ 2 / (P : ℕ)) / (vr * m ^ 2)) -
      ((∑ α, (4 * (exists_common_period_mod_ideal α).n * (g.β * Real.exp (iA α * g.η)) / (P : ℕ) +
          ϑ * Real.log (r α * a / g.β) + 4 * g.η * s α P * (g.K * g.η))) +
        Fintype.card σ * (2 * B + 100) * a / (P : ℕ)) ≤
      ∑ α, ((g.rank_one_bounds_of_indices (iA α) (is_term_binary_apply α)).local_exponent_sum_sub_correction (r α * a) (s α P) (P : ℕ) +
        ((exists_common_period_mod_ideal α).rank_one_bounds_1 (iA α)).local_exponent_sum_sub_correction (g.β * Real.exp (iA α * g.η)) (s α P) (P : ℕ) -
        s α P * Real.log (P : ℕ)) := by
    intro P hPs
    have hP2 : 2 ≤ (P : ℕ) := P.2.two_le
    have h_lt_117 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast (show 0 < (P : ℕ) by omega)
    have hI := integral_tail_weight_estimate (n := fun α => ((exists_common_period_mod_ideal α).n : ℝ)) (t := fun α => (exists_common_period_mod_ideal α).real_scale_1)
      hD hw hm ha h_ne_zero_697 h_arg_4729 hB hF ht hn h_lt_117
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun α _ => tower_cutoff_of_indicator_steps (exists_common_period_mod_ideal α) hK (hL α).1 (hL α).2.1
      (hL α).2.2 (h1 α) (h0 α) (hD α) h_loc_306 degree_budget (hH α) hP2 (hP P hPs α) theta_pos_1 (hs α P hPs))
    have hsplit : ∀ (f x : σ → ℝ), ∑ α, (f α - x α) = ∑ α, f α - ∑ α, x α :=
      fun f x => Finset.sum_sub_distrib _ _
    have key : ∑ α, ((∫ μ in Set.Ioc 0 (r α * a / (P : ℕ)), depth (F α) (exists_common_period_mod_ideal α).real_scale_1 j₀ vr μ / μ) -
          4 * (exists_common_period_mod_ideal α).n * (g.β * Real.exp (iA α * g.η)) / (P : ℕ) - ϑ * Real.log (r α * a / g.β) -
          4 * g.η * s α P * (g.K * g.η)) =
        ∑ α, (∫ μ in Set.Ioc 0 (r α * a / (P : ℕ)), depth (F α) (exists_common_period_mod_ideal α).real_scale_1 j₀ vr μ / μ) -
          ∑ α, (4 * (exists_common_period_mod_ideal α).n * (g.β * Real.exp (iA α * g.η)) / (P : ℕ) +
          ϑ * Real.log (r α * a / g.β) + 4 * g.η * s α P * (g.K * g.η)) := by
      rw [← hsplit]
      refine Finset.sum_congr rfl fun α _ => ?_
      ring
    linarith
  have h_loc_3471 := Finset.sum_le_sum (fun P hPs => mul_le_mul_of_nonneg_left (hper P hPs)
    (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le : (1 : ℝ) ≤ ((P : ℕ) : ℝ))))
  refine le_trans (le_of_eq ?_) h_loc_3471
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  ring

end com_125

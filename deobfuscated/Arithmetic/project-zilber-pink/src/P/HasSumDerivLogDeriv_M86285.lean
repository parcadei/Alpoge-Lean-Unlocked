import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015
import P.ExistsUniformLatticeSumBound_M67446
import P.AnalyticOrderNeTop_M08201
import P.ZeroCountGrowthBound_M39571
import P.SummableWeightedInversePowers_M57780
import P.NormDerivLogDerivAddSumLe_M78285

namespace Deduction_1
namespace Core
namespace is_admissible_height_set

open Complex Filter Topology Metric

theorem has_sum_deriv_log_deriv (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : complex_exponential_condition F) (s : ℂ)
    (hs : F s ≠ 0) :
    HasSum (fun ρ : {ρ : ℂ // F ρ = 0} => -((analyticOrderNatAt F (ρ : ℂ) : ℂ) / (s - ρ) ^ 2))
      (deriv (logDeriv F) s) := by
  classical
  obtain ⟨δ, hδ, h_loc_19958⟩ : ∃ δ > 0, ∀ z : ℂ, dist z s < δ → F z ≠ 0 :=
    Metric.eventually_nhds_iff.1 (hF.continuous.continuousAt.eventually_ne hs)
  have h_le_8549 : ∀ ρ : {ρ : ℂ // F ρ = 0}, δ ≤ ‖s - (ρ : ℂ)‖ := by
    intro ρ
    by_contra h
    apply h_loc_19958 ρ _ ρ.2
    rw [dist_eq_norm, norm_sub_rev]
    exact not_le.1 h
  obtain ⟨K, hK⟩ := zero_count_growth_bound F hF hG s hs
  have h_loc_6368 : Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
      (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ))) := by
    refine summable_weighted_inverse_powers (fun ρ : {ρ : ℂ // F ρ = 0} => (ρ : ℂ))
      (fun ρ => (analyticOrderNatAt F (ρ : ℂ) : ℝ)) (fun _ => Nat.cast_nonneg _) K ?_
    intro R hR T hT
    have key := hK R hR (T.map ⟨Subtype.val, Subtype.val_injective⟩) (by
      intro ρ hρ
      rw [Finset.mem_map] at hρ
      obtain ⟨a, ha, rfl⟩ := hρ
      exact ⟨a.2, hT a ha⟩)
    rw [Finset.sum_map] at key
    exact key
  have h_lt_213 : 0 < (1 + ‖s‖) / δ + 1 := by positivity
  have hbound : ∀ ρ : {ρ : ℂ // F ρ = 0},
      ‖-((analyticOrderNatAt F (ρ : ℂ) : ℂ) / (s - ρ) ^ 2)‖ ≤
        ((1 + ‖s‖) / δ + 1) ^ 2 *
          ((analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ))) := by
    intro ρ
    obtain ⟨d, h_arg_11332⟩ : ∃ d, d = ‖s - (ρ : ℂ)‖ := ⟨_, rfl⟩
    have hd : δ ≤ d := h_arg_11332 ▸ h_le_8549 ρ
    have h_loc_9470 : 0 < d := lt_of_lt_of_le hδ hd
    have h_le_1071 : ‖(ρ : ℂ)‖ ≤ ‖s‖ + d := by
      have h0 := norm_sub_norm_le (ρ : ℂ) s
      rw [norm_sub_rev] at h0
      linarith
    have h1 : 1 + ‖(ρ : ℂ)‖ ≤ ((1 + ‖s‖) / δ + 1) * d := by
      have h2 : (1 + ‖s‖) ≤ (1 + ‖s‖) / δ * d := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
        exact mul_le_mul_of_nonneg_left hd (by positivity)
      nlinarith
    have h_lt_1342 : 0 < 1 + ‖(ρ : ℂ)‖ := by positivity
    have h_loc_10152 : ((1 + ‖(ρ : ℂ)‖) ^ 2)⁻¹ ≤ (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ)) := by
      have h2 : (1 + ‖(ρ : ℂ)‖) ^ (-(2 : ℝ)) ≤ (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg (ρ : ℂ)]) (by norm_num)
      rwa [Real.rpow_neg h_lt_1342.le, Real.rpow_two] at h2
    have hinv : (d ^ 2)⁻¹ ≤ ((1 + ‖s‖) / δ + 1) ^ 2 * ((1 + ‖(ρ : ℂ)‖) ^ 2)⁻¹ := by
      have e : (d ^ 2)⁻¹ = ((1 + ‖s‖) / δ + 1) ^ 2 * ((((1 + ‖s‖) / δ + 1) * d) ^ 2)⁻¹ := by
        rw [mul_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 h_lt_213.ne'), one_mul]
      rw [e]
      gcongr
    rw [norm_neg, norm_div, norm_pow, Complex.norm_natCast, div_eq_mul_inv, ← h_arg_11332]
    have hn : (0 : ℝ) ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ) := Nat.cast_nonneg _
    calc (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (d ^ 2)⁻¹
        ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ) *
            (((1 + ‖s‖) / δ + 1) ^ 2 * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ))) := by
          gcongr
          exact hinv.trans (by gcongr)
      _ = _ := by ring
  have h_loc_16559 : Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
      -((analyticOrderNatAt F (ρ : ℂ) : ℂ) / (s - ρ) ^ 2)) :=
    Summable.of_norm_bounded (h_loc_6368.mul_left _) hbound
  have bracket_cartan_lowering := h_loc_16559.hasSum
  let T : ℕ → Finset ℂ := fun n => (finite_zeros_closed_ball F hF s hs s n).toFinset
  have hT : ∀ n ρ, ρ ∈ T n ↔ F ρ = 0 ∧ ‖ρ - s‖ ≤ n := fun n ρ => by simp [T]
  let u : ℕ → Finset {ρ : ℂ // F ρ = 0} := fun n => (T n).subtype (fun z => F z = 0)
  have h_mono_10 : Monotone u := by
    intro m n hmn ρ hρ
    simp only [u, Finset.mem_subtype] at hρ ⊢
    rw [hT] at hρ ⊢
    exact ⟨hρ.1, hρ.2.trans (by exact_mod_cast hmn)⟩
  have h_loc_24206 : Tendsto u atTop atTop := by
    apply tendsto_atTop_finset_of_monotone h_mono_10
    intro ρ
    obtain ⟨n, hn⟩ := exists_nat_ge ‖(ρ : ℂ) - s‖
    refine ⟨n, ?_⟩
    simp only [u, Finset.mem_subtype]
    rw [hT]
    exact ⟨ρ.2, hn⟩
  have h_mem_1712 : ∀ n, ∑ b ∈ u n, -((analyticOrderNatAt F (b : ℂ) : ℂ) / (s - b) ^ 2) =
      -∑ ρ ∈ T n, (analyticOrderNatAt F ρ : ℂ) / (s - ρ) ^ 2 := by
    intro n
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_subtype_of_mem (fun z => -((analyticOrderNatAt F z : ℂ) / (s - z) ^ 2))
      (fun z hz => ((hT n z).1 hz).1)
  have h_ne_77 : Tendsto (fun n => ∑ b ∈ u n, -((analyticOrderNatAt F (b : ℂ) : ℂ) / (s - b) ^ 2))
      atTop (𝓝 (∑' ρ : {ρ : ℂ // F ρ = 0}, -((analyticOrderNatAt F (ρ : ℂ) : ℂ) / (s - ρ) ^ 2))) :=
    (show Tendsto (fun v : Finset {ρ : ℂ // F ρ = 0} =>
        ∑ b ∈ v, -((analyticOrderNatAt F (b : ℂ) : ℂ) / (s - b) ^ 2)) atTop _ from bracket_cartan_lowering).comp h_loc_24206
  have h_loc_15268 : Tendsto (fun n => ∑ b ∈ u n, -((analyticOrderNatAt F (b : ℂ) : ℂ) / (s - b) ^ 2))
      atTop (𝓝 (deriv (logDeriv F) s)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R₀, hR₀⟩ := norm_deriv_log_deriv_add_sum_le F hF hG s hs (ε / 2) (by positivity)
    refine ⟨⌈R₀⌉₊, fun n hn => ?_⟩
    have hR : R₀ ≤ (n : ℝ) := (Nat.le_ceil R₀).trans (by exact_mod_cast hn)
    have key := hR₀ n hR (T n) (hT n)
    rw [dist_eq_norm, h_mem_1712, show ∀ a b : ℂ, -a - b = -(b + a) from fun a b => by ring, norm_neg]
    linarith
  rw [← tendsto_nhds_unique h_ne_77 h_loc_15268]
  exact bracket_cartan_lowering

end is_admissible_height_set
end Core
end Deduction_1

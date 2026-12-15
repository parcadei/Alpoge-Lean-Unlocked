module
public import P.UltrafilterScaleOfBounds_M44372
public import P.GaloisMeasureCondition_M45469
public import P.ParameterBoundMono_M84546
public import P.ExistsMeasureProfileDecomposition_M36386
public import P.BaseChangeBoundMono_M14498

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field com_125.ValuativeRankOneBounds

namespace FieldVolumeBounds

private theorem exists_finite_index_families {g : FiniteSetWithZeroAndFinset} {L : ℕ} (t : Tow_100 g L) {n' : ℕ} (hn : t.n ≤ n') :
    ∃ p : ℕ → ℝ, Monotone p ∧ (∀ d, g.β ≤ p d) ∧ (∀ d, p d ≤ g.ball_scale_bound L) ∧
      t.measure_profile L = ∑ d ∈ Finset.range n', bal_100 (d + 1) (Set.Ioc (p d) (p (d + 1))) := by
  by_cases hL : L ≤ g.K
  · obtain ⟨p, hmono, hβ, hi, -, hsum⟩ := t.exists_measure_profile_decomposition hn hL
    refine ⟨p, hmono, hβ, fun d => ?_, hsum⟩
    obtain ⟨i, h_loc_23611, hpi⟩ := hi d
    rw [hpi, FiniteSetWithZeroAndFinset.ball_scale_bound, FiniteSetWithZeroAndFinset.finite_ball_bound]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast h_loc_23611) g.inv_sq_pos.le)) g.beta_condition.le
  · push_neg at hL
    have h0 : t.exists_common_period_mod_ideal 0 = 0 := by rw [← t.flat g.K hL]; exact t.zero g.K le_rfl
    have house_zero_2 : ∀ i, t.exists_common_period_mod_ideal i = 0 := fun i => Nat.le_zero.mp (h0 ▸ t.anti (Nat.zero_le i))
    let t0 : Tow_100 g 0 :=
      ⟨fun _ => 0, fun _ _ _ => le_rfl, fun i hi => absurd hi (Nat.not_lt_zero i), fun _ _ => rfl⟩
    obtain ⟨p, hmono, hβ, hi, -, hsum⟩ :=
      t0.exists_measure_profile_decomposition (n' := n') (Nat.zero_le _) (Nat.zero_le _)
    refine ⟨p, hmono, hβ, fun d => ?_, ?_⟩
    · obtain ⟨i, mul_vec_mem_kernel, hpi⟩ := hi d
      have h_loc_1735 : i = 0 := by omega
      subst h_loc_1735
      rw [hpi, FiniteSetWithZeroAndFinset.ball_scale_bound, FiniteSetWithZeroAndFinset.finite_ball_bound]
      simp only [CharP.cast_eq_zero, zero_mul, Real.exp_zero, mul_one]
      exact le_mul_of_one_le_right g.beta_condition.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg L) g.inv_sq_pos.le))
    · rw [← hsum]
      funext m μ
      simp [Tow_100.measure_profile, Tow_100.linear_functional_bound_of_thresholds, house_zero_2]

end FieldVolumeBounds

theorem exists_uniform_tower_constants (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hW : galois_measure_condition_1 L) :
    ∃ κ : ℕ, 10 ≤ κ ∧
    ∀ (w : FlatUltrafilterModel L) (ω : indexed_polynomial_family_parameter_condition) (β : L ≃ₐ[ℚ] L) (g : FiniteSetWithZeroAndFinset) (Lp m h k Y q : ℕ) [NeZero q] (ℓ S G wd : ℝ)
      (t : Tow_100 g Lp),
      w.local_ball_estimate κ ω g Lp m h k Y ℓ S G wd → t.n ≤ 2 * m → polynomial_scale_bound κ ω m ℓ S wd (2 * m) q →
      w.BaseChangeCompatibility ω S (2 * m) (fun (_ : Nat.Primes) (_ : Unit) => t.measure_profile Lp) β (fun _ => q) (m * wd)
        ((m : ℝ) ^ 38)⁻¹ := by
  obtain ⟨c, hc⟩ := com_125.Field.Quantitative_1.exists_galois_measure_exponent L hW
  refine ⟨c + 31, by omega, ?_⟩
  intro w ω β g Lp m h k Y q inst ℓ S G wd t hR height_comparison_of_auxiliary_hypotheses hB
  obtain ⟨p, hmono, h_loc_18879, hpj, hsum⟩ := FieldVolumeBounds.exists_finite_index_families t height_comparison_of_auxiliary_hypotheses
  have h_mem_738 : c ≤ c + 31 := by omega
  have hm : (10 : ℝ) ^ 6 ≤ m := hR.1.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have hmN : 1 ≤ m := by exact_mod_cast hm1
  have hS1 : (1 : ℝ) ≤ S := le_trans (by norm_num) hR.1.ultrafilter_scale_of_bounds.1
  have h_loc_8925 : (m : ℝ) ^ (40 * (c + 31)) ≤ S := hR.1.bound_refl
  have h_ne_zero_134 : (0 : ℝ) ≤ ℓ := le_trans (by norm_num) hR.1.log_bound_3
  have h_le_3233 : ℓ ≤ m := by
    have h_loc_8110 : (1 : ℝ) ≤ 200 * ℓ := by linarith [hR.1.log_bound_3]
    calc ℓ ≤ 200 * ℓ := by linarith
      _ ≤ (200 * ℓ) ^ (c + 31) := le_self_pow₀ h_loc_8110 (by omega)
      _ ≤ m := hR.1.log_sum_identity
  have hpr : 1 ≤ g.finite_ball_bound Lp := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg Lp) g.inv_sq_pos.le)
  have hX1 : 1 ≤ S * g.finite_ball_bound Lp := one_le_mul_of_one_le_of_one_le hS1 hpr
  have h_loc_2517 : S ^ (c + 31) ≤ g.β :=
    le_trans (pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_right (by linarith) hpr) _) hR.1.finite_sum_log_bound
  have h_le_1699 : 1 ≤ g.β := le_trans (one_le_pow₀ hS1) h_loc_2517
  have h_loc_16951 : g.β ≤ g.ball_scale_bound Lp := le_mul_of_one_le_right (by linarith) hpr
  have h_le_3105 : ∀ e ≤ 40 * (c + 31) + 2, g.ball_scale_bound Lp * (m : ℝ) ^ e ≤ wd := fun e he =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm1 he) (by linarith)) hR.1.half_le_step
  have h_le_538 : g.ball_scale_bound Lp ≤ wd := by simpa using h_le_3105 0 (Nat.zero_le _)
  have h_loc_16581 : 1 ≤ wd := by linarith
  have par_101 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
  have h_le_6164 : wd ≤ 4 * ((m : ℝ) ^ 2 * wd) := by nlinarith
  have hA1 : 1 ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by nlinarith
  have h_mem_2162 : ∀ d, p d * S ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := fun d =>
    mul_le_mul_of_nonneg_right ((hpj d).trans (h_le_538.trans h_le_6164)) (by linarith)
  have hp0 : ∀ d, 0 ≤ p d := fun d => by linarith [h_loc_18879 d]
  have h_loc_1478 : ∀ d, (p d * S) ^ c ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 31) := fun d =>
    (pow_le_pow_left₀ (mul_nonneg (hp0 d) (by linarith)) (h_mem_2162 d) c).trans (pow_le_pow_right₀ hA1 h_mem_738)
  obtain ⟨P0, hP0⟩ : ω.S.Nonempty := by
    by_contra eva_108
    rw [Finset.not_nonempty_iff_eq_empty] at eva_108
    have h1 := ω.sum_fiber_eq_sum_sigma
    rw [eva_108, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have h_loc_4052 : (0 : ℝ) < (P0 : ℕ) := by exact_mod_cast P0.2.pos
  have h_loc_12612 : (Y : ℝ) ≤ (P0 : ℕ) := by exact_mod_cast (hR.1.thin P0 hP0).1.le
  have h_le_6454 : (1 : ℝ) ≤ Y := le_trans (one_le_pow₀ hA1) hR.1.scale_le
  have tan_101 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have thr_100 : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 40 := pow_le_pow_right₀ hm1 (by norm_num)
  have h_loc_3603 : Real.log q ≤ (m : ℝ) ^ 3 := by
    have h_le_7047 : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ h_ne_zero_134 h_le_3233 2
    calc Real.log q ≤ m * ℓ ^ 2 := hB.2
      _ ≤ m * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h_le_7047 (by linarith)
      _ = (m : ℝ) ^ 3 := by ring
  have h_loc_15729 : (m : ℝ) ^ 3 ≤ S := le_trans (pow_le_pow_right₀ hm1 (by omega)) h_loc_8925
  have h_le_2782 : 4 * S ^ 20 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 31) := by
    have h_loc_6700 : (0 : ℝ) ≤ S ^ 20 := by positivity
    have h4 : 4 * S ^ 20 ≤ (4 * S) ^ 20 := by rw [mul_pow]; nlinarith
    have hmw : 1 ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le par_101 h_loc_16581
    have h_le_1609 : 4 * S ≤ 4 * ((m : ℝ) ^ 2 * wd) * S :=
      calc 4 * S = 4 * 1 * S := by ring
        _ ≤ 4 * ((m : ℝ) ^ 2 * wd) * S :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmw (by norm_num)) (by linarith)
    exact h4.trans ((pow_le_pow_left₀ (by linarith) h_le_1609 20).trans (pow_le_pow_right₀ hA1 (by omega)))
  have h_loc_8207 : ∑ d ∈ Finset.range (2 * m), p (d + 1) * ((m : ℝ) ^ 40) ^ c ≤
      g.ball_scale_bound Lp * (m : ℝ) ^ (40 * c + 2) := by
    have h_loc_6888 : (2 : ℝ) * m ≤ (m : ℝ) ^ 2 := by nlinarith
    calc ∑ d ∈ Finset.range (2 * m), p (d + 1) * ((m : ℝ) ^ 40) ^ c
        ≤ ∑ _d ∈ Finset.range (2 * m), g.ball_scale_bound Lp * (m : ℝ) ^ (40 * c) := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [← pow_mul]
          exact mul_le_mul_of_nonneg_right (hpj _) (by positivity)
      _ = g.ball_scale_bound Lp * ((2 * (m : ℝ)) * (m : ℝ) ^ (40 * c)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ g.ball_scale_bound Lp * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * c)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_loc_6888 (by positivity)) (by linarith)
      _ = g.ball_scale_bound Lp * (m : ℝ) ^ (40 * c + 2) := by ring
  rw [hsum]
  refine com_125.Field.Quantitative_1.FlatUltrafilterModel.BaseChangeCompatibility.base_change_bound_mono (hc w ω β S G ((m : ℝ) ^ 40) Y (2 * m) q p hR.ultrafilter_scale_of_bounds ?_ ?_ ?_ ?_ ?_ (by omega) ?_
    ?_ (fun d _ => hmono (Nat.le_succ d)) ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_
  ·
    exact hR.2.2.trans (h_le_3233.trans (le_self_pow₀ hm1 (by norm_num)))
  ·
    exact le_trans (by norm_num) (le_trans hm (le_self_pow₀ hm1 (by norm_num)))
  ·
    rw [← pow_mul]
    exact le_trans (pow_le_pow_right₀ hm1 (by omega)) h_loc_8925
  ·
    exact FlatUltrafilterModel.parameter_size_condition.mono (w := w) (inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 h_mem_738)) hR.2.1
  ·
    have h_lt_248 : Real.log (2 * Y) ≤ 2 * m := by
      have hl : Real.log (2 * Y) ≤ Real.log (2 * (P0 : ℕ)) :=
        Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) h_loc_4052.ne'] at hl
      have := Real.log_two_lt_d9
      linarith [hR.1.log_prime_pow_le_sq P0 hP0]
    push_cast
    calc 2 * (m : ℝ) * Real.log (2 * Y) ≤ 2 * m * (2 * m) :=
          mul_le_mul_of_nonneg_left h_lt_248 (by linarith)
      _ ≤ (m : ℝ) ^ 3 := by nlinarith
      _ ≤ (m : ℝ) ^ 40 := thr_100
  ·
    push_cast
    have : (m : ℝ) ^ 2 ≤ S := le_trans (pow_le_pow_right₀ hm1 (by omega)) h_loc_8925
    nlinarith
  ·
    exact h_le_1699.trans (h_loc_18879 0)
  ·
    intro d _
    have hpd : 0 < p d := by linarith [h_loc_18879 d]
    have log_height_rat_cast_le_1 : S * p (d + 1) / p d ≤ S * g.finite_ball_bound Lp := by
      rw [div_le_iff₀ hpd]
      have h1 : p (d + 1) ≤ g.finite_ball_bound Lp * p d :=
        calc p (d + 1) ≤ g.ball_scale_bound Lp := hpj _
          _ = g.β * g.finite_ball_bound Lp := rfl
          _ ≤ p d * g.finite_ball_bound Lp := mul_le_mul_of_nonneg_right (h_loc_18879 d) (by linarith)
          _ = g.finite_ball_bound Lp * p d := mul_comm _ _
      calc S * p (d + 1) ≤ S * (g.finite_ball_bound Lp * p d) := mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = S * g.finite_ball_bound Lp * p d := by ring
    calc (S * p (d + 1) / p d) ^ c ≤ (S * g.finite_ball_bound Lp) ^ c :=
          pow_le_pow_left₀ (div_nonneg (mul_nonneg (by linarith) (hp0 _)) hpd.le) log_height_rat_cast_le_1 c
      _ ≤ (S * g.finite_ball_bound Lp) ^ (c + 31) := pow_le_pow_right₀ hX1 h_mem_738
      _ ≤ g.β := hR.1.finite_sum_log_bound
      _ ≤ p d := h_loc_18879 d
  ·
    exact (h_loc_1478 _).trans hR.1.scale_le
  ·
    exact (h_loc_1478 _).trans hR.1.log_parameter_le
  ·
    calc (Y : ℝ) ^ (2 * m) * (p (2 * m) * S) ^ c
        ≤ ((P0 : ℕ) : ℝ) ^ (2 * m) * (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 31) :=
          mul_le_mul (pow_le_pow_left₀ (by linarith) h_loc_12612 _) (h_loc_1478 _)
            (pow_nonneg (mul_nonneg (hp0 _) (by linarith)) _) (by positivity)
      _ ≤ q := hB.1 P0 hP0
  ·
    calc (q : ℝ) = Real.exp (Real.log q) := (Real.exp_log tan_101).symm
      _ ≤ Real.exp ((m : ℝ) ^ 40) := Real.exp_le_exp.mpr (h_loc_3603.trans thr_100)
  ·
    intro _
    refine ⟨?_, fun P hP => ?_⟩
    · have hd : (Fintype.card w.D : ℝ) ≤ m := w.card_domain_le_bound.trans (hR.2.2.trans h_le_3233)
      have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
      have h_lt_1202 : 0 ≤ Real.log q := Real.log_nonneg tangent_size_one_of_height_axioms
      calc (Fintype.card w.D : ℝ) * Real.log q ≤ m * (m : ℝ) ^ 3 :=
            mul_le_mul hd h_loc_3603 h_lt_1202 (by positivity)
        _ = (m : ℝ) ^ 4 := by ring
        _ ≤ S := le_trans (pow_le_pow_right₀ hm1 (by omega)) h_loc_8925
    calc 4 * ((P : ℕ) : ℝ) ^ (2 * m) * S ^ 20 = ((P : ℕ) : ℝ) ^ (2 * m) * (4 * S ^ 20) := by ring
      _ ≤ ((P : ℕ) : ℝ) ^ (2 * m) * (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 31) :=
          mul_le_mul_of_nonneg_left h_le_2782 (by positivity)
      _ ≤ q := hB.1 P hP
  ·
    calc ∑ d ∈ Finset.range (2 * m), p (d + 1) * ((m : ℝ) ^ 40) ^ c
        ≤ g.ball_scale_bound Lp * (m : ℝ) ^ (40 * c + 2) := h_loc_8207
      _ ≤ wd := h_le_3105 _ (by omega)
      _ ≤ 4 * ((m : ℝ) ^ 2 * wd) := h_le_6164
      _ ≤ (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
      _ ≤ G := hR.1.fourth_pow_le_power
  ·
    have h_loc_23704 : S ^ 30 ≤ g.ball_scale_bound Lp :=
      ((pow_le_pow_right₀ hS1 (by omega)).trans h_loc_2517).trans h_loc_16951
    have hj1 : g.ball_scale_bound Lp ≤ g.ball_scale_bound Lp * (m : ℝ) ^ (40 * c + 2) :=
      le_mul_of_one_le_right (by linarith) (one_le_pow₀ hm1)
    calc ∑ d ∈ Finset.range (2 * m), p (d + 1) * ((m : ℝ) ^ 40) ^ c + S ^ 30
        ≤ 2 * (g.ball_scale_bound Lp * (m : ℝ) ^ (40 * c + 2)) := by linarith
      _ ≤ m * (g.ball_scale_bound Lp * (m : ℝ) ^ (40 * c + 2)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = g.ball_scale_bound Lp * (m : ℝ) ^ (40 * c + 3) := by ring
      _ ≤ wd := h_le_3105 _ (by omega)
      _ ≤ m * wd := le_mul_of_one_le_left (by linarith) hm1
  ·
    push_cast
    have h_loc_19961 : (0 : ℝ) < (m : ℝ) ^ 38 := by positivity
    have h1 : 2 * (m : ℝ) / (m : ℝ) ^ 40 ≤ ((m : ℝ) ^ 38)⁻¹ / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num),
        show (m : ℝ) ^ 40 = (m : ℝ) ^ 38 * (m : ℝ) ^ 2 by ring, ← mul_assoc, inv_mul_cancel₀ h_loc_19961.ne',
        one_mul]
      nlinarith
    have h2 : 1 / S ≤ ((m : ℝ) ^ 38)⁻¹ / 2 := by
      have h_loc_18377 : (m : ℝ) ^ 39 ≤ S := le_trans (pow_le_pow_right₀ hm1 (by omega)) h_loc_8925
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      calc (1 : ℝ) * 2 ≤ m := by linarith
        _ = ((m : ℝ) ^ 38)⁻¹ * ((m : ℝ) ^ 38 * m) := by
          rw [← mul_assoc, inv_mul_cancel₀ h_loc_19961.ne', one_mul]
        _ = ((m : ℝ) ^ 38)⁻¹ * (m : ℝ) ^ 39 := by ring
        _ ≤ ((m : ℝ) ^ 38)⁻¹ * S := mul_le_mul_of_nonneg_left h_loc_18377 (by positivity)
    linarith

end com_125.Field.Quantitative_1

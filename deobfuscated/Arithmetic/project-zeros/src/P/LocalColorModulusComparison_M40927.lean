module

public import P.RationalUltrascale_M24752
public import P.IndependentPairApproximation_M17583
public import P.EntropyLeLogCardOfLoc_M03106
public import P.IndexedPresentationEstimate_M10356

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.PrimePowerMeasure_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable (w : com_125.FlatUltrafilterModel)

theorem local_color_modulus_comparison {sc : RationalUltrascale} {q q' : ℕ} [NeZero q] [NeZero q'] {a : ℕ → ℝ → ℝ≥0}
    (J : w.InvariantPairApproximation sc q a) (J' : w.InvariantPairApproximation sc q' a) {Δ : Type} [Fintype Δ] {c : characteristic_locus → Δ} (hc : Loc c)
    (hcard : (Fintype.card Δ : ℝ) ≤ Real.exp sc.T) {X' : characteristic_locus → ZMod q'} (hX' : siegel_uniformization_1 X')
    (h_cont_87 : Indep X' c) (κ : Δ → ℤ) {X : characteristic_locus → ZMod q} (hX : siegel_uniformization_1 X) {τ₀ : ℝ} (h_loc_6163 : τ₀ + sc.τ ≤ 1 / 2)
    (hpr : thi_100 (fun o => exists_uniform_adjoint_residual_bound X o ≠ κ (c o) + exists_uniform_adjoint_residual_bound X' o) ≤ τ₀) :
    dist (J.Y X ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction c) (J'.Y X' ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction c) ≤
      50 * sc.e + 4 * exists_uniform_approximation_exponent (τ₀ + sc.τ) sc.T := by
  have hτ : 0 < sc.τ := sc.tau_pos
  have h_ne_zero_449 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have h_loc_22551 : sc.ω.hol_101 (1 / 2) fun P =>
      dist (w.A.map_105 P (J.Y X) ⊞₂ w.A.map_105 P (witt_lift_matrix_condition w.A.toNormalizedMeasureAction c))
        (w.A.map_105 P (J'.Y X') ⊞₂ w.A.map_105 P (witt_lift_matrix_condition w.A.toNormalizedMeasureAction c)) ≤ 2 * sc.e + 4 * exists_uniform_approximation_exponent (τ₀ + sc.τ) sc.T := by
    have n₁ : sc.ω.hol_101 sc.e _ := J.names X hX
    have n₂ : sc.ω.hol_101 sc.e _ := J'.names X' hX'
    refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω n₁ n₂)
      (by linarith [le_trans sc.linear_count_le_log_cube (one_div_le_one_div_of_le (by norm_num) sc.hundred_le_thirtieth_power)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have h_loc_19448 : (P : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.seven_le_mem P hP
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have h_le_6114 : sc.n * Real.log P ≤ sc.T :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 h_loc_19448) (Nat.cast_nonneg _)).trans sc.log_bound_eq
    obtain ⟨E', h_loc_19829, h_exists_54, hle_121, -⟩ := independent_shift_estimate hX' h_cont_87 (fun _ => (0 : ℤ)) (b := 0)
      (fun _ => by simp) ((P : ℕ) ^ sc.n)
    have h_loc_2278 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q' ≤ sc.τ / 10 := by
      rw [div_le_iff₀ h_ne_zero_449]
      push_cast
      have h_mem_1963 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_loc_19448 _
      linarith only [h_mem_1963, J'.hat]
    obtain ⟨E, h_loc_18443⟩ : ∃ E : characteristic_locus → ZMod ((P : ℕ) ^ sc.n),
        E = fun ω => E' ω + ((κ (c ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) := ⟨_, rfl⟩
    have h_loc_20222 := Indep.finite_polynomial_system_estimate h_loc_19829 h_exists_54 (fun d => Equiv.addRight ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n)))
    have h_loc_22855 : siegel_uniformization_1 E := by rw [h_loc_18443]; exact h_loc_20222.1
    have h_loc_13119 : modular_event_bound (sc.τ / 10) E (fun o => κ (c o) + exists_uniform_adjoint_residual_bound X' o) := by
      refine ⟨h_loc_22855, ?_⟩
      refine le_trans (ResidueSums.event_functional_mono (A := fun ω => E ω ≠ derivation_residue_set ((P : ℕ) ^ sc.n) (fun o => κ (c o) + exists_uniform_adjoint_residual_bound X' o) ω)
        (B := fun ω => E' ω ≠ derivation_residue_set ((P : ℕ) ^ sc.n) (exists_uniform_adjoint_residual_bound X') ω) fun ω hA hB => hA ?_) (by linarith)
      simp only [derivation_residue_set] at hB ⊢
      rw [h_loc_18443]
      beta_reduce
      rw [hB]
      push_cast
      ring
    obtain ⟨E₀, h_loc_16118⟩ := J.invariant_pair_prime_approximation w hX P hP
    have h_ne_zero_84 : modular_event_bound (sc.τ / 10 + τ₀) E₀ (fun o => κ (c o) + exists_uniform_adjoint_residual_bound X' o) := modular_event_bound.prime_power_lift_compatibility h_loc_16118 hpr
    have eva_108 : thi_100 (fun ω => E₀ ω ≠ E ω) ≤ τ₀ + sc.τ := (modular_event_bound.approximation_disagreement_bound h_ne_zero_84 h_loc_13119).trans (by linarith)
    have hcf := w.uniformization_error_bound P J.concatenate_intervals J.le_one (modular_event_bound.eventually_norm_sub_fderiv_le_second_variable h_loc_16118) h_loc_22855 eva_108 h_loc_6163 h_le_6114
    have h_loc_1873 : modular_event_bound sc.τ E' (exists_uniform_adjoint_residual_bound X') := ⟨h_loc_19829, by linarith⟩
    have d₁ := h₁ E₀ (modular_event_bound.mono h_loc_16118 (by linarith))
    have d₂ := h₂ E' h_loc_1873
    have hcone : w.con_100 P sc.n a E ⊞₂ witt_lift_matrix_condition (w.A.res P) c = w.con_100 P sc.n a E' ⊞₂ witt_lift_matrix_condition (w.A.res P) c := by
      simp only [FlatUltrafilterModel.con_100, dif_pos h7]
      rw [← (w.core P).map_valuation_matrix_of_loc hc, ← (w.core P).map_pair_add, ← (w.core P).map_pair_add]
      congr 1
      have hs := com_125.Cone.filtration_shift_eq (w.sys P h7) (fun d => ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n))) J.concatenate_intervals
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) h_loc_19829 h_exists_54
      simp only [one_smul] at hs
      rw [h_loc_18443]
      exact hs
    rw [residue_map_valuation_matrix P hc]
    calc dist (w.A.map_105 P (J.Y X) ⊞₂ witt_lift_matrix_condition (w.A.res P) c) (w.A.map_105 P (J'.Y X') ⊞₂ witt_lift_matrix_condition (w.A.res P) c)
        ≤ dist (w.A.map_105 P (J.Y X) ⊞₂ witt_lift_matrix_condition (w.A.res P) c) (w.con_100 P sc.n a E₀ ⊞₂ witt_lift_matrix_condition (w.A.res P) c) +
          dist (w.con_100 P sc.n a E₀ ⊞₂ witt_lift_matrix_condition (w.A.res P) c) (w.con_100 P sc.n a E ⊞₂ witt_lift_matrix_condition (w.A.res P) c) +
          dist (w.con_100 P sc.n a E ⊞₂ witt_lift_matrix_condition (w.A.res P) c) (w.A.map_105 P (J'.Y X') ⊞₂ witt_lift_matrix_condition (w.A.res P) c) :=
          dist_triangle4 _ _ _ _
      _ ≤ (sc.e + 0) + (4 * exists_uniform_approximation_exponent (τ₀ + sc.τ) sc.T + 0) + (sc.e + 0) := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · refine le_trans (dist_translate_scaled_sum _ _ _ _) ?_
            rw [dist_self]; exact add_le_add d₁ le_rfl
          · refine le_trans (dist_translate_scaled_sum _ _ _ _) ?_
            rw [dist_self]; exact add_le_add hcf le_rfl
          · rw [hcone]
            refine le_trans (dist_translate_scaled_sum _ _ _ _) ?_
            rw [dist_self, dist_comm]; exact add_le_add d₂ le_rfl
      _ = 2 * sc.e + 4 * exists_uniform_approximation_exponent (τ₀ + sc.τ) sc.T := by ring
  have hH : H c ≤ sc.G := by
    have h1 := entropy_le_log_card_of_loc hc
    have h2 : Real.log (Fintype.card Δ) ≤ sc.T := by
      rcases Nat.eq_zero_or_pos (Fintype.card Δ) with h0 | h0
      · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]; linarith [sc.hundred_le_thirtieth_power]
      · calc Real.log (Fintype.card Δ) ≤ Real.log (Real.exp sc.T) :=
              Real.log_le_log (by exact_mod_cast h0) hcard
          _ = sc.T := Real.log_exp _
    linarith [sc.cubic_splitting_bound]
  have hG : 100 ≤ sc.G := le_trans sc.hundred_le_thirtieth_power sc.cubic_splitting_bound
  have he : 0 < sc.e := sc.ramification_index_pos
  have he1 : sc.e ≤ 1 := le_trans sc.linear_count_le_log_cube (by rw [div_le_one (by linarith [sc.hundred_le_thirtieth_power])]; linarith [sc.hundred_le_thirtieth_power])
  have hF0 : (witt_lift_matrix_condition w.A.toNormalizedMeasureAction c).mul_volume_ball_le_lintegral_of_circle_average = 0 := (w.A.toNormalizedMeasureAction.eventual_residue_invariants (eventual_residue_model_of_local hc)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have h_loc_23294 : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := weighted_fiber_estimate_of_entropy w hc hsq he he1 (by rw [h_loc_23294]; exact hH)
  rw [h_loc_23294] at hFa
  have hsG : √sc.G ≤ sc.G :=
    calc √sc.G = √sc.G * 1 := by ring
      _ ≤ √sc.G * √sc.G := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = sc.G := Real.mul_self_sqrt (by linarith)
  have key := w.ultrascale_weighted_fiber_estimate sc (J.approx X hX) (J'.approx X' hX') hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _)) (by positivity)
    (by linarith only [hsG, hG]) h_loc_22551
  linarith

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.PrimePowerMeasure_1

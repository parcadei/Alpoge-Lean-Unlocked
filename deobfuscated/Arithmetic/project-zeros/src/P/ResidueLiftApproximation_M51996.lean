module

public import P.NegMulErrorBound_M48366
public import P.SquareCornerBounds_M08298
public import P.IndependentPairApproximation_M17583
public import P.IndexedPresentationEstimate_M10356
public import P.ApproximationExponentLe_M83637
public import P.EntropyLeLogCardOfLoc_M03106
public import P.MixedRadixLt_M24918

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.FiniteResidueMeasure_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {q Q Q' : ℕ} [NeZero q] [NeZero Q] [NeZero Q'] {a g : ℕ → ℝ → ℝ≥0}

theorem residue_lift_approximation {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (J : w.InvariantPairApproximation sc m₁ a) (J' : w.InvariantPairApproximation sc m₂ a)
    {Δ : Type} [Fintype Δ] {c : characteristic_locus → Δ} (hc : Loc c) (hcard : (Fintype.card Δ : ℝ) ≤ Real.exp sc.T)
    {X' : characteristic_locus → ZMod m₂} (hX' : siegel_uniformization_1 X') (h_cont_87 : Indep X' c) (κ : Δ → ℤ) {X : characteristic_locus → ZMod m₁} (hX : siegel_uniformization_1 X)
    {τ₀ : ℝ} (h_loc_6163 : 2 * τ₀ + 2 * sc.τ ≤ 1 / 2) (hpr : thi_100 (fun o => exists_uniform_adjoint_residual_bound X o ≠ κ (c o) + exists_uniform_adjoint_residual_bound X' o) ≤ τ₀) :
    dist (J.Y X ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction c) (J'.Y X' ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction c) ≤
      22 * sc.e + 4 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T := by
  have hτ : 0 < sc.τ := sc.tau_pos
  have h_le_1431 : 0 ≤ τ₀ := le_trans (ResidueSums.frame_weight_nonneg _) hpr
  have tan_101 : (0 : ℝ) < m₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m₁)
  have h_ne_zero_449 : (0 : ℝ) < m₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m₂)
  have h_loc_22551 : sc.ω.hol_101 (1 / 2) fun P =>
      dist (w.A.map_105 P (J.Y X) ⊞₂ w.A.map_105 P (witt_lift_matrix_condition w.A.toNormalizedMeasureAction c))
        (w.A.map_105 P (J'.Y X') ⊞₂ w.A.map_105 P (witt_lift_matrix_condition w.A.toNormalizedMeasureAction c)) ≤
          2 * sc.e + 4 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T := by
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
    have h_mem_1963 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.Y ^ sc.n := by
      push_cast
      exact pow_le_pow_left₀ (by positivity) h_loc_19448 _
    have parabolic_lie_automorphism_iff_real : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / m₁ ≤ sc.τ / 10 := by
      rw [div_le_iff₀ tan_101]
      linarith only [h_mem_1963, J.hat]
    have h_loc_2278 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / m₂ ≤ sc.τ / 10 := by
      rw [div_le_iff₀ h_ne_zero_449]
      linarith only [h_mem_1963, J'.hat]
    obtain ⟨E', h_loc_19829, h_exists_54, hle_121, -⟩ := independent_shift_estimate hX' h_cont_87 (fun _ => (0 : ℤ)) (b := 0)
      (fun _ => by simp) ((P : ℕ) ^ sc.n)
    obtain ⟨E'', h_loc_129⟩ := exists_prime_power_coordinate_pair (m := (P : ℕ) ^ sc.n) hX
    obtain ⟨E, h_loc_18443⟩ : ∃ E : characteristic_locus → ZMod ((P : ℕ) ^ sc.n),
        E = fun ω => E' ω + ((κ (c ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) := ⟨_, rfl⟩
    have h_loc_22855 : siegel_uniformization_1 E := by
      rw [h_loc_18443]
      exact (Indep.finite_polynomial_system_estimate h_loc_19829 h_exists_54 fun d => Equiv.addRight ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n))).1
    have h_loc_13119 : thi_100 (fun ω => E ω ≠ derivation_residue_set ((P : ℕ) ^ sc.n) (exists_uniform_adjoint_residual_bound X) ω) ≤ sc.τ / 10 + τ₀ := by
      have hsum := ResidueSums.measure_le_add_of_cover (B := fun ω => E' ω ≠ derivation_residue_set ((P : ℕ) ^ sc.n) (exists_uniform_adjoint_residual_bound X') ω)
        (C := fun ω => exists_uniform_adjoint_residual_bound X ω ≠ κ (c ω) + exists_uniform_adjoint_residual_bound X' ω)
        (A := fun ω => E ω ≠ derivation_residue_set ((P : ℕ) ^ sc.n) (exists_uniform_adjoint_residual_bound X) ω) ?_
      · linarith
      · intro ω hB hC hA
        apply hA
        push_neg at hB hC
        simp only [derivation_residue_set] at hB ⊢
        rw [h_loc_18443]
        beta_reduce
        rw [hC, hB]
        push_cast
        ring
    have h_loc_19534 : thi_100 (fun ω => E'' ω ≠ E ω) ≤ 2 * τ₀ + 2 * sc.τ := by
      have := modular_event_bound.approximation_disagreement_bound h_loc_129 (⟨h_loc_22855, h_loc_13119⟩ : modular_event_bound (sc.τ / 10 + τ₀) E (exists_uniform_adjoint_residual_bound X))
      linarith
    have d₁ := h₁ E'' ⟨h_loc_129.1, by linarith [h_loc_129.2]⟩
    have d₂ := h₂ E' ⟨h_loc_19829, by linarith⟩
    have bounded_polynomial_projection := w.uniformization_error_bound P J.concatenate_intervals J.le_one h_loc_129.1 h_loc_22855 h_loc_19534 h_loc_6163 h_le_6114
    have hcone : w.con_100 P sc.n a E ⊞₂ witt_lift_matrix_condition (w.A.res P) c = w.con_100 P sc.n a E' ⊞₂ witt_lift_matrix_condition (w.A.res P) c := by
      simp only [FlatUltrafilterModel.con_100, dif_pos h7]
      rw [← (w.core P).map_valuation_matrix_of_loc hc, ← (w.core P).map_pair_add, ← (w.core P).map_pair_add]
      congr 1
      rw [h_loc_18443]
      have := com_125.Cone.filtration_shift_eq (w.sys P h7) (fun d => ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n))) J.concatenate_intervals
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) h_loc_19829 h_exists_54
      simpa only [one_smul] using this
    rw [residue_map_valuation_matrix P hc]
    have t₁ : dist (w.A.map_105 P (J.Y X) ⊞₂ witt_lift_matrix_condition (w.A.res P) c) (w.con_100 P sc.n a E'' ⊞₂ witt_lift_matrix_condition (w.A.res P) c) ≤
        sc.e + 0 := by
      refine le_trans (dist_translate_scaled_sum _ _ _ _) ?_
      rw [dist_self]
      exact add_le_add d₁ le_rfl
    have t₂ : dist (w.con_100 P sc.n a E'' ⊞₂ witt_lift_matrix_condition (w.A.res P) c) (w.con_100 P sc.n a E ⊞₂ witt_lift_matrix_condition (w.A.res P) c) ≤
        4 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T + 0 := by
      refine le_trans (dist_translate_scaled_sum _ _ _ _) ?_
      rw [dist_self]
      exact add_le_add bounded_polynomial_projection le_rfl
    have t₃ : dist (w.con_100 P sc.n a E ⊞₂ witt_lift_matrix_condition (w.A.res P) c) (w.A.map_105 P (J'.Y X') ⊞₂ witt_lift_matrix_condition (w.A.res P) c) ≤
        sc.e + 0 := by
      rw [hcone]
      refine le_trans (dist_translate_scaled_sum _ _ _ _) ?_
      rw [dist_self, dist_comm]
      exact add_le_add d₂ le_rfl
    have t := dist_triangle4 (w.A.map_105 P (J.Y X) ⊞₂ witt_lift_matrix_condition (w.A.res P) c) (w.con_100 P sc.n a E'' ⊞₂ witt_lift_matrix_condition (w.A.res P) c)
      (w.con_100 P sc.n a E ⊞₂ witt_lift_matrix_condition (w.A.res P) c) (w.A.map_105 P (J'.Y X') ⊞₂ witt_lift_matrix_condition (w.A.res P) c)
    linarith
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

theorem constant_modulus_residue_bound (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hQ' : (Q : ℝ) * sc.T ^ 10 ≤ Q') (h_le_7962 : Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ))
    (hT : modular_divisibility_data_condition_1 sc) (MatrixParameterBounds : w.InvariantPairApproximation sc Q a) (h_loc_12365 : w.InvariantPairApproximation sc Q' a) {W : characteristic_locus → ZMod Q'}
    {B : characteristic_locus → ZMod Q} {X : characteristic_locus → ZMod q} (h_arg_4175 : siegel_uniformization_1 fun o => (W o, (B o, X o))) :
    dist (h_loc_12365.Y (fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q')) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction W)
      (MatrixParameterBounds.Y (fun o => B o + ((X o).val : ZMod Q)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction W) ≤ 2 / sc.T := by
  classical
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have h_ne_zero_368 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_loc_2149 : (0 : ℝ) < Q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q')
  have h_ne_zero_1243 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (by linarith)
  have h_loc_1783 : q ≤ Q := by
    have : (q : ℝ) ≤ Q := (le_mul_of_one_le_right (Nat.cast_nonneg q) h_ne_zero_1243).trans hQ
    exact_mod_cast this
  have h_loc_969 : Q ≤ Q' := by
    have : (Q : ℝ) ≤ Q' := (le_mul_of_one_le_right (Nat.cast_nonneg Q) h_ne_zero_1243).trans hQ'
    exact_mod_cast this
  have hp : siegel_uniformization_1 (exi_114 W (fun o => (B o, X o))) := h_arg_4175
  obtain ⟨h_le_4685, h_loc_17673, h_integrable_60⟩ := uniform_pair_iff.1 hp
  have hp₂ : siegel_uniformization_1 (exi_114 B X) := h_loc_17673
  obtain ⟨h_ne_zero_1238, -, h_loc_14088⟩ := uniform_pair_iff.1 hp₂
  have h_loc_10340 : siegel_uniformization_1 fun o => B o + ((X o).val : ZMod Q) := by
    have := (Indep.finite_polynomial_system_estimate h_ne_zero_1238 h_loc_14088 fun x : ZMod q => Equiv.addRight ((x.val : ℕ) : ZMod Q)).1
    simpa using this
  have h_loc_7481 : siegel_uniformization_1 fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q') := by
    have := (Indep.finite_polynomial_system_estimate h_le_4685 h_integrable_60 fun r : ZMod Q × ZMod q =>
      Equiv.addRight (((r.2.val : ℕ) : ZMod Q') + ((r.1.val : ℕ) : ZMod Q'))).1
    simpa [add_assoc] using this
  have hVW : Indep (fun o => B o + ((X o).val : ZMod Q)) W := by
    refine (Indep.mono h_integrable_60 (fun ω ω' e => e) ?_).symm
    intro ω ω' e
    simp only [Prod.mk.injEq] at e
    simp only [e.1, e.2]
  have hcard : (Fintype.card (ZMod Q') : ℝ) ≤ Real.exp sc.T := by
    rw [ZMod.card]
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = sc.T := Real.rpow_one _
    calc (Q' : ℝ) = Real.exp (Real.log Q') := (Real.exp_log h_loc_2149).symm
      _ ≤ Real.exp sc.T := Real.exp_le_exp.2 (h_le_7962.trans h1)
  have hpr : thi_100 (fun o => exists_uniform_adjoint_residual_bound (fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q')) o ≠
      ((W o).val : ℤ) + exists_uniform_adjoint_residual_bound (fun o => B o + ((X o).val : ZMod Q)) o) ≤ (q : ℝ) / Q + (Q : ℝ) / Q' := by
    have h₁ := ModularMeasure_12.uniform_residue_tail_le h_ne_zero_1238 q
    have h₂ := ModularMeasure_12.uniform_residue_tail_le h_le_4685 Q
    refine le_trans (ResidueSums.measure_le_add_of_cover (B := fun o => Q ≤ (B o).val + q) (C := fun o => Q' ≤ (W o).val + Q) ?_)
      (add_le_add h₁ h₂)
    intro o hB hC hA
    apply hA
    push_neg at hB hC
    have hx := (X o).val_lt
    have e₁ : (((X o).val : ℕ) : ZMod Q).val = (X o).val := ZMod.val_natCast_of_lt (by omega)
    have e₂ : (B o + (((X o).val : ℕ) : ZMod Q)).val = (B o).val + (X o).val := by
      rw [ZMod.val_add_of_lt (by rw [e₁]; omega), e₁]
    have e₃ : (((X o).val : ℕ) : ZMod Q').val = (X o).val := ZMod.val_natCast_of_lt (by omega)
    have e₄ : (((B o).val : ℕ) : ZMod Q').val = (B o).val := ZMod.val_natCast_of_lt (by omega)
    have e₅ : (W o + (((X o).val : ℕ) : ZMod Q')).val = (W o).val + (X o).val := by
      rw [ZMod.val_add_of_lt (by rw [e₃]; omega), e₃]
    have e₆ : (W o + (((X o).val : ℕ) : ZMod Q') + (((B o).val : ℕ) : ZMod Q')).val =
        (W o).val + (X o).val + (B o).val := by
      rw [ZMod.val_add_of_lt (by rw [e₅, e₄]; omega), e₅, e₄]
    simp only [exists_uniform_adjoint_residual_bound]
    rw [e₆, e₂]
    push_cast
    ring
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 / sc.T := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r ≤ 1 / 100 := by rw [hr]; exact one_div_le_one_div_of_le (by norm_num) h_loc_22210
  have h_mem_771 : r * sc.T = 1 := by rw [hr]; field_simp
  have ten_101 : ∀ k : ℕ, (sc.T ^ k)⁻¹ = r ^ k := fun k => by rw [hr, one_div, inv_pow]
  have h_loc_878 : (q : ℝ) / Q ≤ r ^ 10 := by
    rw [← ten_101, div_le_iff₀ h_ne_zero_368]
    calc (q : ℝ) = q * sc.T ^ 10 * (sc.T ^ 10)⁻¹ := by field_simp
      _ ≤ Q * (sc.T ^ 10)⁻¹ := mul_le_mul_of_nonneg_right hQ (by positivity)
      _ = (sc.T ^ 10)⁻¹ * Q := mul_comm _ _
  have h_loc_21296 : (Q : ℝ) / Q' ≤ r ^ 10 := by
    rw [← ten_101, div_le_iff₀ h_loc_2149]
    calc (Q : ℝ) = Q * sc.T ^ 10 * (sc.T ^ 10)⁻¹ := by field_simp
      _ ≤ Q' * (sc.T ^ 10)⁻¹ := mul_le_mul_of_nonneg_right hQ' (by positivity)
      _ = (sc.T ^ 10)⁻¹ * Q' := mul_comm _ _
  have h_le_4443 : r ^ 10 ≤ r ^ 8 := pow_le_pow_of_le_one hr0.le (by linarith) (by norm_num)
  have h_le_6815 : r ^ 8 ≤ r ^ 2 / 6 := by
    have abv_100 : r ^ 6 ≤ r := pow_le_of_le_one hr0.le (by linarith) (by norm_num)
    have : r ^ 8 = r ^ 6 * r ^ 2 := by ring
    rw [this]
    nlinarith [pow_pos hr0 2]
  have he : sc.e ≤ r := by rw [hr]; exact sc.linear_count_le_log_cube
  have h_loc_6344 : sc.e / sc.T ≤ r ^ 2 := by
    rw [div_eq_mul_one_div, ← hr, sq]
    exact mul_le_mul_of_nonneg_right he hr0.le
  have h_mem_2368 : sc.τ ≤ r ^ 8 := by
    have h1 := sc.tau_eq_1
    have h2 : (sc.e / sc.T) ^ 4 ≤ (r ^ 2) ^ 4 := pow_le_pow_left₀ (div_nonneg sc.ramification_index_pos.le adj_101.le) h_loc_6344 4
    have h3 : (r ^ 2) ^ 4 = r ^ 8 := by ring
    linarith
  have h_lt_195 : 0 < sc.τ := sc.tau_pos
  set x := 2 * ((q : ℝ) / Q + (Q : ℝ) / Q') + 2 * sc.τ with hx
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have h_le_3716 : x ≤ 6 * r ^ 8 := by rw [hx]; linarith
  have hx2 : x ≤ r ^ 2 := by linarith
  have hxh : x ≤ 1 / 2 := by nlinarith [pow_pos hr0 2]
  have hsx : √x ≤ r := by
    calc √x ≤ √(r ^ 2) := Real.sqrt_le_sqrt hx2
      _ = r := Real.sqrt_sq hr0.le
  have h_loc_6446 : x * sc.T ≤ √x := by
    have h_loc_2588 := Real.sqrt_nonneg x
    calc x * sc.T = √x * (√x * sc.T) := by rw [← mul_assoc, Real.mul_self_sqrt hx0]
      _ ≤ √x * (r * sc.T) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsx adj_101.le) h_loc_2588
      _ = √x := by rw [h_mem_771, mul_one]
  have hf := approximation_exponent_le hx0 (u := 2 * r ^ 2) (by positivity) hxh
    (by nlinarith [pow_pos hr0 8]) h_loc_6446
  have h_le_8048 : sc.e ≤ r ^ 20 := by
    have h := hT.2.2
    rw [show (-20 : ℝ) = ((-20 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg,
      show (20 : ℤ) = ((20 : ℕ) : ℤ) by norm_num, zpow_natCast, ten_101] at h
    exact h
  have intertwine_transformed_operator : sc.e ≤ r ^ 2 := h_le_8048.trans (pow_le_pow_of_le_one hr0.le (by linarith) (by norm_num))
  have key := residue_lift_approximation h_loc_12365 MatrixParameterBounds h_le_4685.1 hcard h_loc_10340 hVW (fun d : ZMod Q' => (d.val : ℤ)) h_loc_7481
    (τ₀ := (q : ℝ) / Q + (Q : ℝ) / Q') (by rw [← hx]; linarith) hpr
  rw [← hx] at key
  have h_loc_20011 : 2 / sc.T = 2 * r := by rw [hr]; ring
  rw [h_loc_20011]
  nlinarith [pow_pos hr0 2]

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.FiniteResidueMeasure_2


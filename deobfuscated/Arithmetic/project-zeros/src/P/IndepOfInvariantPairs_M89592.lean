module

public import P.SmoothHomogeneousPresentation_M40442
public import P.RankOneMeasureComparison_M91997
public import P.SiegelProjectionBound_M30320
public import P.PrimeIntervalExponentialBound_M70164
public import P.CoprimeUltrascaleEstimate_M41127
public import P.ApproximationExponentLeNinthPower_M02711
public import P.MixedRadixLt_M24918

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.LogarithmicWeights_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem indep_of_invariant_pairs (hS : galois_field_measure_condition) (k c₁ : ℕ) :
    ∃ c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (s : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      SmoothHomogeneousPresentation c s g q₀ l L m a q →
      ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * s.T ^ 10 ≤ Q → Real.log Q ≤ s.T / 2 →
      ∀ (J : w.InvariantPairApproximation s Q a) (B : characteristic_locus → ZMod Q) (X : characteristic_locus → ZMod q), siegel_uniformization_1 (exi_114 B X) →
        dist (J.Y (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B)
          (filtration_level_condition_bounded_filtration_map X (J.Y (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) ≤
          2 * ((50 * ((4 * s.T) ^ (k + 1))⁻¹ + (20 * ((4 * s.T) ^ (k + 1))⁻¹ +
              20 * exists_uniform_approximation_exponent (2 * ((q : ℝ) / Q) + 2 * s.τ) (4 * s.T))) +
            √(2 * (s.T ^ c₁)⁻¹ + 2 * (50 * ((4 * s.T) ^ (k + 1))⁻¹ + (20 * ((4 * s.T) ^ (k + 1))⁻¹ +
              20 * exists_uniform_approximation_exponent (2 * ((q : ℝ) / Q) + 2 * s.τ) (4 * s.T))) * √(Real.log Q))) := by
  obtain ⟨relation_idempotent_presentation, blo_104⟩ := NonnegativeMeasureBounds.rank_one_measure_comparison hS k
  obtain ⟨cF, hF⟩ := OppositeUnipotentFactorization.prime_interval_exponential_bound hS c₁
  refine ⟨relation_idempotent_presentation + cF + 2, ?_⟩
  intro w s g q₀ l L m a q _ h_loc_4613 Q _ hQ h_loc_2990 J B X hBX
  obtain ⟨hG', lie_bracket_eq_zero_of_ne, ⟨J', hJ'⟩, Q₂, hQ₂, h_loc_20253, h_loc_20140, ⟨J₂⟩⟩ :=
    blo_104 w s g q₀ l L m a q (h_loc_4613.mono (by omega)) Q hQ h_loc_2990 J
  haveI := hQ₂
  obtain ⟨h_loc_21359, h_loc_23403, hq₀, h_loc_12004, h_loc_18130, hL, hm, hst, hle, hon, h_mem_156, h_loc_17049, -⟩ :=
    h_loc_4613.mono (show cF ≤ relation_idempotent_presentation + cF + 2 by omega)
  have hip := hF w s g h_loc_21359 h_loc_23403 q₀ hq₀ h_loc_12004 l L h_loc_18130 hL a m hm hst hle hon h_mem_156 q h_loc_17049 Q hQ h_loc_2990 J B X hBX
  obtain ⟨⟨⟨intertwine_transformed_operator, -⟩, -⟩, -⟩ := h_loc_4613.mono (show 2 ≤ relation_idempotent_presentation + cF + 2 by omega)
  have hT := s.hundred_le_thirtieth_power
  have adj_101 : 0 < s.T := by linarith
  have h_ne_zero_368 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_loc_5132 : (0 : ℝ) < Q₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₂)
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have h_loc_1783 : q ≤ Q := by
    have h1 : (q : ℝ) ≤ q * s.T ^ 10 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by linarith))
    exact_mod_cast h1.trans hQ
  have h_le_61 : s.τ ≤ (s.T ^ 12)⁻¹ := by
    have h1 : s.e / s.T ≤ (s.T ^ 3)⁻¹ := by
      rw [div_le_iff₀ adj_101]
      have h3 : s.T ^ 3 = s.T ^ 2 * s.T := by ring
      calc s.e ≤ (s.T ^ 2)⁻¹ := intertwine_transformed_operator
        _ = (s.T ^ 3)⁻¹ * s.T := by rw [h3, mul_inv, mul_assoc, inv_mul_cancel₀ adj_101.ne', mul_one]
    calc s.τ ≤ (s.e / s.T) ^ 4 := s.tau_eq_1
      _ ≤ ((s.T ^ 3)⁻¹) ^ 4 := pow_le_pow_left₀ (div_nonneg s.ramification_index_pos.le adj_101.le) h1 4
      _ = (s.T ^ 12)⁻¹ := by rw [inv_pow, ← pow_mul]
  have hτ1 : s.τ ≤ 1 := h_le_61.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))
  have h_loc_20916 : Q ≤ Q₂ := by
    have : (Q : ℝ) ≤ Q₂ := by nlinarith [s.tau_pos]
    exact_mod_cast this
  obtain ⟨D, h_loc_14607, h_loc_20039⟩ := exists_independent_subset_rank_bound (ZMod Q₂) hBX.1
  have h_loc_14088 : Indep B X := (uniform_pair_iff.1 hBX).2.2
  have h_ne_zero_1238 : siegel_uniformization_1 B := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 hBX
  have h_loc_20584 : siegel_uniformization_1 X := FiniteMeasureModels.uniformization_right hBX
  have hXD : Indep X D := h_loc_20039.symm.mono (FiniteMeasureModels.coordinate_pair_relation B X) (FiniteMeasureModels.random_variable_relation_refl D)
  have h_loc_19312 : Indep B (exi_114 X D) := (Indep.indep_pair_reassoc h_loc_20039 h_loc_14088).2.mono (FiniteMeasureModels.random_variable_relation_refl B) (fun ω ω' h => by
      simp only [exi_114, Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩)
  have h_loc_369 : siegel_uniformization_1 fun ω => (B ω, X ω, D ω) :=
    uniform_pair_iff.2 ⟨h_ne_zero_1238, uniform_pair_iff.2 ⟨h_loc_20584, h_loc_14607, hXD⟩, h_loc_19312⟩
  set V : characteristic_locus → ZMod Q := valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X) with h_arg_13208
  have h_loc_5259 : observable_relation V (exi_114 B X) :=
    FiniteMeasureModels.observable_relation_comp_1 (exi_114 B X) (fun p : ZMod Q × ZMod q => p.1 + ((p.2.val : ℤ) : ZMod Q))
  have h_loc_10340 : siegel_uniformization_1 V := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (hBX.siegel_uniformization_add_right_function (fun x : ZMod q => ((x.val : ℤ) : ZMod Q)))
  have h_loc_10553 : Indep V D := h_loc_20039.symm.mono h_loc_5259 (FiniteMeasureModels.random_variable_relation_refl D)
  set ι : ZMod Q → ZMod Q₂ := fun b => ((b.val : ℕ) : ZMod Q₂) with hι
  set V₃ : characteristic_locus → ZMod Q₂ := fun ω => D ω + ι (V ω) with hV₃
  have h_loc_4103 : siegel_uniformization_1 V₃ := (Indep.finite_polynomial_system_estimate h_loc_14607 h_loc_10553.symm (fun v => Equiv.addRight (ι v))).1
  set B'' : characteristic_locus → ZMod Q₂ := fun ω => D ω + ι (B ω) with h_le_8646
  set V₂ : characteristic_locus → ZMod Q₂ := valuation_of_directional_difference B'' (exists_uniform_adjoint_residual_bound X) with hV₂
  have h_loc_21097 : siegel_uniformization_1 V₂ := by
    have h := (Indep.finite_polynomial_system_estimate h_loc_14607 h_loc_20039
      (fun p : ZMod Q × ZMod q => Equiv.addRight (ι p.1 + ((p.2.val : ℤ) : ZMod Q₂)))).1
    have heq : V₂ = fun ω => (Equiv.addRight (ι (B ω) + (((X ω).val : ℤ) : ZMod Q₂))) (D ω) := by
      funext ω
      simp only [hV₂, h_le_8646, valuation_of_directional_difference, exists_uniform_adjoint_residual_bound, Equiv.coe_addRight]
      ring
    rw [heq]
    exact h
  have hcast : ∀ n : ℕ, n < Q₂ → ((n : ZMod Q₂)).val = n := fun n hn => by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn]
  have hunit := OppositeUnipotentFactorization.coprime_ultrascale_estimate w J₂ J' (bounded_range_condition := 1) le_rfl (fun P _ => Nat.coprime_one_left P) h_loc_14607.1
    (by
      show (Fintype.card (ZMod Q₂) : ℝ) ≤ Real.exp (4 * s.T)
      rw [ZMod.card]
      calc (Q₂ : ℝ) = Real.exp (Real.log Q₂) := (Real.exp_log h_loc_5132).symm
        _ ≤ Real.exp (4 * s.T) := Real.exp_le_exp.2 (by linarith))
    h_loc_10340 h_loc_10553 (fun d : ZMod Q₂ => ((d.val : ℕ) : ℤ)) h_loc_4103 (by
      refine (com_125.ModularMeasure_12.event_weight_mono (B := fun ω => Q₂ - Q ≤ (D ω).val) fun ω h => ?_).trans ?_
      · by_contra hlt
        push_neg at hlt
        apply h
        have hVl : (V ω).val < Q := ZMod.val_lt _
        have h_loc_4214 : (ι (V ω)).val = (V ω).val := hcast _ (by omega)
        have log_height_add_le_of_finrank_le : (D ω + ι (V ω)).val = (D ω).val + (V ω).val := by
          rw [ZMod.val_add_of_lt (by rw [h_loc_4214]; omega), h_loc_4214]
        have key : (((D ω + ι (V ω)).val : ℕ) : ℤ) = (((D ω).val : ℕ) : ℤ) + ((1 : ℕ) : ℤ) * (((V ω).val : ℕ) : ℤ) := by
          rw [log_height_add_le_of_finrank_le]; push_cast; ring
        exact key
      · refine (com_125.ModularMeasure_12.uniform_upper_tail_le h_loc_14607 (Q₂ - Q)).trans ?_
        rw [Nat.sub_sub_self h_loc_20916]
        show (Q : ℝ) / Q₂ ≤ s.τ / 4
        rw [div_le_div_iff₀ h_loc_5132 (by norm_num)]
        linarith)
  rw [hJ'] at hunit
  have h_loc_1740 : thi_100 (fun ω => exists_uniform_adjoint_residual_bound V₃ ω ≠ exists_uniform_adjoint_residual_bound V₂ ω) ≤ (q : ℝ) / Q := by
    refine (com_125.ModularMeasure_12.event_weight_mono (B := fun ω => Q - q ≤ (B ω).val) fun ω h => ?_).trans ?_
    · by_contra hlt
      push_neg at hlt
      apply h
      have h_loc_4242 : (X ω).val < q := ZMod.val_lt _
      have hx : ((((X ω).val : ℤ) : ZMod Q)).val = (X ω).val := by
        rw [Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hV : (V ω).val = (B ω).val + (X ω).val := by
        show (B ω + (((X ω).val : ℤ) : ZMod Q)).val = _
        rw [ZMod.val_add_of_lt (by rw [hx]; omega), hx]
      have h32 : V₃ ω = V₂ ω := by
        show D ω + ι (V ω) = D ω + ι (B ω) + (((X ω).val : ℤ) : ZMod Q₂)
        simp only [hι, hV, Nat.cast_add, Int.cast_natCast]
        ring
      show (((V₃ ω).val : ℕ) : ℤ) = (((V₂ ω).val : ℕ) : ℤ)
      rw [h32]
    · refine (com_125.ModularMeasure_12.uniform_upper_tail_le h_ne_zero_1238 (Q - q)).trans ?_
      rw [Nat.sub_sub_self h_loc_1783]
  have h_le_8622 : (q : ℝ) / Q ≤ (s.T ^ 10)⁻¹ := by
    rw [div_le_iff₀ h_ne_zero_368]
    have h_ne_zero_1243 : 0 < s.T ^ 10 := by positivity
    calc (q : ℝ) = (s.T ^ 10)⁻¹ * (q * s.T ^ 10) := by
          rw [mul_comm (q : ℝ), ← mul_assoc, inv_mul_cancel₀ h_ne_zero_1243.ne', one_mul]
      _ ≤ (s.T ^ 10)⁻¹ * Q := mul_le_mul_of_nonneg_left hQ (by positivity)
  have h_loc_7292 : (q : ℝ) / Q ≤ 1 / 4 := by
    have h4 : (4 : ℝ) ≤ s.T ^ 10 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    exact h_le_8622.trans (by rw [one_div]; exact inv_anti₀ (by norm_num) h4)
  have h_loc_11946 := com_125.FlatUltrafilterModel.InvariantPairApproximation.invariant_pair_approximation_comparison w J₂ J₂ h_loc_4103 h_loc_21097 h_loc_7292 h_loc_1740
  have hd : dist (J.Y V ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction D) (J₂.Y V₂ ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction D) ≤
      50 * ((4 * s.T) ^ (k + 1))⁻¹ + (20 * ((4 * s.T) ^ (k + 1))⁻¹ +
        20 * exists_uniform_approximation_exponent (2 * ((q : ℝ) / Q) + 2 * s.τ) (4 * s.T)) := by
    have h2 : dist (J₂.Y V₃ ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction D) (J₂.Y V₂ ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction D) ≤
        dist (J₂.Y V₃) (J₂.Y V₂) := by
      have := dist_translate_scaled_sum (J₂.Y V₃) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction D) (J₂.Y V₂) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction D)
      simpa using this
    calc dist (J.Y V ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction D) (J₂.Y V₂ ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction D)
        ≤ dist (J.Y V ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction D) (J₂.Y V₃ ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction D) +
          dist (J₂.Y V₃ ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction D) (J₂.Y V₂ ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction D) := dist_triangle _ _ _
      _ ≤ _ := add_le_add (by rw [dist_comm]; exact hunit) (h2.trans h_loc_11946)
  have ha0 : (J.Y V).mul_volume_ball_le_lintegral_of_circle_average = 0 := J.mean V h_loc_10340
  have period_pairing_add_left_1 : bou_100 (exi_114 B X) (J.Y V) := bou_100.mono (J.fix V h_loc_10340) h_loc_5259
  have h_le_8030 : (J₂.Y V₂).mul_volume_ball_le_lintegral_of_circle_average = 0 := J₂.mean V₂ h_loc_21097
  have h_loc_6077 : bou_100 (exi_114 (fun ω => D ω + ι (B ω)) X) (J₂.Y V₂) :=
    bou_100.mono (J₂.fix V₂ h_loc_21097)
      (FiniteMeasureModels.observable_relation_comp_1 (exi_114 B'' X) (fun p : ZMod Q₂ × ZMod q => p.1 + ((p.2.val : ℤ) : ZMod Q₂)))
  have h_loc_15534 := (OppositeUnipotentFactorization.siegel_projection_bound w.A h_loc_369 ι ha0 period_pairing_add_left_1 h_le_8030 h_loc_6077 hd hip).2.2
  have hH : H B = Real.log Q := by rw [h_ne_zero_1238.H, ZMod.card]
  rw [hH] at h_loc_15534
  exact h_loc_15534

theorem smooth_presentation_large_modulus_estimate (hS : galois_field_measure_condition) :
    ∃ c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (s : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      SmoothHomogeneousPresentation c s g q₀ l L m a q →
      ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * s.T ^ 10 ≤ Q → Real.log Q ≤ s.T / 2 →
      ∀ (J : w.InvariantPairApproximation s Q a) (B : characteristic_locus → ZMod Q) (X : characteristic_locus → ZMod q), siegel_uniformization_1 (exi_114 B X) →
        dist (J.Y (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B)
          (filtration_level_condition_bounded_filtration_map X (J.Y (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) ≤ (4 * s.T)⁻¹ := by
  obtain ⟨c, hc⟩ := indep_of_invariant_pairs hS 4 5
  refine ⟨c + 2, ?_⟩
  intro w s g q₀ l L m a q _ h_loc_4613 Q _ hQ h_loc_2990 J B X hBX
  refine (hc w s g q₀ l L m a q (h_loc_4613.mono (by omega)) Q hQ h_loc_2990 J B X hBX).trans ?_
  obtain ⟨⟨⟨intertwine_transformed_operator, -⟩, -⟩, -⟩ := h_loc_4613.mono (show 2 ≤ c + 2 by omega)
  have hT := s.hundred_le_thirtieth_power
  have adj_101 : 0 < s.T := by linarith
  have h_ne_zero_368 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_le_61 : s.τ ≤ (s.T ^ 12)⁻¹ := by
    have h1 : s.e / s.T ≤ (s.T ^ 3)⁻¹ := by
      rw [div_le_iff₀ adj_101]
      have h3 : s.T ^ 3 = s.T ^ 2 * s.T := by ring
      calc s.e ≤ (s.T ^ 2)⁻¹ := intertwine_transformed_operator
        _ = (s.T ^ 3)⁻¹ * s.T := by rw [h3, mul_inv, mul_assoc, inv_mul_cancel₀ adj_101.ne', mul_one]
    calc s.τ ≤ (s.e / s.T) ^ 4 := s.tau_eq_1
      _ ≤ ((s.T ^ 3)⁻¹) ^ 4 := pow_le_pow_left₀ (div_nonneg s.ramification_index_pos.le adj_101.le) h1 4
      _ = (s.T ^ 12)⁻¹ := by rw [inv_pow, ← pow_mul]
  have h_le_8622 : (q : ℝ) / Q ≤ (s.T ^ 10)⁻¹ := by
    rw [div_le_iff₀ h_ne_zero_368]
    have h_ne_zero_1243 : 0 < s.T ^ 10 := by positivity
    calc (q : ℝ) = (s.T ^ 10)⁻¹ * (q * s.T ^ 10) := by
          rw [mul_comm (q : ℝ), ← mul_assoc, inv_mul_cancel₀ h_ne_zero_1243.ne', one_mul]
      _ ≤ (s.T ^ 10)⁻¹ * Q := mul_le_mul_of_nonneg_left hQ (by positivity)
  have h_loc_3705 : (1 : ℝ) ≤ Q := by exact_mod_cast NeZero.one_le
  exact RealLogarithm.small_parameter_error_bound_1 hT (by positivity) h_le_8622 s.tau_pos.le h_le_61 (by positivity) le_rfl le_rfl
    (Real.log_nonneg h_loc_3705) (by linarith)

theorem exists_presentation_extension_exponent (hS : galois_field_measure_condition) (c₁ : ℕ) :
    ∃ c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (s : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      SmoothHomogeneousPresentation c s g q₀ l L m a q →
      ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * s.T ^ c ≤ Q → Real.log Q ≤ s.T / 2 →
      ∀ (J : w.InvariantPairApproximation s Q a) (B : characteristic_locus → ZMod Q) (X : characteristic_locus → ZMod q), siegel_uniformization_1 (exi_114 B X) →
        dist (J.Y (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B)
          (filtration_level_condition_bounded_filtration_map X (J.Y (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) ≤ (s.T ^ c₁)⁻¹ := by
  obtain ⟨c, hc⟩ := indep_of_invariant_pairs hS (2 * c₁ + 2) (2 * c₁ + 2)
  refine ⟨c + 8 * c₁ + 10, ?_⟩
  intro w s g q₀ l L m a q _ h_loc_4613 Q _ hQ h_loc_2990 J B X hBX
  have hT := s.hundred_le_thirtieth_power
  have adj_101 : 0 < s.T := by linarith
  have pol_110 : (1 : ℝ) ≤ s.T := by linarith
  have h_ne_zero_368 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_ne_zero_1135 : (q : ℝ) * s.T ^ (8 * c₁ + 10) ≤ Q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 (by omega)) (by positivity)) hQ
  have h_le_5239 : (q : ℝ) * s.T ^ 10 ≤ Q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 (by omega)) (by positivity)) hQ
  refine (hc w s g q₀ l L m a q (h_loc_4613.mono (by omega)) Q h_le_5239 h_loc_2990 J B X hBX).trans ?_
  obtain ⟨⟨⟨heC, -⟩, -⟩, -⟩ := h_loc_4613.mono (show 8 * c₁ + 10 ≤ c + 8 * c₁ + 10 by omega)
  have hτ : s.τ ≤ (s.T ^ (8 * c₁ + 10))⁻¹ := by
    have he0 := s.ramification_index_pos
    have h1 : s.e / s.T ≤ s.e := div_le_self he0.le pol_110
    have he1 : s.e ≤ 1 := s.linear_count_le_log_cube.trans (by rw [div_le_one adj_101]; exact pol_110)
    have h2 : (s.e / s.T) ^ 4 ≤ s.e / s.T :=
      pow_le_of_le_one (by positivity) (h1.trans he1) (by norm_num)
    exact s.tau_eq_1.trans (h2.trans (h1.trans heC))
  have h_le_8622 : (q : ℝ) / Q ≤ (s.T ^ (8 * c₁ + 10))⁻¹ := by
    rw [div_le_iff₀ h_ne_zero_368]
    have h_loc_547 : 0 < s.T ^ (8 * c₁ + 10) := by positivity
    calc (q : ℝ) = (s.T ^ (8 * c₁ + 10))⁻¹ * (q * s.T ^ (8 * c₁ + 10)) := by
          rw [mul_comm (q : ℝ), ← mul_assoc, inv_mul_cancel₀ h_loc_547.ne', one_mul]
      _ ≤ (s.T ^ (8 * c₁ + 10))⁻¹ * Q := mul_le_mul_of_nonneg_left h_ne_zero_1135 (by positivity)
  have h_loc_3705 : (1 : ℝ) ≤ Q := by exact_mod_cast NeZero.one_le
  exact RealLogarithm.parameterized_power_error_bound c₁ hT (by positivity) h_le_8622 s.tau_pos.le hτ (by positivity) le_rfl le_rfl
    (Real.log_nonneg h_loc_3705) (by linarith)

end ExtendedRiemannHypothesis_1.LogarithmicWeights_1

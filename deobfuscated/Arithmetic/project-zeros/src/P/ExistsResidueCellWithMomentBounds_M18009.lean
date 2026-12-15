module

public import P.NegMulErrorBound_M48366
public import P.SquareCornerBounds_M08298
public import P.LocalColorModulusComparison_M40927
public import P.WeightIntegralErrorBound_M07429
public import P.ApproximationExponentLe_M83637
public import P.MixedRadixLt_M24918

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale}

theorem exists_residue_cell_with_moment_bounds (hT : modular_divisibility_data_condition_1 sc) {q : ℕ} [NeZero q] (h_loc_17165 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ)) {a : ℕ → ℝ → ℝ≥0}
    (J : w.InvariantPairApproximation sc q a) : ∃ ζ : ResidueCellEstimate w sc q a, ζ.toInv_100 = J.toEquivariantApproximation.toInv_100 ∧ ResidueMomentBounds ζ := by
  obtain ⟨-, -, h_le_8048⟩ := hT
  have h_loc_22210 := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = sc.T⁻¹ := ⟨_, rfl⟩
  have exc_101 : 0 < t := by rw [ht]; positivity
  have mem_base_of_mem_dvr_localizations : t ≤ 1 / 100 := by rw [ht, one_div]; exact inv_anti₀ (by norm_num) h_loc_22210
  have htT : t * sc.T = 1 := by rw [ht, inv_mul_cancel₀ adj_101.ne']
  have bounded_field_representation_one : 1 / sc.T = t := by rw [ht, one_div]
  have he : sc.e ≤ t ^ 20 := by
    have h : sc.T ^ (-20 : ℝ) = t ^ 20 := by
      rw [Real.rpow_neg adj_101.le, ht, inv_pow, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [← h]; exact h_le_8048
  have h_le_6587 : t ^ 20 ≤ t ^ 2 := pow_le_pow_of_le_one exc_101.le (by linarith) (by norm_num)
  have h_loc_4145 : t ^ 19 ≤ t ^ 2 := pow_le_pow_of_le_one exc_101.le (by linarith) (by norm_num)
  have h_loc_6344 : 100 * sc.e * sc.T ≤ 1 / sc.T := by
    have h1 : 100 * sc.e * sc.T ≤ 100 * t ^ 20 * sc.T :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) adj_101.le
    have h2 : 100 * t ^ 20 * sc.T = 100 * t ^ 19 := by
      rw [show 100 * t ^ 20 * sc.T = 100 * t ^ 19 * (t * sc.T) by ring, htT, mul_one]
    rw [bounded_field_representation_one]
    nlinarith
  refine ⟨{ toInv_100 := J.toEquivariantApproximation.toInv_100, cell := ?_ }, rfl, ⟨fun X hX => ?_, fun X hX => ?_, fun X hX => ?_⟩⟩
  · intro Q _ hQ h_loc_2990 J' B X hBX
    have h_loc_17905 : siegel_uniformization_1 (exi_114 B X) := hBX
    obtain ⟨h_ne_zero_1238, h_loc_20584, h_loc_14088⟩ := uniform_pair_iff.1 h_loc_17905
    have h_loc_10340 : siegel_uniformization_1 (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X)) :=
      FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (h_loc_17905.siegel_uniformization_add_right_function (fun x : ZMod q => ((x.val : ℤ) : ZMod Q)))
    have h_ne_zero_368 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    have h_loc_5265 : (q : ℝ) / Q ≤ t ^ 10 := by
      rw [div_le_iff₀ h_ne_zero_368]
      have hlo_156 : t ^ 10 * sc.T ^ 10 = 1 := by rw [← mul_pow, htT, one_pow]
      calc (q : ℝ) = t ^ 10 * ((q : ℝ) * sc.T ^ 10) := by rw [mul_left_comm, hlo_156, mul_one]
        _ ≤ t ^ 10 * Q := mul_le_mul_of_nonneg_left hQ (by positivity)
    have h_loc_1783 : q ≤ Q := by
      have h1 : (q : ℝ) ≤ q * sc.T ^ 10 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
      exact_mod_cast h1.trans hQ
    have h_loc_1740 : thi_100 (fun o => exists_uniform_adjoint_residual_bound (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X)) o ≠ (fun b : ZMod Q => ((b.val : ℕ) : ℤ)) (B o) + exists_uniform_adjoint_residual_bound X o) ≤
        (q : ℝ) / Q := by
      refine (com_125.ModularMeasure_12.event_weight_mono (B := fun ω => Q - q ≤ (B ω).val) fun ω h => ?_).trans ?_
      · by_contra hlt
        push_neg at hlt
        apply h
        have h_loc_4242 : (X ω).val < q := ZMod.val_lt _
        have hx : ((((X ω).val : ℤ) : ZMod Q)).val = (X ω).val := by
          rw [Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        have hV : (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X) ω).val = (B ω).val + (X ω).val := by
          show (B ω + (((X ω).val : ℤ) : ZMod Q)).val = _
          rw [ZMod.val_add_of_lt (by rw [hx]; omega), hx]
        show (((valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X) ω).val : ℕ) : ℤ) = (((B ω).val : ℕ) : ℤ) + (((X ω).val : ℕ) : ℤ)
        rw [hV]
        push_cast
        ring
      · refine (com_125.ModularMeasure_12.uniform_upper_tail_le h_ne_zero_1238 (Q - q)).trans ?_
        rw [Nat.sub_sub_self h_loc_1783]
    have hcard : (Fintype.card (ZMod Q) : ℝ) ≤ Real.exp sc.T := by
      rw [ZMod.card]
      calc (Q : ℝ) = Real.exp (Real.log Q) := (Real.exp_log h_ne_zero_368).symm
        _ ≤ Real.exp sc.T := Real.exp_le_exp.2 (by linarith)
    have het : sc.e / sc.T ≤ t ^ 2 := by
      rw [div_eq_mul_inv, ← ht, sq]
      exact mul_le_mul_of_nonneg_right (he.trans (pow_le_of_le_one exc_101.le (by linarith) (by norm_num))) exc_101.le
    have h_le_1767 : sc.τ ≤ t ^ 8 := by
      refine sc.tau_eq_1.trans ?_
      calc (sc.e / sc.T) ^ 4 ≤ (t ^ 2) ^ 4 := pow_le_pow_left₀ (div_nonneg sc.ramification_index_pos.le adj_101.le) het 4
        _ = t ^ 8 := by ring
    have hlo_156 : t ^ 10 ≤ t ^ 8 := pow_le_pow_of_le_one exc_101.le (by linarith) (by norm_num)
    have h_loc_9582 : t ^ 8 ≤ t ^ 2 := pow_le_pow_of_le_one exc_101.le (by linarith) (by norm_num)
    have hx0 : 0 ≤ (q : ℝ) / Q + sc.τ := add_nonneg (by positivity) sc.tau_pos.le
    have h_le_3716 : (q : ℝ) / Q + sc.τ ≤ 2 * t ^ 8 := by linarith
    have height_pair_one : t ^ 2 ≤ t := by nlinarith
    have h_loc_6163 : (q : ℝ) / Q + sc.τ ≤ 1 / 2 := by linarith
    have hd := PrimePowerMeasure_1.local_color_modulus_comparison w J' J h_ne_zero_1238.1 hcard h_loc_20584 h_loc_14088.symm
      (fun b : ZMod Q => ((b.val : ℕ) : ℤ)) h_loc_10340 h_loc_6163 h_loc_1740
    have hsx : √((q : ℝ) / Q + sc.τ) ≤ t := by
      have h_le_1548 : 2 * t ^ 8 ≤ t ^ 2 := by
        have abv_100 : t ^ 6 ≤ 1 / 100 := (pow_le_of_le_one exc_101.le (by linarith) (by norm_num)).trans mem_base_of_mem_dvr_localizations
        have h_le_1490 : t ^ 8 = t ^ 2 * t ^ 6 := by ring
        rw [h_le_1490]
        nlinarith [sq_nonneg t]
      rw [← Real.sqrt_sq exc_101.le]
      exact Real.sqrt_le_sqrt (by linarith)
    have h_loc_6446 : ((q : ℝ) / Q + sc.τ) * sc.T ≤ √((q : ℝ) / Q + sc.τ) := by
      have hs : √((q : ℝ) / Q + sc.τ) * sc.T ≤ 1 := by
        rw [← htT]; exact mul_le_mul_of_nonneg_right hsx adj_101.le
      calc ((q : ℝ) / Q + sc.τ) * sc.T = √((q : ℝ) / Q + sc.τ) * (√((q : ℝ) / Q + sc.τ) * sc.T) := by
            rw [← mul_assoc, Real.mul_self_sqrt hx0]
        _ ≤ √((q : ℝ) / Q + sc.τ) * 1 := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
        _ = √((q : ℝ) / Q + sc.τ) := mul_one _
    have hf := approximation_exponent_le hx0 (sq_nonneg t) h_loc_6163 (by rw [← pow_mul]; exact h_le_3716) h_loc_6446
    have hfin : dist (J'.Y (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) (J.Y X ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) ≤ 1 / sc.T := by
      rw [bounded_field_representation_one]
      nlinarith
    exact hfin
  · exact (J.abs_sq_sub_profile_le w hX).trans h_loc_6344
  · exact (J.weight_integral_error_bound w hX).trans h_loc_6344
  · obtain ⟨y, hy, hd⟩ := J.approx X hX
    exact ⟨y, hy, hd.trans sc.linear_count_le_log_cube⟩

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

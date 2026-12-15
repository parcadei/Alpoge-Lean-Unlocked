module

public import P.ResidueDerivationData_M23050
public import P.SmulNonnegativeFamily_M74013
public import P.WeightSequenceBounds_M70123
public import P.LogBoundsOfExpWindow_M67556
public import P.SqRpowEqRpowTwoMul_M15472
public import P.MidpointApproximationComparison_M84415
public import P.SmulFinsetSumCharacter_M32095
public import P.ZeroMemPolarCone_M19271
public import P.BilinearFormShiftBound_M81768
public import P.ExistsUniformWeightPowerBound_M38826
public import P.MatrixFamilyPairingComm_M10674

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ModularMeasure_6.ResidueClassMeasures.ResidueMeasures

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone Had_100

theorem valuation_matrix_pairing_eq_zero {w : com_125.FlatUltrafilterModel} {Γ Δ : Type} {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Indep Z Z') (hZ' : Loc Z')
    {y : w.A.M.F} (hy : y.mul_volume_ball_le_lintegral_of_circle_average = 0) (hfix : bou_100 Z y) : matrix_family_bilinear_form y (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z') = 0 := by
  have lie_103 : mem_polar_cone_1 (0 : w.A.M.F) := fun p _ => by simp
  have h' := (polar_cone_of_indep h (mem_polar_cone_of_action_eq_zero hy) lie_103 (by rw [box_zero_eq_top]; exact mem_polar_cone_of_action_eq_zero hy) hfix (box_cone_and_is_closed_of_bounded_parameters Z).1.zero
    (box_cone_and_is_closed_of_bounded_parameters Z').1.zero (bounded_parameter_set_of_loc (W := w.A.toNormalizedMeasureAction) hZ')).2.1
  rw [box_zero_eq_top, zero_box_add_1, bilinear_form_zero_right, bilinear_form_zero_left, add_zero] at h'
  exact h'

theorem nonnegative_family_bound_smul_5 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (t : ℝ≥0) : nonnegative_function_family_bound n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB m μ) bot_le
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti m μ) bot_le
  · funext μ; simp [hz m hm']

theorem family_bound_add_1 {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hb : nonnegative_function_family_bound n b) : nonnegative_function_family_bound n (a + b) := by
  obtain ⟨am, ⟨A, hA⟩, directional_valuation_bounds, az⟩ := ha
  obtain ⟨bounded_rename_monomial_mul_var, ⟨B, hB⟩, bounded_aeval_int, exists_common_pullback_ring⟩ := hb
  refine ⟨fun m => (am m).add (bounded_rename_monomial_mul_var m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (directional_valuation_bounds m μ) (bounded_aeval_int m μ), fun m hm => ?_⟩
  simp [az m hm, exists_common_pullback_ring m hm]

theorem ball_bound_smul_2 {transfer_invariant_valuation_predicate : FiniteSetWithZeroAndFinset} {a : ℕ → ℝ → ℝ≥0} (h : transfer_invariant_valuation_predicate.is_ball_bound a) (t : ℝ≥0) : transfer_invariant_valuation_predicate.is_ball_bound (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [h.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [h.2 m μ hμ, mul_zero]

theorem ball_bound_add_2 {transfer_invariant_valuation_predicate : FiniteSetWithZeroAndFinset} {a b : ℕ → ℝ → ℝ≥0} (ha : transfer_invariant_valuation_predicate.is_ball_bound a) (hb : transfer_invariant_valuation_predicate.is_ball_bound b) :
    transfer_invariant_valuation_predicate.is_ball_bound (a + b) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.add_apply]; rw [ha.1 m i hi μ hμ μ' hμ', hb.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.add_apply]; rw [ha.2 m μ hμ, hb.2 m μ hμ, add_zero]

theorem half_add_le_right {a b : ℕ → ℝ → ℝ≥0} (h : ∀ j μ, a j μ ≤ b j μ) (j : ℕ) (μ : ℝ) :
    ((1 / 2 : ℝ≥0) • (a + b)) j μ ≤ b j μ := by
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  have h1 := h j μ
  have e : (1 / 2 : ℝ≥0) * (b j μ + b j μ) = b j μ := by rw [← two_mul, ← mul_assoc]; norm_num
  calc (1 / 2 : ℝ≥0) * (a j μ + b j μ) ≤ (1 / 2 : ℝ≥0) * (b j μ + b j μ) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 le_rfl) bot_le
    _ = b j μ := e

theorem scale_rpow_le_log {T x : ℝ} (hT : 1 ≤ T)
    (log_terms_le_fractional_powers : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ))
    (hlo : Real.exp (T ^ (1 / 2000 : ℝ)) ≤ x) (hhi : x ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21) :
    T ^ (1 / 2000 : ℝ) ≤ Real.log x ∧ Real.log x ≤ T ^ (1 / 1000 : ℝ) := by
  have hE : 0 < Real.exp (T ^ (1 / 2000 : ℝ)) := Real.exp_pos _
  have adj_101 : 0 < T := by linarith
  constructor
  · calc T ^ (1 / 2000 : ℝ) = Real.log (Real.exp (T ^ (1 / 2000 : ℝ))) := (Real.log_exp _).symm
      _ ≤ Real.log x := Real.log_le_log hE hlo
  · calc Real.log x ≤ Real.log (Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21) := Real.log_le_log (hE.trans_le hlo) hhi
      _ = T ^ (1 / 2000 : ℝ) + 21 * Real.log T := by
        rw [Real.log_mul hE.ne' (by positivity), Real.log_exp, Real.log_pow]; push_cast; ring
      _ ≤ _ := log_terms_le_fractional_powers

theorem exists_separated_moduli {T : ℝ} (hT : 4 ≤ T)
    (log_terms_le_fractional_powers : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ)) {q : ℕ} (hq : 0 < q)
    (h_loc_17165 : Real.log q ≤ T ^ (1 / 2000 : ℝ)) :
    ∃ Q Q₂ : ℕ, 0 < Q ∧ 0 < Q₂ ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ (Q : ℝ) * T ^ 10 ≤ Q₂ ∧
      (T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧ Real.log Q ≤ T ^ (1 / 1000 : ℝ)) ∧
      (T ^ (1 / 2000 : ℝ) ≤ Real.log Q₂ ∧ Real.log Q₂ ≤ T ^ (1 / 1000 : ℝ)) := by
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have number_field_polynomial_4 : 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) := Real.one_le_exp (by positivity)
  have h_ne_zero_1243 : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ pol_110
  have h_le_4120 : 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 := one_le_mul_of_one_le_of_one_le number_field_polynomial_4 h_ne_zero_1243
  have h_loc_22238 : (q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) := by
    have tan_101 : (0 : ℝ) < q := by exact_mod_cast hq
    calc (q : ℝ) = Real.exp (Real.log q) := (Real.exp_log tan_101).symm
      _ ≤ _ := Real.exp_le_exp.mpr h_loc_17165
  have h2 : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 + 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 := by
    have h4 : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * 4 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * T :=
      mul_le_mul_of_nonneg_left hT (by positivity)
    calc Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 + 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * 4 / 2 := by linarith
      _ ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * T / 2 := by linarith
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 := by ring
  obtain ⟨Q, h_le_947, h_loc_8283⟩ : ∃ Q : ℕ, (Q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 ∧
      Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 ≤ Q :=
    ⟨⌊Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2⌋₊, Nat.floor_le (by positivity), by
      have h1 := Nat.lt_floor_add_one (Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2)
      linarith⟩
  obtain ⟨Q₂, h_lt_1235, h_loc_23761⟩ : ∃ Q₂ : ℕ, (Q : ℝ) * T ^ 10 ≤ Q₂ ∧ (Q₂ : ℝ) < Q * T ^ 10 + 1 :=
    ⟨⌈(Q : ℝ) * T ^ 10⌉₊, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have hC : 4 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by
    have h := mul_le_mul (mul_le_mul h_le_4120 h_ne_zero_1243 zero_le_one (by positivity)) hT (by norm_num) (by positivity)
    calc (4 : ℝ) = 1 * 1 * 4 := by norm_num
      _ ≤ _ := h
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by ring
  have hA : (Q : ℝ) * T ^ 10 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 / 2 := by
    calc (Q : ℝ) * T ^ 10 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 * T ^ 10 :=
          mul_le_mul_of_nonneg_right h_le_947 (by positivity)
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 / 2 := by ring
  have h_le_784 : Real.exp (T ^ (1 / 2000 : ℝ)) ≤ Q := (le_mul_of_one_le_right (by positivity) h_ne_zero_1243).trans h_loc_8283
  have h_loc_969 : (Q : ℝ) ≤ Q * T ^ 10 := le_mul_of_one_le_right (by positivity) h_ne_zero_1243
  have h_ne_zero_368 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) h_le_784
  have h_loc_5274 : T ^ 11 ≤ T ^ 21 := pow_le_pow_right₀ pol_110 (by norm_num)
  have hEpos : 0 < Real.exp (T ^ (1 / 2000 : ℝ)) := Real.exp_pos _
  have h_loc_22335 : (Q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by
    have : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 :=
      mul_le_mul_of_nonneg_left h_loc_5274 hEpos.le
    have : 0 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 := by positivity
    linarith
  refine ⟨Q, Q₂, by exact_mod_cast h_ne_zero_368, by exact_mod_cast (lt_of_lt_of_le h_ne_zero_368 (h_loc_969.trans h_lt_1235)), ?_, h_lt_1235,
    scale_rpow_le_log pol_110 log_terms_le_fractional_powers h_le_784 h_loc_22335, scale_rpow_le_log pol_110 log_terms_le_fractional_powers (h_le_784.trans (h_loc_969.trans h_lt_1235)) (by linarith)⟩
  exact (mul_le_mul_of_nonneg_right h_loc_22238 (by positivity)).trans h_loc_8283

theorem residue_approximation_error_bound {sc : RationalUltrascale} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {N : ℝ} (lie_103 : 0 ≤ N) (hN : N ≤ 2 * sc.T ^ (1 / 1000 : ℝ)) :
    1 / sc.T + prime_power_residue_family_condition.neg_mul_error_bound sc 2 ^ 2 / 50 + prime_power_residue_family_condition.neg_mul_error_bound sc 2 + N * (4 * prime_power_residue_family_condition.neg_mul_error_bound sc 2 + sc.T ^ (-(1 / 20 : ℝ)) + 1 / sc.T) ≤
      prime_power_residue_family_condition.neg_mul_error_bound sc 3 := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have intertwine_transformed_operator : prime_power_residue_family_condition.neg_mul_error_bound sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by unfold prime_power_residue_family_condition.neg_mul_error_bound; norm_num
  have h_loc_4200 : prime_power_residue_family_condition.neg_mul_error_bound sc 3 = sc.T ^ (-(1 / 27 : ℝ)) := by unfold prime_power_residue_family_condition.neg_mul_error_bound; norm_num
  set b := sc.T ^ (-(1 / 20 : ℝ)) with hb
  set s := sc.T ^ (1 / 1000 : ℝ) with hs
  have analytic_polynomial_condition_of_special_linear : 0 ≤ b := Real.rpow_nonneg adj_101.le _
  have hs1 : 1 ≤ s := Real.one_le_rpow pol_110 (by norm_num)
  have h_le_4397 : prime_power_residue_family_condition.neg_mul_error_bound sc 2 ≤ b := by rw [intertwine_transformed_operator]; exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_le_8048 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 2 := by rw [intertwine_transformed_operator]; exact Real.rpow_nonneg adj_101.le _
  have h_le_3035 : prime_power_residue_family_condition.neg_mul_error_bound sc 2 ≤ 1 := by rw [intertwine_transformed_operator]; exact Real.rpow_le_one_of_one_le_of_nonpos pol_110 (by norm_num)
  have hle_123 : 1 / sc.T ≤ b := by
    rw [hb, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have hsq : prime_power_residue_family_condition.neg_mul_error_bound sc 2 ^ 2 / 50 ≤ b := by nlinarith
  have qua_113 : s * b = sc.T ^ (-(49 / 1000 : ℝ)) := by rw [hs, hb, ← Real.rpow_add adj_101]; norm_num
  have h12 : (20 : ℝ) ≤ sc.T ^ (323 / 27000 : ℝ) := by
    have e1 : (10 : ℝ) ^ (50 : ℝ) = ((10 : ℝ) ^ (5000 : ℝ)) ^ (1 / 100 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    have e2 : (10 : ℝ) ^ (5000 : ℝ) = (10 : ℝ) ^ (5000 : ℕ) := by exact_mod_cast Real.rpow_natCast (10 : ℝ) 5000
    have spe_100 : (10 : ℝ) ^ (50 : ℝ) = (10 : ℝ) ^ (50 : ℕ) := by exact_mod_cast Real.rpow_natCast (10 : ℝ) 50
    have h1 : (10 : ℝ) ^ (50 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
      rw [e1, e2]; exact Real.rpow_le_rpow (by positivity) hT.1 (by norm_num)
    have h2 : sc.T ^ (1 / 100 : ℝ) ≤ sc.T ^ (323 / 27000 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    have h3 : (20 : ℝ) ≤ (10 : ℝ) ^ (50 : ℝ) := by rw [spe_100]; norm_num
    linarith
  have hsplit : sc.T ^ (-(1 / 27 : ℝ)) = sc.T ^ (-(49 / 1000 : ℝ)) * sc.T ^ (323 / 27000 : ℝ) := by
    rw [← Real.rpow_add adj_101]; norm_num
  have matrix_comparison_of_local_data : 0 ≤ sc.T ^ (-(49 / 1000 : ℝ)) := Real.rpow_nonneg adj_101.le _
  have hfin : 20 * (s * b) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 3 := by
    rw [qua_113, h_loc_4200, hsplit]; nlinarith
  have combine_arithmetic_bounds : 4 * prime_power_residue_family_condition.neg_mul_error_bound sc 2 + b + 1 / sc.T ≤ 6 * b := by linarith
  have h_le_2509 : N * (4 * prime_power_residue_family_condition.neg_mul_error_bound sc 2 + b + 1 / sc.T) ≤ 2 * s * (6 * b) :=
    mul_le_mul hN combine_arithmetic_bounds (by positivity) (by positivity)
  have h_le_1942 : b ≤ s * b := le_mul_of_one_le_left analytic_polynomial_condition_of_special_linear hs1
  nlinarith

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ModularMeasure_6.ResidueClassMeasures.ResidueMeasures

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ModularMeasure_6.ResidueClassMeasures

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {transfer_invariant_valuation_predicate : FiniteSetWithZeroAndFinset} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem residue_moment_add (H : ResidueDerivationData w sc transfer_invariant_valuation_predicate q q' p g g' top lam)
    {ζ₁ : ResidueCellEstimate w sc q (p + (1 - lam) • g')} {ζ₂ : ResidueCellEstimate w sc q' g} {ζ : ResidueCellEstimate w sc q (p + (1 - lam) • g)}
    (hζ₁ : prime_power_residue_family_condition.ResidueMomentBounds ζ₁) (hζ₂ : prime_power_residue_family_condition.ResidueMomentBounds ζ₂) (hζ : prime_power_residue_family_condition.ResidueMomentBounds ζ)
    {Z : characteristic_locus → ZMod q} {X' : characteristic_locus → ZMod q'} (h_loc_11117 : siegel_uniformization_1 fun o => (Z o, X' o)) :
    isi_100 (ζ.Y Z) ^ 2 - prime_power_residue_family_condition.neg_mul_error_bound sc 3 ≤ matrix_family_bilinear_form ((ζ₁.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ (1 - lam) • ζ₂.Y X') ⊞₂ lam • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X') (ζ.Y Z) := by
  classical
  have hT := H.exists_small_power_specialization
  have h_loc_18944 : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) hT.1
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have integral_base_eq : (4 : ℝ) ≤ sc.T := by linarith
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_mem_1226 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨Q, Q₂, h_ne_zero_368, h_loc_5132, h_loc_1783, h_loc_20916, ⟨h_loc_8283, h_le_947⟩, ⟨h_lt_1235, h_loc_23761⟩⟩ :=
    ResidueMeasures.exists_separated_moduli integral_base_eq H.log_terms_le_fractional_powers h_mem_1226 H.augmented_variable
  haveI : NeZero Q := ⟨h_ne_zero_368.ne'⟩
  haveI : NeZero Q₂ := ⟨h_loc_5132.ne'⟩
  obtain ⟨⟨h_loc_22486, h_loc_16132⟩, ⟨h_arg_4290, h_loc_2999⟩, ⟨h_loc_1150, h_arg_6199⟩, -, -⟩ := exists_residue_moment H
  have int_109 : siegel_uniformization_1 Z := siegel_uniformization_1.exists_level_three_translate (E' := X') h_loc_11117
  have hX' : siegel_uniformization_1 X' := siegel_uniformization_1.snd (E := Z) h_loc_11117
  have hI : Indep Z X' := siegel_uniformization_1.alg_100 h_loc_11117
  have sp := H.concatenate_intervals.1
  have sg := H.concatenate_intervals.2.1
  have stop := H.concatenate_intervals.2.2.2
  have sum_vanishes_iff_on_uniqueness_sets := H.tiles.1
  have tg := H.tiles.2.1
  have h_loc_2529 := H.tiles.2.2.2
  have integral_polynomial_condition_holds_3 := ResidueMeasures.nonnegative_family_bound_smul_5 sg (1 - lam)
  have transcendental_coordinate_one := ResidueMeasures.ball_bound_smul_2 tg (1 - lam)
  have uniform_bound_self_adjoint_integral_matrix := ResidueMeasures.family_bound_add_1 sp integral_polynomial_condition_holds_3
  have ta := ResidueMeasures.ball_bound_add_2 sum_vanishes_iff_on_uniqueness_sets transcendental_coordinate_one
  have hcg : ∀ j μ, ((1 - lam) • g) j μ ≤ (1 - lam) * g' j μ := fun j μ => by
    simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (H.standard_growth_le j μ) bot_le
  have hat : ∀ j μ, (p + (1 - lam) • g) j μ ≤ top j μ := fun j μ => by
    rw [Pi.add_apply]
    exact le_trans (add_le_add le_rfl (hcg j μ)) (H.le_top j μ)
  have hpa : ∀ j μ, p j μ ≤ (p + (1 - lam) • g) j μ := fun j μ => by rw [Pi.add_apply]; exact le_self_add
  have hca : ∀ j μ, ((1 - lam) • g) j μ ≤ (p + (1 - lam) • g) j μ := fun j μ => by
    rw [Pi.add_apply]; exact le_add_self
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ j μ, p j μ ≤ top j μ := fun j μ => (hpa j μ).trans (hat j μ)
  have hct : ∀ j μ, ((1 - lam) • g) j μ ≤ top j μ := fun j μ => (hca j μ).trans (hat j μ)
  have submodule_bound_of_uniform_bounds := ResidueMeasures.nonnegative_family_bound_smul_5 (ResidueMeasures.family_bound_add_1 sp uniform_bound_self_adjoint_integral_matrix) (1 / 2)
  have mem_term_of_equivariance := ResidueMeasures.ball_bound_smul_2 (ResidueMeasures.ball_bound_add_2 sum_vanishes_iff_on_uniqueness_sets ta) (1 / 2)
  have hm1 : ∀ j μ, ((1 / 2 : ℝ≥0) • (p + (p + (1 - lam) • g))) j μ ≤ top j μ := fun j μ =>
    (ResidueMeasures.half_add_le_right hpa j μ).trans (hat j μ)
  obtain ⟨LieBracketRetractConditions⟩ := (H.exists_uniform_prime_thresholds p sp sum_vanishes_iff_on_uniqueness_sets exists_ad_nilpotent_eigenvector_of_row_pairings).1 Q h_loc_8283 h_le_947
  obtain ⟨h_arg_4510⟩ := (H.exists_uniform_prime_thresholds p sp sum_vanishes_iff_on_uniqueness_sets exists_ad_nilpotent_eigenvector_of_row_pairings).1 Q₂ h_lt_1235 h_loc_23761
  obtain ⟨MatrixParameterBounds⟩ := (H.exists_uniform_prime_thresholds _ uniform_bound_self_adjoint_integral_matrix ta hat).1 Q h_loc_8283 h_le_947
  obtain ⟨GradedVanishingFiltration⟩ := (H.exists_uniform_prime_thresholds top stop h_loc_2529 fun _ _ => le_rfl).1 Q h_loc_8283 h_le_947
  obtain ⟨h_arg_4518⟩ := (H.exists_uniform_prime_thresholds _ submodule_bound_of_uniform_bounds mem_term_of_equivariance hm1).1 Q h_loc_8283 h_le_947
  obtain ⟨h_arg_10906, h_arg_1540⟩ := (H.exists_uniform_prime_thresholds _ submodule_bound_of_uniform_bounds mem_term_of_equivariance hm1).2.1
  have hsupp : ∀ b : ℕ → ℝ → ℝ≥0, (∀ j μ, b j μ ≤ top j μ) → ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < sc.lo :=
    fun b hb m μ h => GradedVanishingFiltration.supp m μ fun h0 => h (le_antisymm ((hb m μ).trans h0.le) zero_le)
  have bounded_field_representation_one : ∀ b : ℕ → ℝ → ℝ≥0, (∀ j μ, b j μ ≤ top j μ) → ∀ m μ, b m μ ≤ 1 :=
    fun b hb m μ => (hb m μ).trans (GradedVanishingFiltration.le_one m μ)
  have log_height_add_le_of_finrank_le : profile_comparison sc.n (p + (1 - lam) • g) (p + (1 - lam) • g) =
      profile_comparison sc.n p (p + (1 - lam) • g) + profile_comparison sc.n ((1 - lam) • g) (p + (1 - lam) • g) :=
    prime_power_residue_family_condition.IntegrableFunctions_11.profile_comparison_add_left sc.n p ((1 - lam) • g) (p + (1 - lam) • g)
      (prime_power_residue_family_condition.IntegrableFunctions_11.integrable_of_bounded_support sp.1 uniform_bound_self_adjoint_integral_matrix.1 (bounded_field_representation_one p exists_ad_nilpotent_eigenvector_of_row_pairings) (bounded_field_representation_one _ hat) (hsupp p exists_ad_nilpotent_eigenvector_of_row_pairings))
      (prime_power_residue_family_condition.IntegrableFunctions_11.integrable_of_bounded_support integral_polynomial_condition_holds_3.1 uniform_bound_self_adjoint_integral_matrix.1 (bounded_field_representation_one _ hct) (bounded_field_representation_one _ hat) (hsupp _ hct))
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := sc.ω.sum_fiber_eq_sum_sigma
    rw [h] at h1
    simp at h1
  have hw := sc.exists_computable_growth_exponent P hP
  have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.seven_le_mem P hP
  have h_le_6454 : (1 : ℝ) ≤ sc.Y := by linarith [hw.2]
  have h_loc_3952 : profile_comparison sc.n (p + (1 - lam) • g) (p + (1 - lam) • g) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (profile_comparison_self_le_log uniform_bound_self_adjoint_integral_matrix.1 (bounded_field_representation_one _ hat) h_le_6454 fun m μ h => by
      obtain ⟨h1, h2⟩ := hsupp _ hat m μ h
      exact ⟨h1, h2.trans_le (hw.1.trans hw.2)⟩).trans hT.2.1
  have hn := abs_le.mp (hζ.norm_sq_eq_step_sum Z int_109)
  have lie_103 := matrix_norm_nonneg (ζ.Y Z)
  have hs1 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow pol_110 (by norm_num)
  have h_loc_21124 : 1 / sc.T ≤ 1 := (div_le_one adj_101).2 pol_110
  have h_le_6503 : isi_100 (ζ.Y Z) ≤ 2 * sc.T ^ (1 / 1000 : ℝ) := by nlinarith [hn.2, h_loc_3952, h_loc_21124, hs1, lie_103]
  have hq : (q' : ℝ) * sc.T ^ 4 ≤ q :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 (by norm_num)) (by positivity)).trans H.qq
  have hlo_172 : (q' : ℝ) ≤ q := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ pol_110)).trans hq
  have h_loc_19535 : (q : ℝ) ≤ Q := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ pol_110)).trans h_loc_1783
  have h_loc_12463 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have hshift := prime_power_residue_family_condition.invariant_pair_modulus_estimate (a := p) (θ := lam) H.residue_inf_pp_le_of_valuation_le H.bounded_basis_of_large_gap h_loc_1783 h_le_947 hT LieBracketRetractConditions h_loc_20916 h_loc_23761 h_arg_4510 h_loc_16132
    (β := X') hX'.1 hX'
    (by
      rw [hX'.H, ZMod.card]
      exact (Real.log_le_log h_loc_12463 (hlo_172.trans h_loc_19535)).trans h_le_947)
    int_109 hI (fun d : ZMod q' => -((d.val : ℕ) : ℤ)) (fun d => by
      have wed_100 : ((d.val : ℕ) : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt d).le
      have habs : |((-((d.val : ℕ) : ℤ) : ℤ) : ℝ)| = ((d.val : ℕ) : ℝ) := by
        push_cast; rw [abs_neg]; exact abs_of_nonneg (by positivity)
      rw [habs]
      calc ((d.val : ℕ) : ℝ) * sc.T ^ 4 ≤ (q' : ℝ) * sc.T ^ 4 :=
            mul_le_mul_of_nonneg_right wed_100 (by positivity)
        _ ≤ (q : ℝ) := hq)
  have h_loc_20222 : valuation_of_directional_difference Z ((fun d : ZMod q' => -((d.val : ℕ) : ℤ)) ∘ X') = fun o => Z o - ((X' o).val : ZMod q) := by
    funext o; simp [valuation_of_directional_difference, sub_eq_add_neg]
  rw [h_loc_20222] at hshift
  have h1 := prime_power_residue_family_condition.midpoint_approximation_comparison h_loc_1783 h_le_947 hT LieBracketRetractConditions MatrixParameterBounds h_arg_4518 h_arg_1540 h_loc_16132 hζ int_109
  have hsum := residue_cell_comparison_1 H hζ₁ hζ₂ h_loc_16132 h_loc_2999 h_arg_6199 h_loc_11117
  have hF0 : matrix_family_bilinear_form (ζ.Y Z) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X') = 0 :=
    ResidueMeasures.valuation_matrix_pairing_eq_zero hI hX'.1 (ζ.mean Z int_109) (ζ.fix Z int_109)
  have hlo_102 : profile_comparison sc.n ((1 - lam) • g) (p + (1 - lam) • g) - prime_power_residue_family_condition.neg_mul_error_bound sc 2 ≤
      matrix_family_bilinear_form (h_arg_4290.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_loc_1150.Y X') (ζ.Y Z) :=
    residue_moment_estimate_3 H h_loc_2999 h_arg_6199 uniform_bound_self_adjoint_integral_matrix ta hat hζ h_loc_11117
  set l := ζ.Y Z with hl
  set F := witt_lift_matrix_condition w.A.toNormalizedMeasureAction X' with hF
  set upper_half_plane_quadruple : characteristic_locus → ZMod q := fun o => Z o - ((X' o).val : ZMod q) with h_loc_2056
  set e := h_loc_22486.Y upper_half_plane_quadruple ⊞₂ lam • F with he
  set e' := h_loc_22486.Y Z ⊞₂ lam • F with lie_bracket_eq_zero_of_ne
  set f := h_arg_4290.Y upper_half_plane_quadruple ⊞₂ h_loc_1150.Y X' with hf
  set place_specialization_with_period_witness := (ζ₁.Y upper_half_plane_quadruple ⊞₂ (1 - lam) • ζ₂.Y X') ⊞₂ lam • F with hQp
  have L1 := (abs_le.mp ((Ari_102.MetricCone.pairing_sub_profile_bound l place_specialization_with_period_witness (e ⊞₂ f)).trans
    (mul_le_mul_of_nonneg_left hsum lie_103))).1
  have L2 := Ari_102.MetricCone.pairing_box_add_of_opposite l e f
  have period_coordinate_list := (abs_le.mp ((Ari_102.MetricCone.pairing_sub_profile_bound l e e').trans (mul_le_mul_of_nonneg_left hshift lie_103))).1
  have exponential_coordinate_list := Ari_102.MetricCone.pairing_box_add_of_opposite l (h_loc_22486.Y Z) (lam • F)
  have lie_trace_nondegeneracy : matrix_family_bilinear_form l (lam • F) = 0 := by rw [Ari_102.MetricCone.matrix_family_bilinear_form_smul_right, hF0, mul_zero]
  have mv_polynomial_continuity_condition : matrix_family_bilinear_form l f = matrix_family_bilinear_form f l := Ari_102.MetricCone.matrix_family_pairing_comm l f
  have PadicLieComparison : matrix_family_bilinear_form l (h_loc_22486.Y Z) = matrix_family_bilinear_form (h_loc_22486.Y Z) l := Ari_102.MetricCone.matrix_family_pairing_comm _ _
  have polynomial_continuity_condition_17 := (abs_le.mp h1).1
  have hnum := ResidueMeasures.residue_approximation_error_bound hT lie_103 h_le_6503
  have hpos : 0 ≤ isi_100 l * (sc.T ^ (-(1 / 20 : ℝ)) + 1 / sc.T) := by positivity
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : isi_100 l * (4 * prime_power_residue_family_condition.neg_mul_error_bound sc 2 + sc.T ^ (-(1 / 20 : ℝ)) + 1 / sc.T) =
      isi_100 l * (3 * prime_power_residue_family_condition.neg_mul_error_bound sc 2) + isi_100 l * prime_power_residue_family_condition.neg_mul_error_bound sc 2 + isi_100 l * (sc.T ^ (-(1 / 20 : ℝ)) + 1 / sc.T) := by ring
  rw [Ari_102.MetricCone.matrix_family_pairing_comm]
  have h_loc_20496 : -(isi_100 l * (3 * prime_power_residue_family_condition.neg_mul_error_bound sc 2)) ≤ matrix_family_bilinear_form l place_specialization_with_period_witness - matrix_family_bilinear_form l (e ⊞₂ f) := L1
  have h_le_631 : matrix_family_bilinear_form l e + matrix_family_bilinear_form l f ≤ matrix_family_bilinear_form l (e ⊞₂ f) := L2
  have A1 : matrix_family_bilinear_form l e + matrix_family_bilinear_form l f - isi_100 l * (3 * prime_power_residue_family_condition.neg_mul_error_bound sc 2) ≤ matrix_family_bilinear_form l place_specialization_with_period_witness := by linarith [h_loc_20496, h_le_631]
  have A2 : matrix_family_bilinear_form l (h_loc_22486.Y Z) - isi_100 l * prime_power_residue_family_condition.neg_mul_error_bound sc 2 ≤ matrix_family_bilinear_form l e := by linarith [period_coordinate_list, exponential_coordinate_list, lie_trace_nondegeneracy]
  have root_pairing_trichotomy_2 : profile_comparison sc.n p (p + (1 - lam) • g) - prime_power_residue_family_condition.neg_mul_error_bound sc 2 ^ 2 / 100 ≤ matrix_family_bilinear_form l (h_loc_22486.Y Z) := by linarith [PadicLieComparison, polynomial_continuity_condition_17]
  have derivative_independence : profile_comparison sc.n ((1 - lam) • g) (p + (1 - lam) • g) - prime_power_residue_family_condition.neg_mul_error_bound sc 2 ≤ matrix_family_bilinear_form l f := by linarith [mv_polynomial_continuity_condition, hlo_102]
  have differential_independence_3 : isi_100 l ^ 2 ≤ profile_comparison sc.n (p + (1 - lam) • g) (p + (1 - lam) • g) + 1 / sc.T := by linarith [hn.1]
  have he0 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 2 ^ 2 := sq_nonneg _
  linarith [A1, A2, root_pairing_trichotomy_2, derivative_independence, differential_independence_3, log_height_add_le_of_finrank_le, hnum, hpos, parabolic_lie_automorphism_exp_of_nilpotent_ad]

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ModularMeasure_6.ResidueClassMeasures

module
public import P.GaloisMeasureCondition_M05108
public import P.LocalExponentSumSubCorrection_M52190
public import P.UniformSingleCoordinate_M37135
public import P.EvalWeightedHomogeneousScale_M70872
public import P.EventuallyPlaneIntegralEstimate_M47195
public import P.EventuallyNormSubFderivLeSecondVariabl_M23836
public import P.PreservedUnderNonnegShift_M89056
public import P.Data_M99139
public import P.FamilyBoundComponent_M28500

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem galois_bound_of_measure_condition (h : galois_measure_condition_1) : galois_equivariant_approximation_condition := by
  obtain ⟨bounded_projection_weight, hW⟩ := h
  refine ⟨LogarithmicEstimates.exists_polynomial_gl_curve_of_nilpotent bounded_projection_weight, ?_⟩
  intro w T hT n j lam lo hi Y Y₀ ω q _ h_le_4595 hjn homogeneous_pred hlo hlh hhi hwi h_loc_3150 h_loc_3706 hΛ h_loc_4191 h_loc_17165
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (100 * T ^ 2) ^ (bounded_projection_weight + 1) := ⟨_, rfl⟩
  have eva_108 : ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have h1 := ω.sum_fiber_eq_sum_sigma
    rw [he, Finset.sum_empty] at h1
    norm_num at h1
  obtain ⟨P₀, hP₀⟩ := eva_108
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have hc0 : LogarithmicEstimates.exists_polynomial_gl_curve_of_nilpotent bounded_projection_weight ≠ 0 := by have := LogarithmicEstimates.one_le_exp_bound bounded_projection_weight; omega
  have h_le_3911 : T ≤ lam := (le_self_pow₀ pol_110 hc0).trans homogeneous_pred
  have h_le_5226 : (1 : ℝ) ≤ lam := by linarith
  have h_le_7177 : lam ≤ lam ^ LogarithmicEstimates.exists_polynomial_gl_curve_of_nilpotent bounded_projection_weight := le_self_pow₀ h_le_5226 hc0
  have h_loc_20189 : (1 : ℝ) ≤ lam ^ LogarithmicEstimates.exists_polynomial_gl_curve_of_nilpotent bounded_projection_weight := one_le_pow₀ h_le_5226
  have h_loc_24331 := (hwi P₀ hP₀).1
  have h_loc_16867 := (hwi P₀ hP₀).2
  have h_lt_1171 : 0 < Y := by
    have h7 : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast ω.seven_le_mem P₀ hP₀
    linarith
  have h_le_4727 : Y ≤ Real.exp T := by
    rw [← Real.exp_log h_lt_1171]; exact Real.exp_le_exp.2 h_loc_3706
  have hD : LogarithmicEstimates.Data_1 bounded_projection_weight T lam lo hi S := ⟨hT, homogeneous_pred, hlo, hlh, hhi, by linarith, hS⟩
  have h_mem_1226 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_loc_3603 : Real.log q ≤ T := (Real.log_le_iff_le_exp h_mem_1226).2 h_loc_17165
  have h_loc_13118 : 0 ≤ Y ^ n := pow_nonneg h_lt_1171.le n
  have h_mem_1963 : ∀ P ∈ ω.S, ((P : ℕ) : ℝ) ^ n ≤ Y ^ n := fun P hP =>
    pow_le_pow_left₀ (Nat.cast_nonneg _) (hwi P hP).2 n
  have h_loc_25213 : ∀ P ∈ ω.S, (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ T := by
    intro P hP
    have h_lt_117 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.prop.pos
    rw [← Real.log_pow]
    refine le_trans (Real.log_le_log (pow_pos h_lt_117 n) ?_) h_loc_3603
    calc ((P : ℕ) : ℝ) ^ n ≤ Y ^ n := h_mem_1963 P hP
      _ ≤ Y ^ n * lam ^ LogarithmicEstimates.exists_polynomial_gl_curve_of_nilpotent bounded_projection_weight := le_mul_of_one_le_right h_loc_13118 h_loc_20189
      _ ≤ q := h_loc_4191
  have hS0 : 0 < S := by linarith [hD.one_le_s]
  have hreg : UltrafilterScale ω S ((hi * S) ^ 50) :=
    ⟨by nlinarith [hD.square_scale_le], hD.pow_le_scaled_pow, hD.log_scaled_pow_le, hD.local_parameter_pow.trans hΛ⟩
  have hst : prime_family_estimate ω S n (fun (_ : Nat.Primes) (_ : Unit) => bal_100 j (Set.Ioc lo hi)) := by
    refine ⟨fun P _ => ⟨fun _ => family_bound_component hjn measurableSet_Ioc, fun _ m μ => ?_⟩, by simpa using hD.one_le_s,
      fun P hP => (h_loc_25213 P hP).trans hD.parameter_le_scale_1⟩
    have h1 : ((bal_100 j (Set.Ioc lo hi) m μ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast balanced_indices_estimate_le_one_1 j _ m μ
    linarith [hD.one_le_s]
  have h_loc_15316 : EncodingSizeBounds ω S n (fun _ : Unit => q) := fun _ => ⟨h_loc_3603.trans hD.parameter_le_scale_1, fun P hP => by
    calc 4 * ((P : ℕ) : ℝ) ^ n * S ^ 20 = ((P : ℕ) : ℝ) ^ n * (4 * S ^ 20) := by ring
      _ ≤ Y ^ n * lam ^ LogarithmicEstimates.exists_polynomial_gl_curve_of_nilpotent bounded_projection_weight := mul_le_mul (h_mem_1963 P hP) hD.four_mul_pow_le_lambda_pow (by positivity) h_loc_13118
      _ ≤ q := h_loc_4191⟩
  have h_loc_10516 : (1 : ℝ) ≤ 100 * T ^ 2 := by nlinarith
  have h_mem_195 : w.BaseChangeCompatibility ω S n (fun (_ : Nat.Primes) (_ : Unit) => bal_100 j (Set.Ioc lo hi)) (fun _ => q)
      (hi * (100 * T ^ 2) ^ bounded_projection_weight) (100 * T ^ 2)⁻¹ := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have hz : (fun (_ : Nat.Primes) (_ : Unit) => bal_100 0 (Set.Ioc lo hi)) = 0 := by
        funext P u
        exact balanced_indices_zero _
      rw [hz]
      intro X _
      exact (w.prime_weight_estimate_zero ω hS0.le n _).mono
        (mul_nonneg (by linarith [hD.one_le_hi]) (pow_nonneg (by linarith) _)) (by positivity)
    · have hinv : (T ^ LogarithmicEstimates.exists_polynomial_gl_curve_of_nilpotent bounded_projection_weight)⁻¹ ≤ 1 := by simpa using inv_anti₀ one_pos (one_le_pow₀ pol_110)
      have h_loc_6112 : (0 : ℝ) ≤ Y₀ := Nat.cast_nonneg _
      have h_loc_20046 : (Y₀ : ℝ) < ((P₀ : ℕ) : ℝ) := by exact_mod_cast (h_loc_3150 P₀ hP₀).1
      have h_loc_8362 : (Y₀ : ℝ) ≤ Y := by linarith
      have h_le_7168 : lam ^ LogarithmicEstimates.exists_polynomial_gl_curve_of_nilpotent bounded_projection_weight ≤ 2 * Y₀ := by
        nlinarith [(h_loc_3150 P₀ hP₀).2, mul_le_of_le_one_right h_loc_6112 hinv]
      have h_loc_5707 : ω.complex_realization_condition Y₀ (S ^ bounded_projection_weight)⁻¹ := fun P hP =>
        ⟨(h_loc_3150 P hP).1, (h_loc_3150 P hP).2.trans (mul_le_mul_of_nonneg_left (by linarith [hD.inv_pow_le_inv_scale_pow]) h_loc_6112)⟩
      have h_loc_5194 : (n : ℝ) * Real.log (2 * Y₀) ≤ 100 * T   ^ 2 := by
        have h2p : (0 : ℝ) < 2 * Y₀ := by linarith
        have hl : Real.log (2 * Y₀) ≤ 1 + T := by
          have e := Real.log_le_log h2p (by linarith : (2    : ℝ) * Y₀ ≤ 2 * Y)
          rw [Real.log_mul (by norm_num) h_lt_1171.ne'] at e
          linarith [Real.log_two_lt_d9]
        have hlo_200 : 0 ≤ Real.log (2 * Y₀) := Real.log_nonneg (by linarith)
        calc (n : ℝ) * Real.log (2 * Y₀) ≤ T * (1 + T) :=    mul_le_mul h_le_4595 hl hlo_200 (by linarith)
          _ ≤ 100 * T ^ 2 := by nlinarith
      have h_mem_2286 : (hi * S) ^ bounded_projection_weight ≤ Y₀ := by linarith [hD.two_mul_pow_le_scale_pow]
      have hq' : (Y₀ : ℝ) ^ n * (hi * S) ^ bounded_projection_weight ≤ q :=
        (mul_le_mul (pow_le_pow_left₀ h_loc_6112 h_loc_8362 n) hD.scale_product_pow_le
          (pow_nonneg (by linarith [hD.one_le_upper_scale]) _) h_loc_13118).trans h_loc_4191
      have h_le_2918 : (q : ℝ) ≤ Real.exp (100 * T ^ 2) := h_loc_17165.trans (Real.exp_le_exp.2 (by nlinarith))
      exact hW w ω S ((hi * S) ^ 50) (100 * T ^ 2) lo hi     Y₀ n j q hreg (by nlinarith) hD.scaled_square_pow_le h_loc_5707 h_loc_5194
        hj hjn hD.one_le_lower_scale hD.moment_bound_le_exp_neg hlh h_mem_2286 (hD.scale_product_pow_le.trans hΛ) hq' h_le_2918
  have he1 : (100 * T ^ 2)⁻¹ ≤ 1 := by simpa using inv_anti₀ one_pos h_loc_10516
  have h_loc_9104 := FlatUltrafilterModel.BaseChangeCompatibility.exit hreg hst h_loc_15316 hD.scaled_quadratic_pow_le (by positivity) he1 h_mem_195
  have h_loc_11213 : ∀ X : characteristic_locus → ZMod q, siegel_uniformization_1 X → ∀ P ∈ ω.S, ∃ E : characteristic_locus → ZMod ((P : ℕ) ^ n), modular_event_bound (local_component_lifting S) E (exists_uniform_adjoint_residual_bound X) := by
    intro X hX P hP
    obtain ⟨E, hE⟩ := exists_prime_power_coordinate_pair (m := (P : ℕ) ^ n) hX
    refine ⟨E, hE.mono ?_⟩
    have hf := (h_loc_15316 ()).2 P hP
    have h_loc_6700 : (0 : ℝ) < S ^ 20 := pow_pos hS0 20
    have h_ne_zero_1186 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := pow_nonneg (Nat.cast_nonneg _) n
    unfold local_component_lifting
    rw [inv_pow, div_le_iff₀ h_mem_1226]
    push_cast
    calc ((P : ℕ) : ℝ) ^ n = (S ^ 20)⁻¹ * (S ^ 20 * ((P : ℕ) : ℝ) ^ n) := (inv_mul_cancel_left₀ h_loc_6700.ne' _).symm
      _ ≤ (S ^ 20)⁻¹ * q :=
        mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg h_ne_zero_1186 h_loc_6700.le]) (inv_nonneg.2 h_loc_6700.le)
  obtain ⟨ζ⟩ := FlatUltrafilterModel.EquivariantApproximation.prime_measure_scale_estimate_2 (family_bound_component hjn measurableSet_Ioc) (ϱ := 1)
    (fun i μ => balanced_indices_estimate_le_one_1 j _ i μ) (S := T) h_loc_25213 hD.weierstrass_bound_of_root_heights hD.inv_fourth_pow_le_quarter h_loc_11213 h_loc_9104
  have hlo_101 := hD.valuation_derivation_change_le
  have h_le_4696 := hD.lex_product_le
  have adj_101 : 0 < T := by linarith
  have e : 1 / (4 * T) + 1 / (2 * T) = 3 / 4 * T⁻¹ := by field_simp; ring
  have hTi : 0 ≤ T⁻¹ := inv_nonneg.2 adj_101.le
  have finite_prime_condition_of_max_valuation_diff : 1 / (4 * T) = 1 / 4 * T⁻¹ := by field_simp
  obtain ⟨ζ', -⟩ := FlatUltrafilterModel.EquivariantApproximation.mono w ζ hD.weighted_sum_le_of_margin hD.prime_parameter_growth_bound
    (by simp only [NNReal.coe_one, mul_one]; linarith) le_rfl (by linarith)
  exact ⟨ζ'⟩

end com_125

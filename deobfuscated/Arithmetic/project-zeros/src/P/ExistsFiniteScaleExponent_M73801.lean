module
public import P.EvalSumElimEqAlgebraMapMul_M09839
public import P.FiniteMeasureScaleBounds_M03453
public import P.NonnegativeBoundProfile_M19487

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteProbability

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1 ExtendedRiemannHypothesis_1.CutOutInWeight_1.reindex_root_certificate ExtendedRiemannHypothesis_1.PrimePolynomialMeasure

theorem exists_finite_scale_exponent : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type}
    [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_arg_10194 US zc : ℝ},
    FiniteScaleParameters h η β r k₀ → FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S,
      (((((3 : ℕ) : ℝ≥0) * mem_103 h β r)⁻¹ : ℝ≥0) : ℝ) * Real.sqrt (prime_measure_bound_2 (P : ℕ) (coordinates_of_weight_operator β r) sc.n) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 1 := by
  refine ⟨2, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_arg_10194 US zc hN hR P hP
  have theta_pow_le_scale_1 : Θ ^ 2 ≤ sc.T := hR.env.power_le_tensor_height
  have h_loc_2794 : sc.T ^ 2 ≤ h := hR.env.cubic_splitting_bound
  have h_loc_24771 : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := hR.env.log_scale_1
  have h_loc_3961 : (coordinates_of_weight_operator β r : ℝ) ≤ Θ := hR.weight_coordinate_le_theta
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have hr1 : (1 : ℝ) ≤ coordinates_of_weight_operator β r := by
    have hpos : 0 < 60 * (r : ℝ) / β := by
      have : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_rank
      have := hN.beta_condition
      positivity
    have : 1 ≤ coordinates_of_weight_operator β r := Nat.one_le_iff_ne_zero.mpr (by
      unfold coordinates_of_weight_operator; exact (Nat.ceil_pos.mpr hpos).ne')
    exact_mod_cast this
  have h_le_5806 : (1 : ℝ) ≤ Θ := hr1.trans h_loc_3961
  have h_lt_117 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
  have h_loc_19448 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
  have exh_100 : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ Θ := by
    have := Real.log_le_log h_lt_117 h_loc_19448
    have form_nonneg_of_mem : (0 : ℝ) ≤ sc.n := by positivity
    nlinarith
  have hr0 : (0 : ℝ) ≤ coordinates_of_weight_operator β r := by positivity
  have hlo_101 : prime_measure_bound_2 (P : ℕ) (coordinates_of_weight_operator β r) sc.n ≤ 2 * Θ ^ 4 := by
    unfold prime_measure_bound_2
    have hA : (0 : ℝ) ≤ ((coordinates_of_weight_operator β r : ℝ) + 1) * (coordinates_of_weight_operator β r : ℝ) ^ 2 := by positivity
    have hB : ((coordinates_of_weight_operator β r : ℝ) + 1) * (coordinates_of_weight_operator β r : ℝ) ^ 2 ≤ (Θ + 1) * Θ ^ 2 := by
      have h1 : (coordinates_of_weight_operator β r : ℝ) + 1 ≤ Θ + 1 := by linarith
      have h2 : (coordinates_of_weight_operator β r : ℝ) ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ hr0 h_loc_3961 2
      exact mul_le_mul h1 h2 (by positivity) (by linarith)
    calc ((coordinates_of_weight_operator β r : ℝ) + 1) * (coordinates_of_weight_operator β r : ℝ) ^ 2 * (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ)
        = ((coordinates_of_weight_operator β r : ℝ) + 1) * (coordinates_of_weight_operator β r : ℝ) ^ 2 * ((sc.n : ℝ) * Real.log ((P : ℕ) : ℝ)) := by ring
      _ ≤ ((coordinates_of_weight_operator β r : ℝ) + 1) * (coordinates_of_weight_operator β r : ℝ) ^ 2 * Θ := mul_le_mul_of_nonneg_left exh_100 hA
      _ ≤ (Θ + 1) * Θ ^ 2 * Θ := mul_le_mul_of_nonneg_right hB (by linarith)
      _ ≤ 2 * Θ ^ 4 := by nlinarith [pow_pos (by linarith : (0 : ℝ) < Θ) 3]
  have h_loc_24654 : Real.sqrt (prime_measure_bound_2 (P : ℕ) (coordinates_of_weight_operator β r) sc.n) ≤ 2 * Θ ^ 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [pow_pos (by linarith : (0 : ℝ) < Θ) 4]⟩
  have hρ : (1 : ℝ) ≤ scale_threshold β r := by
    unfold scale_threshold; push_cast
    have : (0 : ℝ) ≤ r := by positivity
    linarith
  have hh : 0 < h := hN.h_pos
  have hpos : 0 < scale_by_seven_fifths h * scale_threshold β r := by unfold scale_by_seven_fifths; positivity
  have hcoe : (((((3 : ℕ) : ℝ≥0) * mem_103 h β r)⁻¹ : ℝ≥0) : ℝ) = (3 * (scale_by_seven_fifths h * scale_threshold β r))⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, mem_103, Real.coe_toNNReal _ hpos.le]
    push_cast; ring
  have hden : 4 * h ≤ 3 * (scale_by_seven_fifths h * scale_threshold β r) := by
    unfold scale_by_seven_fifths; nlinarith
  rw [hcoe]
  have adj_101 : 0 < sc.T := by linarith
  calc (3 * (scale_by_seven_fifths h * scale_threshold β r))⁻¹ * Real.sqrt (prime_measure_bound_2 (P : ℕ) (coordinates_of_weight_operator β r) sc.n)
      ≤ (4 * h)⁻¹ * (2 * Θ ^ 2) := by
        apply mul_le_mul (inv_anti₀ (by positivity) hden) h_loc_24654 (Real.sqrt_nonneg _) (by positivity)
    _ ≤ (4 * sc.T ^ 2)⁻¹ * (2 * sc.T) := by
        apply mul_le_mul (inv_anti₀ (by positivity) (by linarith)) (by linarith) (by positivity)
          (by positivity)
    _ ≤ sc.T⁻¹ := by
        rw [show (4 * sc.T ^ 2)⁻¹ * (2 * sc.T) = (2 * sc.T)⁻¹ by field_simp; ring]
        exact inv_anti₀ adj_101 (by linarith)
    _ = sc.T ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
    _ ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 1 := by
        unfold prime_power_residue_family_condition.neg_mul_error_bound
        apply Real.rpow_le_rpow_of_exponent_le pol_110
        norm_num

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteProbability

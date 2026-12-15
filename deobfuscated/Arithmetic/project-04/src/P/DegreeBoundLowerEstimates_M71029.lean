module
public import P.DirectionalDerivativeExponentialEstima_M36283
public import P.AnalyticFiniteCondition_M51628
public import P.AnalyticResidueCondition_M14875
public import P.AnalyticDifferentialProperty_M99310
public import P.DifferentialMetricCondition_M49973
public import P.AnalyticSamplingCondition_M61573
public import P.FiniteResidueCriterion_M43677
public import P.AnalyticProductEstimate_M72346
public import P.AnalyticDifferentiationProperty_M85898
public import P.FirstPeriodNeZero_M20190
public import P.UniformBoundOfParameterBounds_M69174
public import P.FirstPeriodNeZero_M70632
public import P.IntegralVanishingCombination_M65508

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1

open Real ContinuousFamily

namespace weierstrass_point_condition

private lemma degree_bound_lower_estimates {l T : ℝ} (hl : 10 ^ 8 ≤ l) (hT : l ^ 15 ≤ T) :
    192 * l ^ 9 ≤ T ∧ 10 ^ 8 * l ≤ T := by
  have h1 : 1 ≤ l := by linarith
  have abv_100 : (192 : ℝ) ≤ l ^ 6 := by
    calc (192 : ℝ) ≤ (10 ^ 8) ^ 6 := by norm_num
      _ ≤ l ^ 6 := by gcongr
  have h_le_3817 : (10 : ℝ) ^ 8 ≤ l ^ 14 := le_trans hl (le_self_pow₀ h1 (by norm_num))
  have h0 : 0 ≤ l := by linarith
  refine ⟨?_, ?_⟩
  · calc 192 * l ^ 9 ≤ l ^ 6 * l ^ 9 := by gcongr
      _ = l ^ 15 := by ring
      _ ≤ T := hT
  · calc 10 ^ 8 * l ≤ l ^ 14 * l := by gcongr
      _ = l ^ 15 := by ring
      _ ≤ T := hT

private lemma truncation_le_exp_of_le_prime_sq {p T : ℕ} {l : ℝ} (mat_106 : (p : ℝ) ≤ exp (l / 100)) (h_mem_894 : T ≤ p ^ 2) :
    (T : ℝ) ≤ exp (l / 50) := by
  calc (T : ℝ) ≤ (p : ℝ) ^ 2 := by exact_mod_cast h_mem_894
    _ ≤ exp (l / 100) ^ 2 := by gcongr
    _ = exp (l / 50) := by rw [← Real.exp_nat_mul]; ring_nf

private lemma exp_add_one_le_exp_succ_2 {x : ℝ} (hx : 0 ≤ x) : exp x + 1 ≤ exp (x + 1) := by
  have h2 : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h1 : 1 ≤ exp x := Real.one_le_exp hx
  rw [Real.exp_add]
  nlinarith

private lemma growth_factor_le_exp_mul_truncation {p N T : ℕ} {l w : ℝ} (hl : 10 ^ 8 ≤ l) (hw : 0 < w)
    (hwl : w⁻¹ ≤ exp (l / 100)) (mat_106 : (p : ℝ) ≤ exp (l / 100)) (h_lt_359 : N ≤ p ^ 4)
    (hT : l ^ 15 ≤ T) : analytic_growth_factor p N T l w ≤ exp (302 * T) := by
  obtain ⟨-, h_loc_4601⟩ := degree_bound_lower_estimates hl hT
  have h_le_3848 : (p : ℝ) ^ 4 ≤ exp (l / 25) := by
    calc (p : ℝ) ^ 4 ≤ exp (l / 100) ^ 4 := by gcongr
      _ = exp (l / 25) := by rw [← Real.exp_nat_mul]; ring_nf
  have hN : (N : ℝ) ≤ exp (l / 25) := le_trans (by exact_mod_cast h_lt_359) h_le_3848
  have hlo_148 : (p : ℝ) / w ≤ exp (l / 50) := by
    rw [div_eq_mul_inv]
    calc (p : ℝ) * w⁻¹ ≤ exp (l / 100) * exp (l / 100) := by gcongr
      _ = exp (l / 50) := by rw [← Real.exp_add]; ring_nf
  have h_loc_20011 : (2 : ℝ) ^ T ≤ exp T := by
    have h2 : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (2 : ℝ) ^ T ≤ exp 1 ^ T := by gcongr
      _ = exp T := by rw [← Real.exp_nat_mul]; ring_nf
  have hQ : 0 ≤ l / 25 + (l / 25 + T + l) + 2 * (2 * (l / 50) + 150 * l * (l ^ 7) ^ 2) := by
    have : 0 ≤ l := by linarith
    positivity
  unfold analytic_growth_factor
  calc (p : ℝ) ^ 4 * (N * 2 ^ T * exp l) * ((p / w) ^ 2 * exp (150 * l * (l ^ 7) ^ 2)) ^ 2 + 1
      ≤ exp (l / 25) * (exp (l / 25) * exp T * exp l) *
          (exp (l / 50) ^ 2 * exp (150 * l * (l ^ 7) ^ 2)) ^ 2 + 1 := by gcongr
    _ = exp (l / 25 + (l / 25 + T + l) + 2 * (2 * (l / 50) + 150 * l * (l ^ 7) ^ 2)) + 1 := by
        simp only [← Real.exp_nat_mul, ← Real.exp_add]
        congr 2
    _ ≤ exp (l / 25 + (l / 25 + T + l) + 2 * (2 * (l / 50) + 150 * l * (l ^ 7) ^ 2) + 1) :=
        exp_add_one_le_exp_succ_2 hQ
    _ ≤ exp (302 * T) := by
        apply Real.exp_le_exp.mpr
        have e : 150 * l * (l ^ 7) ^ 2 = 150 * l ^ 15 := by ring
        rw [e]
        nlinarith

private lemma truncation_order_bounds {l : ℝ} {T : ℕ} (hl : 1 ≤ l) (hT : 3 ≤ (T : ℝ)) :
    (analytic_truncation_order l T : ℝ) ≤ 3 * T ∧ 2 * (l ^ 2 * T) ≤ analytic_truncation_order l T * l ^ 7 := by
  have hlo_200 : 0 < l := by linarith
  have hx0 : 0 ≤ l ^ 2 * T / l ^ 7 := by positivity
  have h_loc_6446 : l ^ 2 * T / l ^ 7 ≤ T := by
    rw [div_le_iff₀ (by positivity)]
    have : l ^ 2 ≤ l ^ 7 := pow_le_pow_right₀ hl (by norm_num)
    have adj_101 : (0 : ℝ) ≤ T := by linarith
    nlinarith
  have hc := Nat.ceil_lt_add_one hx0
  have hc' := Nat.le_ceil (l ^ 2 * T / l ^ 7)
  unfold analytic_truncation_order
  push_cast
  refine ⟨by linarith, ?_⟩
  have e : l ^ 2 * T / l ^ 7 * l ^ 7 = l ^ 2 * T := div_mul_cancel₀ _ (by positivity)
  have h7 : 0 ≤ l ^ 7 := by positivity
  nlinarith

private lemma error_factor_le_exp_neg {p N T : ℕ} {l w : ℝ} (hl : 10 ^ 8 ≤ l) (hw : 0 < w)
    (hwl : w⁻¹ ≤ exp (l / 100)) (mat_106 : (p : ℝ) ≤ exp (l / 100)) (h_lt_359 : N ≤ p ^ 4)
    (hT : l ^ 15 ≤ T) : analytic_error_bound_2 p N T l w ≤ exp (-(3 / 2 * (l ^ 2 * T))) := by
  obtain ⟨-, h_loc_4601⟩ := degree_bound_lower_estimates hl hT
  have combined_bound_eq : (3 : ℝ) ≤ T := by nlinarith
  obtain ⟨hn3, hnl⟩ := truncation_order_bounds (by linarith : (1 : ℝ) ≤ l) combined_bound_eq
  have hM := growth_factor_le_exp_mul_truncation hl hw hwl mat_106 h_lt_359 hT
  have first_period_eq : 0 ≤ analytic_growth_factor p N T l w := by unfold analytic_growth_factor; positivity
  have h_loc_17865 : (T : ℝ) ≤ exp T := by linarith [Real.add_one_le_exp (T : ℝ)]
  have h_loc_20144 : (1800 : ℝ) ≤ exp T := by linarith [Real.add_one_le_exp (T : ℝ)]
  have exc_100 : (610 : ℝ) ≤ l ^ 2 := by nlinarith
  have adj_101 : (0 : ℝ) ≤ T := by linarith
  have hpi : 3 * (2 * (l ^ 2 * T)) ≤ π * analytic_truncation_order l T * l ^ 7 := by
    have := Real.pi_gt_three
    have h0 : 0 ≤ 2 * (l ^ 2 * T) := by positivity
    nlinarith
  have form_nonneg_of_mem : (0 : ℝ) ≤ analytic_truncation_order l T := by positivity
  have t1 : 5 * ((2 * T : ℕ) : ℝ) * (60 * analytic_truncation_order l T * exp (-(3 * l ^ 2 * T))) ≤
      exp (3 * T - 3 * (l ^ 2 * T)) := by
    push_cast
    calc 5 * (2 * (T : ℝ)) * (60 * analytic_truncation_order l T * exp (-(3 * l ^ 2 * T)))
        ≤ 5 * (2 * T) * (60 * (3 * T) * exp (-(3 * l ^ 2 * T))) := by gcongr
      _ = 1800 * T * T * exp (-(3 * l ^ 2 * T)) := by ring
      _ ≤ exp T * exp T * exp T * exp (-(3 * l ^ 2 * T)) := by gcongr
      _ = exp (3 * T - 3 * (l ^ 2 * T)) := by simp only [← Real.exp_add]; ring_nf
  have t2 : 5 * ((2 * T : ℕ) : ℝ) * (30 * analytic_growth_factor p N T l w *
      exp (-π * analytic_truncation_order l T * l ^ 7)) ≤ exp (304 * T - 6 * (l ^ 2 * T)) := by
    push_cast
    have h_lt_15 : (300 : ℝ) ≤ exp T := by linarith
    have he : exp (-π * analytic_truncation_order l T * l ^ 7) ≤ exp (-(6 * (l ^ 2 * T))) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc 5 * (2 * (T : ℝ)) * (30 * analytic_growth_factor p N T l w * exp (-π * analytic_truncation_order l T * l ^ 7))
        = 300 * T * analytic_growth_factor p N T l w * exp (-π * analytic_truncation_order l T * l ^ 7) := by ring
      _ ≤ exp T * exp T * exp (302 * T) * exp (-(6 * (l ^ 2 * T))) := by gcongr
      _ = exp (304 * T - 6 * (l ^ 2 * T)) := by simp only [← Real.exp_add]; ring_nf
  have matrix_submodule_bound_combined : 4 * analytic_growth_factor p N T l w * exp (-l ^ 2) ^ (2 * T) ≤
      exp (303 * T - 2 * (l ^ 2 * T)) := by
    have h4 : (4 : ℝ) ≤ exp T := by linarith
    calc 4 * analytic_growth_factor p N T l w * exp (-l ^ 2) ^ (2 * T)
        ≤ exp T * exp (302 * T) * exp (-l ^ 2) ^ (2 * T) := by gcongr
      _ = exp (303 * T - 2 * (l ^ 2 * T)) := by
        rw [← Real.exp_nat_mul]; simp only [← Real.exp_add]; push_cast; ring_nf
  have e1 : exp (3 * T - 3 * (l ^ 2 * T)) ≤ exp (304 * T - 2 * (l ^ 2 * T)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have e2 : exp (304 * T - 6 * (l ^ 2 * T)) ≤ exp (304 * T - 2 * (l ^ 2 * T)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have spe_100 : exp (303 * T - 2 * (l ^ 2 * T)) ≤ exp (304 * T - 2 * (l ^ 2 * T)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h3 : (3 : ℝ) ≤ exp T := by linarith
  unfold analytic_error_bound_2
  calc 5 * ((2 * T : ℕ) : ℝ) * (60 * analytic_truncation_order l T * exp (-(3 * l ^ 2 * T)) +
        30 * analytic_growth_factor p N T l w * exp (-π * analytic_truncation_order l T * l ^ 7)) +
        4 * analytic_growth_factor p N T l w * exp (-l ^ 2) ^ (2 * T)
      ≤ 3 * exp (304 * T - 2 * (l ^ 2 * T)) := by rw [mul_add]; linarith
    _ ≤ exp T * exp (304 * T - 2 * (l ^ 2 * T)) := by gcongr
    _ = exp (305 * T - 2 * (l ^ 2 * T)) := by rw [← Real.exp_add]; ring_nf
    _ ≤ exp (-(3 / 2 * (l ^ 2 * T))) := Real.exp_le_exp.mpr (by nlinarith)

private theorem real_exponential_bound : period_transformation_condition := by
  intro p N T l w hp hl hw hwl mat_106 h_loc_4601 h_mem_894 h_lt_359
  obtain ⟨h_loc_3836, h_mem_2457⟩ := degree_bound_lower_estimates hl h_loc_4601
  have h_loc_17865 := truncation_le_exp_of_le_prime_sq mat_106 h_mem_894
  have hlo_200 : 0 < l := by linarith
  have combined_bound_eq : (3 : ℝ) ≤ T := by nlinarith
  have adj_101 : (0 : ℝ) < T := by linarith
  obtain ⟨hn3, -⟩ := truncation_order_bounds (by linarith : (1 : ℝ) ≤ l) combined_bound_eq
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : 3 * exp (l / 50) ≤ exp (l ^ 2) := by
    have h3 : (3 : ℝ) ≤ exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    calc 3 * exp (l / 50) ≤ exp 2 * exp (l / 50) := by gcongr
      _ = exp (2 + l / 50) := (Real.exp_add _ _).symm
      _ ≤ exp (l ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
  refine ⟨?_, ?_, ?_⟩
  · have hn : (0 : ℝ) < analytic_truncation_order l T := by unfold analytic_truncation_order; positivity
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hn (by linarith)
  · rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [Real.add_one_le_exp (l ^ 2)])
  · intro k hk
    have hE := error_factor_le_exp_neg hl hw hwl mat_106 h_lt_359 h_loc_4601
    have h_loc_1940 : 0 ≤ analytic_error_bound_2 p N T l w := by
      unfold analytic_error_bound_2 analytic_growth_factor; positivity
    have h_mem_1543 : k ≤ T := hk.le
    have hfac : (k.factorial : ℝ) ≤ exp (T * (l / 50)) := by
      have h1 : k.factorial ≤ T ^ T := le_trans (Nat.factorial_le_pow k)
        (le_trans (Nat.pow_le_pow_left h_mem_1543 k) (Nat.pow_le_pow_right (by omega) h_mem_1543))
      calc (k.factorial : ℝ) ≤ (T : ℝ) ^ T := by exact_mod_cast h1
        _ ≤ exp (l / 50) ^ T := by gcongr
        _ = exp (T * (l / 50)) := by rw [← Real.exp_nat_mul]
    have h_le_5085 : (0 : ℝ) < 8 * l := by positivity
    have hσ : exp (-(T : ℝ)) ≤ ((8 * l) ^ (-(12 * l * l ^ 7))) ^ 2 := by
      rw [Real.rpow_def_of_pos h_le_5085, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have exh_100 : Real.log (8 * l) ≤ 8 * l := by
        linarith [Real.log_le_sub_one_of_pos h_le_5085]
      have h_loc_9582 : 0 ≤ 12 * l * l ^ 7 := by positivity
      have hm : Real.log (8 * l) * (12 * l * l ^ 7) ≤ 8 * l * (12 * l * l ^ 7) := by gcongr
      have e : 8 * l * (12 * l * l ^ 7) = 96 * l ^ 9 := by ring
      push_cast
      nlinarith
    have hR : exp (-(l ^ 2 + l)) ≤ analytic_error_bound p T l := by
      unfold analytic_error_bound
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
      rw [le_div_iff₀ (by positivity)]
      have h2 : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have pol_110 : (T : ℝ) + 1 ≤ exp 1 * exp (l / 50) := by
        nlinarith [Real.one_le_exp (by positivity : (0 : ℝ) ≤ l / 50)]
      calc exp (-(l ^ 2 + l)) * (p * (T + 1) * exp (l / 100))
          ≤ exp (-(l ^ 2 + l)) * (exp (l / 100) * (exp 1 * exp (l / 50)) * exp (l / 100)) := by
            gcongr
        _ = exp (-l ^ 2 + (1 + l / 25 - l)) := by simp only [← Real.exp_add]; ring_nf
        _ ≤ exp (-l ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
    have h_loc_23653 : exp (-((l ^ 2 + l) * T)) ≤ analytic_error_bound p T l ^ k := by
      have tangent_size_one_of_height_axioms : exp (-(l ^ 2 + l)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      calc exp (-((l ^ 2 + l) * T)) = exp (-(l ^ 2 + l)) ^ T := by
            rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ exp (-(l ^ 2 + l)) ^ k := pow_le_pow_of_le_one (by positivity) tangent_size_one_of_height_axioms h_mem_1543
        _ ≤ analytic_error_bound p T l ^ k := by gcongr
    have hpos : 0 < ((8 * l) ^ (-(12 * l * l ^ 7))) ^ 2 * analytic_error_bound p T l ^ k :=
      lt_of_lt_of_le (by positivity) (mul_le_mul hσ h_loc_23653 (by positivity) (by positivity))
    rw [div_lt_iff₀ hpos]
    have key : T * (l / 50) - 3 / 2 * (l ^ 2 * T) < -(l ^ 2 * T / 10) - T - (l ^ 2 + l) * T := by
      have h : 0 < 2 / 5 * l ^ 2 - 51 / 50 * l - 1 := by nlinarith
      nlinarith [mul_pos h adj_101]
    calc (k.factorial : ℝ) * analytic_error_bound_2 p N T l w
        ≤ exp (T * (l / 50)) * exp (-(3 / 2 * (l ^ 2 * T))) :=
          mul_le_mul hfac hE h_loc_1940 (by positivity)
      _ = exp (T * (l / 50) - 3 / 2 * (l ^ 2 * T)) := by rw [← Real.exp_add]; ring_nf
      _ < exp (-(l ^ 2 * T / 10) - T - (l ^ 2 + l) * T) := Real.exp_lt_exp.mpr key
      _ = exp (-(l ^ 2 * T / 10)) * (exp (-(T : ℝ)) * exp (-((l ^ 2 + l) * T))) := by
          simp only [← Real.exp_add]; ring_nf
      _ ≤ exp (-(l ^ 2 * T / 10)) * (((8 * l) ^ (-(12 * l * l ^ 7))) ^ 2 * analytic_error_bound p T l ^ k) := by
          gcongr

end weierstrass_point_condition

theorem weierstrass_point_criterion : weierstrass_point_condition :=
  directional_derivative_exponential_estimate analytic_finite_condition analytic_residue_condition
    analytic_differential_property differential_metric_condition analytic_sampling_condition finite_residue_criterion_3
    analytic_product_estimate analytic_differentiation_property_1 directional_derivative_bound_2 exponential_estimate
    weierstrass_point_condition.real_exponential_bound derivative_decay_estimate integral_vanishing_combination

end Corollaries_1.zilber_pink_conjecture_1

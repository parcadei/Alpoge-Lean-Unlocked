import P.ContDiffRadicalCertificate_M00768
import P.ExistsGeometricBoundOfGenerators_M32680
import P.RealFinrankComplexSpace_M17618

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w_arith.Hyperbolic_1.DifferentialIntegration.ambient_condition.ContinuousDerivatives

open w_arith.Hyperbolic_1 w_arith.Hyperbolic_1.DifferentialIntegration.ambient_condition.LocalMinimumDerivatives
  w_arith.Hyperbolic_1.DifferentialIntegration.ambient_condition.AnalyticDerivative_1

variable {n : ℕ}

def radial_profile (A : ℝ) (y : Space_1 n) : ℝ := if exists_bounded_radical_certificate y < 1 / 16 then A * exists_bounded_radical_certificate y else if exists_bounded_radical_certificate y < 1 then A else 0

theorem hyperbolic_bound_nonneg (y : Space_1 n) : 0 ≤ exists_bounded_radical_certificate y := Finset.sum_nonneg fun i _ => by positivity

theorem norm_sq_le_coordinate_bound (y : Space_1 n) : ‖y‖ ^ 2 ≤ exists_bounded_radical_certificate y := by
  have h : ‖y‖ ≤ Real.sqrt (exists_bounded_radical_certificate y) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  calc ‖y‖ ^ 2 ≤ Real.sqrt (exists_bounded_radical_certificate y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = exists_bounded_radical_certificate y := Real.sq_sqrt (hyperbolic_bound_nonneg y)

def extended_volume_bound (n : ℕ) (l A : ℝ) : ENNReal :=
  ENNReal.ofReal (4 / l * n * Real.exp (l / 4) * A) *
    ((∫⁻ y in ball (0 : Space_1 n) 1, ENNReal.ofReal (exists_bounded_radical_certificate y ^ (-((n : ℝ) - 1 / 2)))) +
      ENNReal.ofReal (16 ^ ((n : ℝ) + 1 / 2)) * volume (ball (0 : Space_1 n) 1))


theorem mul_regularized_rpow_le {t : ℝ} (ht : 0 ≤ t) (ε : ℝ) :
    t * (t + ε ^ 2) ^ (-((n : ℝ) + 1 / 2)) ≤ t ^ (-((n : ℝ) - 1 / 2)) := by
  rcases ht.eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact Real.rpow_nonneg le_rfl _
  · have h1 : (t + ε ^ 2) ^ (-((n : ℝ) + 1 / 2)) ≤ t ^ (-((n : ℝ) + 1 / 2)) :=
      Real.rpow_le_rpow_of_nonpos h (by nlinarith) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    calc t * (t + ε ^ 2) ^ (-((n : ℝ) + 1 / 2)) ≤ t * t ^ (-((n : ℝ) + 1 / 2)) :=
          mul_le_mul_of_nonneg_left h1 ht
      _ = t ^ (-((n : ℝ) - 1 / 2)) := by
          rw [show -((n : ℝ) - 1 / 2) = 1 + -((n : ℝ) + 1 / 2) by ring, Real.rpow_add h, Real.rpow_one]

theorem paired_integrals_eq_diagonal_sub {l A ε : ℝ} (hl : 0 < l) (hA : 0 ≤ A) (hε : 0 < ε) {Ω : Set (Space_1 n)}
    (h_mem_2487 : MeasurableSet Ω) {F v : Space_1 n → ℝ}
    (hF : ∀ y ∈ Ω, F y * Real.exp (-v y) ≤ 4 / l * n * radial_profile A y) :
    paired_integrals_eq_diagonal Ω F (fun y => v y - l / 4 * exists_bounded_radical_certificate y + ((n : ℝ) + 1 / 2) * Real.log (exists_bounded_radical_certificate y + ε ^ 2)) ≤
      extended_volume_bound n l A := by
  set k : ℝ := (n : ℝ) + 1 / 2
  set c₀ : ℝ := 4 / l * n * Real.exp (l / 4) * A
  have hc₀ : 0 ≤ c₀ := by positivity
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ y ∈ Ω, ENNReal.ofReal (F y * Real.exp (-(v y - l / 4 * exists_bounded_radical_certificate y + k * Real.log (exists_bounded_radical_certificate y + ε ^ 2)))) ≤
      (ball (0 : Space_1 n) 1).indicator
        (fun y => ENNReal.ofReal (c₀ * exists_bounded_radical_certificate y ^ (-((n : ℝ) - 1 / 2))) + ENNReal.ofReal (c₀ * 16 ^ k)) y := by
    intro y hy
    have hN := hyperbolic_bound_nonneg y
    have hpos : 0 < exists_bounded_radical_certificate y + ε ^ 2 := by positivity
    have hE : Real.exp (-(v y - l / 4 * exists_bounded_radical_certificate y + k * Real.log (exists_bounded_radical_certificate y + ε ^ 2))) =
        Real.exp (-v y) * (Real.exp (l / 4 * exists_bounded_radical_certificate y) * (exists_bounded_radical_certificate y + ε ^ 2) ^ (-k)) := by
      rw [Real.rpow_def_of_pos hpos, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have hX : 0 ≤ Real.exp (l / 4 * exists_bounded_radical_certificate y) * (exists_bounded_radical_certificate y + ε ^ 2) ^ (-k) := by positivity
    have hFE : F y * Real.exp (-(v y - l / 4 * exists_bounded_radical_certificate y + k * Real.log (exists_bounded_radical_certificate y + ε ^ 2))) ≤
        4 / l * n * radial_profile A y * (Real.exp (l / 4 * exists_bounded_radical_certificate y) * (exists_bounded_radical_certificate y + ε ^ 2) ^ (-k)) := by
      rw [hE, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hF y hy) hX
    by_cases h1 : exists_bounded_radical_certificate y < 1
    · have hy1 : y ∈ ball (0 : Space_1 n) 1 := by
        rw [mem_ball_zero_iff]
        nlinarith [norm_sq_le_coordinate_bound y, norm_nonneg y]
      rw [indicator_of_mem hy1]
      have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (l / 4 * exists_bounded_radical_certificate y) ≤ Real.exp (l / 4) := Real.exp_le_exp.2 (by nlinarith)
      by_cases h2 : exists_bounded_radical_certificate y < 1 / 16
      · refine le_add_right (ENNReal.ofReal_le_ofReal (hFE.trans ?_))
        simp only [radial_profile, h2, ↓reduceIte]
        have hm := mul_regularized_rpow_le (n := n) hN ε
        calc 4 / l * n * (A * exists_bounded_radical_certificate y) * (Real.exp (l / 4 * exists_bounded_radical_certificate y) * (exists_bounded_radical_certificate y + ε ^ 2) ^ (-k))
            = 4 / l * n * A * Real.exp (l / 4 * exists_bounded_radical_certificate y) * (exists_bounded_radical_certificate y * (exists_bounded_radical_certificate y + ε ^ 2) ^ (-k)) := by ring
          _ ≤ 4 / l * n * A * Real.exp (l / 4) * exists_bounded_radical_certificate y ^ (-((n : ℝ) - 1 / 2)) := by gcongr
          _ = c₀ * exists_bounded_radical_certificate y ^ (-((n : ℝ) - 1 / 2)) := by ring
      · refine le_add_left (ENNReal.ofReal_le_ofReal (hFE.trans ?_))
        simp only [radial_profile, h2, h1, ↓reduceIte]
        have h_lt_382 : (exists_bounded_radical_certificate y + ε ^ 2) ^ (-k) ≤ 16 ^ k := by
          calc (exists_bounded_radical_certificate y + ε ^ 2) ^ (-k) ≤ (1 / 16 : ℝ) ^ (-k) :=
                Real.rpow_le_rpow_of_nonpos (by norm_num) (by nlinarith) (neg_nonpos.2 (by positivity))
            _ = 16 ^ k := by
                rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num), inv_inv]
        calc 4 / l * n * A * (Real.exp (l / 4 * exists_bounded_radical_certificate y) * (exists_bounded_radical_certificate y + ε ^ 2) ^ (-k))
            ≤ 4 / l * n * A * (Real.exp (l / 4) * 16 ^ k) := by gcongr
          _ = c₀ * 16 ^ k := by ring
    · have h0 : F y * Real.exp (-(v y - l / 4 * exists_bounded_radical_certificate y + k * Real.log (exists_bounded_radical_certificate y + ε ^ 2))) ≤ 0 := by
        refine hFE.trans (le_of_eq ?_)
        have h2 : ¬ exists_bounded_radical_certificate y < 1 / 16 := fun h => h1 (h.trans (by norm_num))
        simp only [radial_profile, h1, h2, ↓reduceIte, mul_zero, zero_mul]
      rw [ENNReal.ofReal_of_nonpos h0]
      exact bot_le
  unfold paired_integrals_eq_diagonal extended_volume_bound
  calc ∫⁻ y in Ω, ENNReal.ofReal (F y * Real.exp (-(v y - l / 4 * exists_bounded_radical_certificate y + k * Real.log (exists_bounded_radical_certificate y + ε ^ 2))))
      ≤ ∫⁻ y in Ω, (ball (0 : Space_1 n) 1).indicator
        (fun y => ENNReal.ofReal (c₀ * exists_bounded_radical_certificate y ^ (-((n : ℝ) - 1 / 2))) + ENNReal.ofReal (c₀ * 16 ^ k)) y :=
        setLIntegral_mono' h_mem_2487 exists_ad_nilpotent_eigenvector_of_row_pairings
    _ ≤ ∫⁻ y, (ball (0 : Space_1 n) 1).indicator
        (fun y => ENNReal.ofReal (c₀ * exists_bounded_radical_certificate y ^ (-((n : ℝ) - 1 / 2))) + ENNReal.ofReal (c₀ * 16 ^ k)) y :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ y in ball (0 : Space_1 n) 1,
        (ENNReal.ofReal (c₀ * exists_bounded_radical_certificate y ^ (-((n : ℝ) - 1 / 2))) + ENNReal.ofReal (c₀ * 16 ^ k)) :=
        lintegral_indicator measurableSet_ball _
    _ = ENNReal.ofReal c₀ * ((∫⁻ y in ball (0 : Space_1 n) 1, ENNReal.ofReal (exists_bounded_radical_certificate y ^ (-((n : ℝ) - 1 / 2)))) +
        ENNReal.ofReal (16 ^ k) * volume (ball (0 : Space_1 n) 1)) := by
      rw [lintegral_add_right _ measurable_const, setLIntegral_const]
      simp only [ENNReal.ofReal_mul hc₀]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      ring

theorem local_weight_of_analytic_matrix (hL : matrix_analyticity_hypothesis) (hP : analytic_derivative_condition_16) (h_arg_3740 : analytic_rank_condition_2) {l R A ε : ℝ}
    (hl : 0 < l) (hR : 0 < R) (hA : 0 ≤ A) (hε : 0 < ε) {v : Space_1 n → ℝ}
    (wed_100 : ContDiffOn ℝ ∞ v (ball 0 R)) (h_loc_1296 : ∀ y ∈ ball (0 : Space_1 n) R, ∀ u, l * exists_bounded_radical_certificate u ≤ mem_weight_subgroup_of_block_diagonal v y u)
    {g : Space_1 n → ℂ} (hg : ContDiffOn ℝ ∞ g (ball 0 R))
    (con_105 : ∀ y ∈ ball (0 : Space_1 n) R, ∀ j, ‖directional_derivative g y (drop_nonpos_of_zero_direction j)‖ ^ 2 * Real.exp (-v y) ≤ radial_profile A y) :
    ∃ h : Space_1 n → ℂ, DifferentiableOn ℂ h (ball 0 R) ∧
      paired_integrals_eq_diagonal (ball 0 R) (fun y => ‖g y - h y‖ ^ 2)
        (fun y => v y - l / 4 * exists_bounded_radical_certificate y + ((n : ℝ) + 1 / 2) * Real.log (exists_bounded_radical_certificate y + ε ^ 2)) ≤
        2 * extended_volume_bound n l A := by
  set Ω : Set (Space_1 n) := ball 0 R
  set k : ℝ := (n : ℝ) + 1 / 2
  set w : Space_1 n → ℝ := fun y => v y + (-(l / 2)) * exists_bounded_radical_certificate y + k * Real.log (exists_bounded_radical_certificate y + ε ^ 2)
  set φ : Space_1 n → ℝ := fun y => l / 4 * exists_bounded_radical_certificate y
  set F : Space_1 n → ℝ := fun y => 4 / l * ∑ j, ‖directional_derivative g y (drop_nonpos_of_zero_direction j)‖ ^ 2
  have h_loc_11373 : IsOpen Ω := isOpen_ball
  have h_loc_21374 : ContDiff ℝ ∞ (fun y : Space_1 n => Real.log (exists_bounded_radical_certificate y + ε ^ 2)) :=
    cont_diff_radical_certificate.add contDiff_const |>.log fun y => by have := hyperbolic_bound_nonneg y; positivity
  have hwc : ContDiffOn ℝ ∞ w Ω :=
    (wed_100.add (contDiffOn_const.mul cont_diff_radical_certificate.contDiffOn)).add (contDiffOn_const.mul h_loc_21374.contDiffOn)
  have hw : admissible_weight_1 Ω w := by
    refine admissible_weight_of_nonneg hP h_loc_11373 hwc fun y hy u => ?_
    have hvy : ContDiffAt ℝ 2 v y := (wed_100.contDiffAt (h_loc_11373.mem_nhds hy)).of_le (by simp)
    have hn2 : ContDiffAt ℝ 2 (fun y : Space_1 n => -(l / 2) * exists_bounded_radical_certificate y) y :=
      contDiffAt_const.mul (cont_diff_radical_certificate.contDiffAt.of_le (by simp))
    have exc_100 : ContDiffAt ℝ 2 (fun y : Space_1 n => k * Real.log (exists_bounded_radical_certificate y + ε ^ 2)) y :=
      contDiffAt_const.mul (h_loc_21374.contDiffAt.of_le (by simp))
    have e1 := second_form_add (f := fun y => v y + -(l / 2) * exists_bounded_radical_certificate y) (hvy.add hn2) exc_100 u
    have e2 := second_form_add (f := v) hvy hn2 u
    have spe_100 := second_form_const_mul ((cont_diff_radical_certificate (n := n)).contDiffAt (x := y) |>.of_le (by simp)) (-(l / 2)) u
    have finite_prime_condition_of_max_valuation_diff := second_form_const_mul (h_loc_21374.contDiffAt (x := y) |>.of_le (by simp)) k u
    have integral_polynomial_hypothesis_of_aux_conditions := levi_form_log_norm_sq_add_nonneg hL hε y u
    have eval_zero_combination_eq_sq := (hL.2.2.2 n y u).1
    have hk : 0 ≤ k := by positivity
    simp only [w]
    rw [show (fun y => v y + -(l / 2) * exists_bounded_radical_certificate y + k * Real.log (exists_bounded_radical_certificate y + ε ^ 2)) =
      (fun y => v y + -(l / 2) * exists_bounded_radical_certificate y) + (fun y => k * Real.log (exists_bounded_radical_certificate y + ε ^ 2)) from rfl, e1,
      show (fun y => v y + -(l / 2) * exists_bounded_radical_certificate y) = v + (fun y => -(l / 2) * exists_bounded_radical_certificate y) from rfl, e2, spe_100, finite_prime_condition_of_max_valuation_diff, eval_zero_combination_eq_sq]
    have := h_loc_1296 y hy u
    have hu := hyperbolic_bound_nonneg u
    nlinarith [mul_nonneg hk integral_polynomial_hypothesis_of_aux_conditions]
  have hD : valuation_compatible_subalgebra Ω g F φ := by
    refine ⟨hg, contDiffOn_const.mul cont_diff_radical_certificate.contDiffOn, ?_, fun y hy => ⟨?_, fun u => ⟨?_, ?_⟩⟩⟩
    · have hfd := hg.continuousOn_fderiv_of_isOpen h_loc_11373 (by simp)
      refine continuousOn_const.mul (continuousOn_finsetSum _ fun j _ => ?_)
      refine (ContinuousOn.norm ?_).pow 2
      unfold directional_derivative
      refine ((hfd.clm_apply continuousOn_const).add
        (continuousOn_const.mul (hfd.clm_apply continuousOn_const))).div_const 2
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => by positivity)
    · rw [second_form_const_mul ((cont_diff_radical_certificate (n := n)).contDiffAt.of_le (by simp)), (hL.2.2.2 n y u).1]
      exact mul_nonneg (by positivity) (hyperbolic_bound_nonneg u)
    · have hdiff : DifferentiableAt ℝ g y :=
        (hg.contDiffAt (h_loc_11373.mem_nhds hy)).differentiableAt (by simp)
      rw [second_form_const_mul ((cont_diff_radical_certificate (n := n)).contDiffAt.of_le (by simp)), (hL.2.2.2 n y u).1]
      have := directional_derivative_square_bound hdiff u
      calc ‖directional_derivative g y u‖ ^ 2 ≤ (∑ j, ‖directional_derivative g y (drop_nonpos_of_zero_direction j)‖ ^ 2) * exists_bounded_radical_certificate u := this
        _ = F y * (l / 4 * exists_bounded_radical_certificate u) := by simp only [F]; field_simp
  obtain ⟨h, hh, h_loc_18941⟩ := h_arg_3740 n Ω g F φ w (w_arith.Hyperbolic_1.DifferentialIntegration.ambient_condition.ContinuousDerivative_4.analytic_condition_ball hL hR) hw hD
  refine ⟨h, hh, ?_⟩
  have h_loc_16884 : (w + φ) = fun y => v y - l / 4 * exists_bounded_radical_certificate y + k * Real.log (exists_bounded_radical_certificate y + ε ^ 2) := by
    funext y
    simp only [Pi.add_apply, w, φ]
    ring
  rw [← h_loc_16884]
  refine h_loc_18941.trans ?_
  gcongr
  rw [h_loc_16884]
  refine paired_integrals_eq_diagonal_sub hl hA hε measurableSet_ball fun y hy => ?_
  calc F y * Real.exp (-v y) = 4 / l * ∑ j, ‖directional_derivative g y (drop_nonpos_of_zero_direction j)‖ ^ 2 * Real.exp (-v y) := by
        simp only [F]
        rw [mul_assoc, Finset.sum_mul]
    _ ≤ 4 / l * ∑ _j : Fin n, radial_profile A y := by
        gcongr with j
        exact con_105 y hy j
    _ = 4 / l * n * radial_profile A y := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end w_arith.Hyperbolic_1.DifferentialIntegration.ambient_condition.ContinuousDerivatives

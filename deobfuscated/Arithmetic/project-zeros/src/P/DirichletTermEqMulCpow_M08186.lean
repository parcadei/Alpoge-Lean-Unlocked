module

public import P.ComplexKernel_M82095
public import P.GaloisPrimeWeight_M29208
import P.NormComplexKernelLe_M47649
import P.HasMellinPositivePart_M31519

@[expose] public section

namespace ExtendedRiemannHypothesis_1

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {sh : G → ℕ → ℝ}

namespace ContinuousMeasures_1

theorem dirichlet_term_eq_mul_cpow (σ : G) (s : ℂ) (pj : ℕ × ℕ) :
    dirichlet_term sh σ s pj = (prime_pair_shift sh σ pj : ℂ) * (pj.1 : ℂ) ^ (-((pj.2 : ℂ) * s)) := by
  unfold dirichlet_term prime_pair_shift
  split_ifs with hp
  · congr
  · simp

theorem cpow_neg_mul_nat (n m : ℕ) (s : ℂ) :
    (n : ℂ) ^ (-((m : ℂ) * s)) = (((n : ℝ) ^ m : ℝ) : ℂ) ^ (-s) := by
  rw [show -((m : ℂ) * s) = (m : ℂ) * (-s) by ring, Complex.natCast_cpow_natCast_mul]
  congr 1
  norm_cast

theorem norm_dirichlet_term_vertical (σ : G) (t : ℝ) (pj : ℕ × ℕ) :
    ‖dirichlet_term sh σ (2 + t * I) pj‖ = ‖dirichlet_term sh σ 2 pj‖ := by
  rw [dirichlet_term_eq_mul_cpow, dirichlet_term_eq_mul_cpow, norm_mul, norm_mul]
  rcases Nat.eq_zero_or_pos pj.1 with h0 | hp0
  · by_cases hc : prime_pair_shift sh σ pj = 0
    · simp [hc]
    · have eva_108 : ¬ (pj.1.Prime ∧ 1 ≤ pj.2) := fun hp => hp.1.ne_zero h0
      exact absurd (by unfold prime_pair_shift; exact if_neg eva_108) hc
  · rw [Complex.norm_natCast_cpow_of_pos hp0, Complex.norm_natCast_cpow_of_pos hp0]
    congr 2
    simp

theorem summable_norm_dirichlet_term (D : FiniteComplexExpansion sh) (σ : G) :
    Summable fun pj : ℕ × ℕ => ‖dirichlet_term sh σ 2 pj‖ :=
  summable_norm_iff.2 (D.specializes_to_endomorphism_polynomial σ 2 (by norm_num)).summable

theorem measurable_dirichlet_term_vertical (σ : G) (pj : ℕ × ℕ) :
    Measurable fun t : ℝ => dirichlet_term sh σ (2 + t * I) pj := by
  simp only [dirichlet_term_eq_mul_cpow]
  exact measurable_const.mul (measurable_const.pow
    (by fun_prop : Continuous fun t : ℝ => -((pj.2 : ℂ) * (2 + (t : ℂ) * I))).measurable)

theorem norm_complex_kernel_le_quadratic {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) (t : ℝ) :
    ‖complex_kernel_3 ξ h (2 + t * I)‖ ≤ 2 * (ξ + h) ^ ((2 : ℝ) + 1) / h * (1 + t ^ 2)⁻¹ := by
  have twisted_real_part_cosine_bound : (2 + t * I : ℂ).re = 2 := by simp
  have hle := norm_complex_kernel_le hξ hh (s := 2 + t * I) (by rw [twisted_real_part_cosine_bound]; norm_num)
  rw [twisted_real_part_cosine_bound] at hle
  have polynomial_differentiation : ‖(2 + t * I : ℂ)‖ ^ 2 = 4 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hb2 : ‖(2 + t * I + 1 : ℂ)‖ ^ 2 = 9 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have ha0 : 0 ≤ ‖(2 + t * I : ℂ)‖ := norm_nonneg _
  have analytic_polynomial_condition_of_special_linear : 0 ≤ ‖(2 + t * I + 1 : ℂ)‖ := norm_nonneg _
  have hab : ‖(2 + t * I : ℂ)‖ ≤ ‖(2 + t * I + 1 : ℂ)‖ := by nlinarith
  have h_lt_1109 : 1 + t ^ 2 ≤ ‖(2 + t * I : ℂ)‖ * ‖(2 + t * I + 1 : ℂ)‖ := by
    nlinarith [mul_le_mul_of_nonneg_left hab ha0]
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hX : 0 ≤ 2 * (ξ + h) ^ ((2 : ℝ) + 1) / h := by positivity
  calc ‖complex_kernel_3 ξ h (2 + t * I)‖
      ≤ 2 * (ξ + h) ^ ((2 : ℝ) + 1) / (h * ‖(2 + t * I : ℂ)‖ * ‖(2 + t * I + 1 : ℂ)‖) := hle
    _ = 2 * (ξ + h) ^ ((2 : ℝ) + 1) / h / (‖(2 + t * I : ℂ)‖ * ‖(2 + t * I + 1 : ℂ)‖) := by
      rw [mul_assoc, div_mul_eq_div_div]
    _ ≤ 2 * (ξ + h) ^ ((2 : ℝ) + 1) / h / (1 + t ^ 2) := div_le_div_of_nonneg_left hX hpos h_lt_1109
    _ = _ := div_eq_mul_inv _ _

theorem continuous_complex_kernel_vertical {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) :
    Continuous fun t : ℝ => complex_kernel_3 ξ h (2 + t * I) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hd := differentiable_at_complex_kernel hξ hh (s := 2 + t * I) (by norm_num)
  exact hd.continuousAt.comp (f := fun t : ℝ => (2 : ℂ) + t * I) (by fun_prop)

theorem integrable_complex_kernel_vertical {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) :
    Integrable fun t : ℝ => complex_kernel_3 ξ h (2 + t * I) :=
  Integrable.mono' (integrable_inv_one_add_sq.const_mul (2 * (ξ + h) ^ ((2 : ℝ) + 1) / h))
    (continuous_complex_kernel_vertical hξ hh).aestronglyMeasurable
    (ae_of_all _ fun t => norm_complex_kernel_le_quadratic hξ hh t)

theorem integral_dirichlet_term_mul_kernel {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) (σ : G) (pj : ℕ × ℕ) :
    1 / (2 * Real.pi) * ∫ t : ℝ, dirichlet_term sh σ (2 + t * I) pj * complex_kernel_3 ξ h (2 + t * I) =
      ((prime_pair_shift sh σ pj * log_deriv_kernel ξ h ((pj.1 : ℝ) ^ pj.2) : ℝ) : ℂ) := by
  by_cases hp : pj.1.Prime ∧ 1 ≤ pj.2
  · have hx : 0 < (pj.1 : ℝ) ^ pj.2 := pow_pos (Nat.cast_pos.2 hp.1.pos) _
    have e : ∀ t : ℝ, dirichlet_term sh σ (2 + t * I) pj * complex_kernel_3 ξ h (2 + t * I) =
        (prime_pair_shift sh σ pj : ℂ) *
          (complex_kernel_3 ξ h (2 + t * I) * (((pj.1 : ℝ) ^ pj.2 : ℝ) : ℂ) ^ (-(2 + t * I))) := by
      intro t
      rw [dirichlet_term_eq_mul_cpow, cpow_neg_mul_nat]
      ring
    have inu_100 := mellin_inversion_log_deriv_kernel hξ hh (two_pos : (0 : ℝ) < 2) hx
    simp only [Complex.ofReal_ofNat] at inu_100
    simp_rw [e]
    rw [integral_const_mul, show ∀ a b c : ℂ, a * (b * c) = b * (a * c) from fun a b c => by ring, inu_100]
    push_cast
    ring
  · have h0 : prime_pair_shift sh σ pj = 0 := by unfold prime_pair_shift; exact if_neg hp
    have e : ∀ t : ℝ, dirichlet_term sh σ (2 + t * I) pj = 0 := fun t => by rw [dirichlet_term_eq_mul_cpow, h0]; simp
    simp [e, h0]

end ContinuousMeasures_1

theorem FiniteComplexExpansion.has_sum_integral_dirichlet_kernel (D : FiniteComplexExpansion sh) (h_loc_20222 : com_125.measure_profile_condition sh) (σ : G) {ξ h : ℝ}
    (hξ : 0 < ξ) (hh : 0 < h) :
    HasSum (fun pj : ℕ × ℕ => ((prime_pair_shift sh σ pj * log_deriv_kernel ξ h ((pj.1 : ℝ) ^ pj.2) : ℝ) : ℂ))
      (1 / (2 * Real.pi) * ∫ t : ℝ, D.evaluate_complex_expansion σ ξ h (2 + t * I)) := by
  have hW := ContinuousMeasures_1.integrable_complex_kernel_vertical hξ hh
  have hnorm : ∀ (pj : ℕ × ℕ) (t : ℝ),
      ‖dirichlet_term sh σ (2 + t * I) pj * complex_kernel_3 ξ h (2 + t * I)‖ =
        ‖dirichlet_term sh σ 2 pj‖ * ‖complex_kernel_3 ξ h (2 + t * I)‖ := by
    intro pj t
    rw [norm_mul, ContinuousMeasures_1.norm_dirichlet_term_vertical]
  have hint : ∀ pj : ℕ × ℕ,
      Integrable fun t : ℝ => dirichlet_term sh σ (2 + t * I) pj * complex_kernel_3 ξ h (2 + t * I) := by
    intro pj
    refine Integrable.mono' (hW.norm.const_mul ‖dirichlet_term sh σ 2 pj‖) ?_
      (ae_of_all _ fun t => (hnorm pj t).le)
    exact (ContinuousMeasures_1.measurable_dirichlet_term_vertical σ pj).aestronglyMeasurable.mul hW.aestronglyMeasurable
  have hsum : Summable fun pj : ℕ × ℕ =>
      ∫ t : ℝ, ‖dirichlet_term sh σ (2 + t * I) pj * complex_kernel_3 ξ h (2 + t * I)‖ := by
    have e : (fun pj : ℕ × ℕ =>
        ∫ t : ℝ, ‖dirichlet_term sh σ (2 + t * I) pj * complex_kernel_3 ξ h (2 + t * I)‖) =
          fun pj => ‖dirichlet_term sh σ 2 pj‖ * ∫ t : ℝ, ‖complex_kernel_3 ξ h (2 + t * I)‖ := by
      funext pj
      simp_rw [hnorm]
      exact integral_const_mul _ _
    rw [e]
    exact (ContinuousMeasures_1.summable_norm_dirichlet_term D σ).mul_right _
  have hS := hasSum_integral_of_summable_integral_norm hint hsum
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ t : ℝ, ∑' pj : ℕ × ℕ, dirichlet_term sh σ (2 + t * I) pj * complex_kernel_3 ξ h (2 + t * I) =
      D.evaluate_complex_expansion σ ξ h (2 + t * I) := by
    intro t
    have hs := D.specializes_to_endomorphism_polynomial σ (2 + t * I) (by norm_num)
    rw [tsum_mul_right, hs.tsum_eq]
    simp only [FiniteComplexExpansion.evaluate_complex_expansion, logDeriv_apply]
  simp_rw [exists_ad_nilpotent_eigenvector_of_row_pairings] at hS
  convert hS.mul_left (1 / (2 * (Real.pi : ℂ))) using 1
  funext pj
  exact (ContinuousMeasures_1.integral_dirichlet_term_mul_kernel hξ hh σ pj).symm

end ExtendedRiemannHypothesis_1

import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w_arith.Hyperbolic_1.CompactSupportBounds

variable {n : ℕ}

def scaled_kernel (ρ : Space_1 n → ℝ) (s : ℝ) (y x : Space_1 n) : ℝ := (s ^ (2 * n))⁻¹ * ρ (s⁻¹ • (x - y))

def weighted_transform (ρ : Space_1 n → ℝ) (s : ℝ) (f : Space_1 n → ℂ) (y : Space_1 n) : ℂ :=
  ∫ x, scaled_kernel ρ s y x • f x

theorem scaled_kernel_nonneg {ρ : Space_1 n → ℝ} (hρ : LipschitzCutoff ρ) (s : ℝ) (y x : Space_1 n) :
    0 ≤ scaled_kernel ρ s y x :=
  mul_nonneg (inv_nonneg.2 ((even_two_mul n).pow_nonneg s)) (hρ.2.1 _)

theorem scaled_kernel_zero_of_le_dist {ρ : Space_1 n → ℝ} (hρ : LipschitzCutoff ρ) {s : ℝ} (hs : 0 < s) {y x : Space_1 n}
    (h : s ≤ dist x y) : scaled_kernel ρ s y x = 0 := by
  by_contra eva_108
  have h0 : ρ (s⁻¹ • (x - y)) ≠ 0 := fun h0 => eva_108 (by simp [scaled_kernel, h0])
  have hm := hρ.2.2.1 (subset_tsupport _ h0)
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs] at hm
  rw [dist_eq_norm] at h
  have := (inv_mul_lt_iff₀ hs).1 hm
  linarith

theorem scaled_kernel_symm {ρ : Space_1 n → ℝ} (hρ : LipschitzCutoff ρ) (s : ℝ) (y x : Space_1 n) :
    scaled_kernel ρ s y x = scaled_kernel ρ s x y := by
  have h := hρ.2.2.2.2 (-1) (s⁻¹ • (x - y)) (by simp)
  rw [neg_one_smul, ← smul_neg, neg_sub] at h
  simp [scaled_kernel, h]

theorem continuous_scaled_kernel {ρ : Space_1 n → ℝ} (hρ : LipschitzCutoff ρ) (s : ℝ) :
    Continuous fun p : Space_1 n × Space_1 n => scaled_kernel ρ s p.1 p.2 :=
  continuous_const.mul (hρ.1.continuous.comp
    ((continuous_snd.sub continuous_fst).const_smul s⁻¹))

theorem scaled_kernel_bounded_above {ρ : Space_1 n → ℝ} (hρ : LipschitzCutoff ρ) (s : ℝ) :
    ∃ C, ∀ y x, scaled_kernel ρ s y x ≤ C := by
  have hcs : HasCompactSupport ρ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall 0 1) (isClosed_tsupport ρ)
      (hρ.2.2.1.trans ball_subset_closedBall)
  obtain ⟨C, hC⟩ := hρ.1.continuous.bddAbove_range_of_hasCompactSupport hcs
  refine ⟨(s ^ (2 * n))⁻¹ * C, fun y x => ?_⟩
  exact mul_le_mul_of_nonneg_left (hC ⟨_, rfl⟩) (inv_nonneg.2 ((even_two_mul n).pow_nonneg s))

theorem integral_scaled_kernel {ρ : Space_1 n → ℝ} {s : ℝ} (hs : 0 < s) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Space_1 n → E) (y : Space_1 n) :
    ∫ x, scaled_kernel ρ s y x • f x = ∫ ζ, ρ ζ • f (y + s • ζ) := by
  set G : Space_1 n → E := fun w => scaled_kernel ρ s y (y + w) • f (y + w) with hG
  have hfin : Module.finrank ℝ (Space_1 n) = 2 * n := by
    rw [Module.finrank_pi_fintype, Complex.finrank_real_complex]; simp [mul_comm]
  have ten_101 : 0 < s ^ (2 * n) := pow_pos hs _
  have key : ∀ ζ : Space_1 n, ρ ζ • f (y + s • ζ) = (s ^ (2 * n)) • G (s • ζ) := by
    intro ζ
    simp only [hG, scaled_kernel, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    rw [← mul_assoc, mul_inv_cancel₀ ten_101.ne', one_mul]
  have h1 : ∫ x, scaled_kernel ρ s y x • f x = ∫ w, G w := (integral_add_left_eq_self _ y).symm
  rw [h1, integral_congr_ae (Eventually.of_forall key), integral_smul,
    Measure.integral_comp_smul, hfin, smul_smul, abs_of_pos (inv_pos.2 ten_101), mul_inv_cancel₀ ten_101.ne',
    one_smul]

theorem integral_scaled_kernel_eq_one {ρ : Space_1 n → ℝ} (hρ : LipschitzCutoff ρ) {s : ℝ} (hs : 0 < s) (y : Space_1 n) :
    ∫ x, scaled_kernel ρ s y x = 1 := by
  have := integral_scaled_kernel (ρ := ρ) hs (fun _ => (1 : ℝ)) y
  simp only [smul_eq_mul, mul_one] at this
  rw [this, hρ.2.2.2.1]

theorem scaled_kernel_convolution_comm {ρ : Space_1 n → ℝ} (s t : ℝ) (y x : Space_1 n) :
    ∫ z, scaled_kernel ρ t y z * scaled_kernel ρ s z x = ∫ z, scaled_kernel ρ s y z * scaled_kernel ρ t z x := by
  rw [← integral_sub_left_eq_self _ volume (y + x)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have e1 : y + x - z - y = x - z := by abel
  have e2 : x - (y + x - z) = z - y := by abel
  simp only [scaled_kernel, e1, e2]
  ring

end w_arith.Hyperbolic_1.CompactSupportBounds

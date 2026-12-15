import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w_arith.Hyperbolic_1.ContinuousDifferential_3

private lemma quadratic_value_smul_eq_sq_mul {N : ℕ} (c : ℂ) (V : Space_1 N) : exists_bounded_radical_certificate (c • V) = ‖c‖ ^ 2 * exists_bounded_radical_certificate V := by
  unfold exists_bounded_radical_certificate
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_pow]

private lemma fiber_integral_sum_smul {N : ℕ} (y V : Space_1 N) (c : ℂ) :
    measurable_fiber_integral_sum y (c • V) = ‖c‖ ^ 2 * measurable_fiber_integral_sum y V := by
  unfold measurable_fiber_integral_sum
  rw [quadratic_value_smul_eq_sq_mul, dotProduct_smul, smul_eq_mul, norm_mul, mul_pow]
  ring

private lemma radical_bound_pos_of_unit {N : ℕ} {y : Space_1 N} (hy : y ≠ 0) : 0 < exists_bounded_radical_certificate y := by
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by simpa using Function.ne_iff.mp hy
  unfold exists_bounded_radical_certificate
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
    (Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private lemma continuous_on_fiber_integral_sum {N : ℕ} {A : Set ℂ} {y V : ℂ → Space_1 N} (hy : ContinuousOn y A)
    (hV : ContinuousOn V A) (h0 : ∀ z ∈ A, y z ≠ 0) :
    ContinuousOn (fun z => measurable_fiber_integral_sum (y z) (V z)) A := by
  have hn : ∀ {W : ℂ → Space_1 N}, ContinuousOn W A → ContinuousOn (fun z => exists_bounded_radical_certificate (W z)) A := by
    intro W hW
    unfold exists_bounded_radical_certificate
    exact continuousOn_finsetSum _ fun i _ => ((continuous_apply i).comp_continuousOn hW).norm.pow 2
  have hd : ContinuousOn (fun z => star (y z) ⬝ᵥ V z) A := by
    unfold dotProduct
    exact continuousOn_finsetSum _ fun i _ =>
      (((continuous_apply i).comp_continuousOn hy).star).mul ((continuous_apply i).comp_continuousOn hV)
  unfold measurable_fiber_integral_sum
  refine ContinuousOn.div (((hn hy).mul (hn hV)).sub (hd.norm.pow 2)) ((hn hy).pow 2) ?_
  intro z hz
  exact pow_ne_zero _ (radical_bound_pos_of_unit (h0 z hz)).ne'

theorem exists_disk_of_large_derivative {N : ℕ} {S : Set (Space_1 N)} (hS : 0 ∉ S) {X : ℂ → Space_1 N}
    (hX : DifferentiableOn ℂ X (ball 0 1)) (h_loc_9068 : ∀ z ∈ ball (0 : ℂ) 1, X z ∈ S) {M : ℝ} (hM : 0 < M)
    (h_loc_15676 : 64 * M ^ 2 ≤ measurable_fiber_integral_sum (X 0) (deriv X 0)) :
    ∃ g : ℂ → Space_1 N, DifferentiableOn ℂ g (ball 0 M) ∧ (∀ z ∈ ball (0 : ℂ) M, g z ∈ S) ∧
      measurable_fiber_integral_sum (g 0) (deriv g 0) = 1 ∧ ∀ z ∈ ball (0 : ℂ) M, measurable_fiber_integral_sum (g z) (deriv g z) ≤ 16 := by
  classical
  obtain ⟨Y, h_loc_21456⟩ : ∃ Y : ℂ → Space_1 N, Y = fun z => X (z / 2) := ⟨_, rfl⟩
  have h_loc_2946 : ∀ z ∈ ball (0 : ℂ) 2, z / 2 ∈ ball (0 : ℂ) 1 := by
    intro z hz
    simp only [mem_ball, dist_zero_right, norm_div] at hz ⊢
    rw [show ‖(2 : ℂ)‖ = 2 by simp]
    linarith
  have h_mem_152 : ∀ z ∈ ball (0 : ℂ) 2, Y z ∈ S := fun z hz => by rw [h_loc_21456]; exact h_loc_9068 _ (h_loc_2946 z hz)
  have h_mem_1528 : ∀ z ∈ ball (0 : ℂ) 2, Y z ≠ 0 := fun z hz h => hS (h ▸ h_mem_152 z hz)
  have h_le_8416 : ∀ z ∈ ball (0 : ℂ) 2, HasDerivAt Y ((1 / 2 : ℂ) • deriv X (z / 2)) z := by
    intro z hz
    have h1 : HasDerivAt X (deriv X (z / 2)) (z / 2) :=
      (hX.differentiableAt (isOpen_ball.mem_nhds (h_loc_2946 z hz))).hasDerivAt
    have h2 : HasDerivAt (fun z : ℂ => z / 2) (1 / 2) z := by
      simpa using (hasDerivAt_id z).div_const (2 : ℂ)
    rw [h_loc_21456]
    exact h1.scomp z h2
  have h_diff_34 : DifferentiableOn ℂ Y (ball 0 2) := fun z hz =>
    (h_le_8416 z hz).differentiableAt.differentiableWithinAt
  have h_diff_63 : DifferentiableOn ℂ (deriv Y) (ball 0 2) := h_diff_34.deriv isOpen_ball
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball 0 2 := closedBall_subset_ball (by norm_num)
  set k : ℂ → ℝ := fun z => (1 - ‖z‖ ^ 2) ^ 2 * measurable_fiber_integral_sum (Y z) (deriv Y z) with h_arg_1200
  have hk : ContinuousOn k (closedBall 0 1) := by
    refine ContinuousOn.mul (by fun_prop) ?_
    exact continuous_on_fiber_integral_sum (h_diff_34.continuousOn.mono hsub) (h_diff_63.continuousOn.mono hsub)
      fun z hz => h_mem_1528 z (hsub hz)
  obtain ⟨z₀, hz₀, hmax⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn (nonempty_closedBall.2 zero_le_one) hk
  have matrix_comparison_of_local_data : k 0 = (1 / 4) * measurable_fiber_integral_sum (X 0) (deriv X 0) := by
    have h := (h_le_8416 0 (mem_ball_self (by norm_num))).deriv
    have h_loc_14971 : Y 0 = X 0 := by rw [h_loc_21456]; simp
    simp only [h_arg_1200]
    rw [h, fiber_integral_sum_smul, h_loc_14971, zero_div]
    norm_num
  set InvolutionPreservingRepresentation := k z₀ with h_le_69
  have h_loc_19675 : 16 * M ^ 2 ≤ InvolutionPreservingRepresentation := by
    have : k 0 ≤ k z₀ := hmax (mem_closedBall_self zero_le_one)
    rw [matrix_comparison_of_local_data] at this
    nlinarith
  have h_lt_1312 : 0 < InvolutionPreservingRepresentation := by nlinarith
  have h_le_5699 : ‖z₀‖ ≤ 1 := by simpa using hz₀
  have h_lt_1025 : ‖z₀‖ < 1 := by
    rcases h_le_5699.lt_or_eq with h | h
    · exact h
    · exfalso
      have : InvolutionPreservingRepresentation = 0 := by simp [h_le_69, h_arg_1200, h]
      linarith
  set a : ℝ := 1 - ‖z₀‖ ^ 2 with ha
  have h_lt_942 : 0 < a := by nlinarith [norm_nonneg z₀]
  have polynomial_differentiation : a ≤ 2 * (1 - ‖z₀‖) := by nlinarith [norm_nonneg z₀]
  set F₀ := measurable_fiber_integral_sum (Y z₀) (deriv Y z₀) with hF₀
  have h_loc_2664 : InvolutionPreservingRepresentation = a ^ 2 * F₀ := rfl
  set μ := Real.sqrt InvolutionPreservingRepresentation with hμ
  have h_lt_965 : 0 < μ := Real.sqrt_pos.2 h_lt_1312
  have h_loc_15623 : μ ^ 2 = InvolutionPreservingRepresentation := Real.sq_sqrt h_lt_1312.le
  have h_le_405 : 4 * M ≤ μ := Real.le_sqrt_of_sq_le (by nlinarith)
  set ρ : ℝ := a / μ with hρ
  have h_lt_112 : 0 < ρ := div_pos h_lt_942 h_lt_965
  have h_loc_16673 : ρ ^ 2 * InvolutionPreservingRepresentation = a ^ 2 := by
    rw [hρ, div_pow, h_loc_15623]; field_simp
  obtain ⟨g, h_arg_11927⟩ : ∃ g : ℂ → Space_1 N, g = fun w => Y (z₀ + (ρ : ℂ) * w) := ⟨_, rfl⟩
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ w ∈ ball (0 : ℂ) M, ‖z₀ + (ρ : ℂ) * w‖ < 1 ∧ a / 4 ≤ 1 - ‖z₀ + (ρ : ℂ) * w‖ ^ 2 := by
    intro w hw
    have hw' : ‖w‖ < M := by simpa using hw
    have h_loc_345 : ‖(ρ : ℂ) * w‖ < a / 4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h_lt_112.le]
      have : ρ * ‖w‖ < ρ * (μ / 4) := mul_lt_mul_of_pos_left (by linarith) h_lt_112
      calc ρ * ‖w‖ < ρ * (μ / 4) := this
        _ = a / 4 := by rw [hρ]; field_simp
    have h_loc_16003 := norm_add_le z₀ ((ρ : ℂ) * w)
    set t := ‖z₀ + (ρ : ℂ) * w‖
    have exc_101 : 0 ≤ t := norm_nonneg _
    constructor
    · nlinarith
    · nlinarith
  have hgmem : ∀ w ∈ ball (0 : ℂ) M, z₀ + (ρ : ℂ) * w ∈ ball (0 : ℂ) 2 := by
    intro w hw
    have := (exists_ad_nilpotent_eigenvector_of_row_pairings w hw).1
    simp only [mem_ball, dist_zero_right]
    linarith
  have hgd : ∀ w ∈ ball (0 : ℂ) M, HasDerivAt g ((ρ : ℂ) • deriv Y (z₀ + (ρ : ℂ) * w)) w := by
    intro w hw
    have h1 : HasDerivAt Y (deriv Y (z₀ + (ρ : ℂ) * w)) (z₀ + (ρ : ℂ) * w) :=
      (h_diff_34.differentiableAt (isOpen_ball.mem_nhds (hgmem w hw))).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => z₀ + (ρ : ℂ) * w) (ρ : ℂ) w := by
      simpa using ((hasDerivAt_id w).const_mul (ρ : ℂ)).const_add z₀
    rw [h_arg_11927]
    exact h1.scomp w h2
  have h_loc_17407 : ∀ w ∈ ball (0 : ℂ) M,
      measurable_fiber_integral_sum (g w) (deriv g w) = ρ ^ 2 * measurable_fiber_integral_sum (Y (z₀ + (ρ : ℂ) * w)) (deriv Y (z₀ + (ρ : ℂ) * w)) := by
    intro w hw
    rw [(hgd w hw).deriv, fiber_integral_sum_smul, Complex.norm_real, Real.norm_of_nonneg h_lt_112.le, h_arg_11927]
  have h_loc_7152 : (0 : ℂ) ∈ ball (0 : ℂ) M := mem_ball_self hM
  refine ⟨g, fun w hw => (hgd w hw).differentiableAt.differentiableWithinAt,
    fun w hw => by rw [h_arg_11927]; exact h_mem_152 _ (hgmem w hw), ?_, ?_⟩
  · rw [h_loc_17407 0 h_loc_7152]
    simp only [mul_zero, add_zero]
    rw [← hF₀]
    have h3 : ρ ^ 2 * F₀ * InvolutionPreservingRepresentation = 1 * InvolutionPreservingRepresentation := by
      calc ρ ^ 2 * F₀ * InvolutionPreservingRepresentation = (ρ ^ 2 * InvolutionPreservingRepresentation) * F₀ := by ring
        _ = a ^ 2 * F₀ := by rw [h_loc_16673]
        _ = 1 * InvolutionPreservingRepresentation := by rw [h_loc_2664, one_mul]
    exact mul_right_cancel₀ h_lt_1312.ne' h3
  · intro w hw
    rw [h_loc_17407 w hw]
    obtain ⟨coordinate_height_bound_one, hza⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings w hw
    set z := z₀ + (ρ : ℂ) * w
    set F := measurable_fiber_integral_sum (Y z) (deriv Y z)
    have h_loc_22265 : (1 - ‖z‖ ^ 2) ^ 2 * F ≤ InvolutionPreservingRepresentation := hmax (by simpa using coordinate_height_bound_one.le)
    have hb : a ^ 2 / 16 ≤ (1 - ‖z‖ ^ 2) ^ 2 := by
      have h4 : 0 ≤ a / 4 := by positivity
      have := pow_le_pow_left₀ h4 hza 2
      linarith [show (a / 4) ^ 2 = a ^ 2 / 16 by ring]
    rcases le_or_gt F 0 with hF | hF
    · linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ρ) hF]
    · have h1 : a ^ 2 * F ≤ 16 * InvolutionPreservingRepresentation := by
        have := mul_le_mul_of_nonneg_right hb hF.le
        linarith
      have h2 : ρ ^ 2 * F * InvolutionPreservingRepresentation ≤ 16 * InvolutionPreservingRepresentation := by
        calc ρ ^ 2 * F * InvolutionPreservingRepresentation = (ρ ^ 2 * InvolutionPreservingRepresentation) * F := by ring
          _ = a ^ 2 * F := by rw [h_loc_16673]
          _ ≤ 16 * InvolutionPreservingRepresentation := h1
      exact le_of_mul_le_mul_right (by linarith) h_lt_1312

end w_arith.Hyperbolic_1.ContinuousDifferential_3

import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.UniformBoundOnCompactFlats_M97394
import P.AdmissibleWeightOfNonneg_M70168

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w_arith.Hyperbolic_1.AnalyticDerivative_6

open w_arith.Hyperbolic_1

private lemma block_weight_smul_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℝ) (y v : E) (t : ℝ) :
    mem_weight_subgroup_of_block_diagonal f y (t • v) = t ^ 2 * mem_weight_subgroup_of_block_diagonal f y v := by
  unfold mem_weight_subgroup_of_block_diagonal
  have h1 : (I • (t • v)) = t • (I • v) := smul_comm I t v
  rw [h1]
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma directional_operator_affine_combination {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (α β γ : ℝ) (v : E) :
    mem_weight_subgroup_of_block_diagonal (fun x => α * f x + β * g x + γ) y v = α * mem_weight_subgroup_of_block_diagonal f y v + β * mem_weight_subgroup_of_block_diagonal g y v := by
  have hfe : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ f x :=
    (hf.eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num)
  have has_independent_restrictions : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ g x :=
    (hg.eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num)
  have heq : fderiv ℝ (fun x => α * f x + β * g x + γ) =ᶠ[𝓝 y]
      fun x => α • fderiv ℝ f x + β • fderiv ℝ g x := by
    filter_upwards [hfe, has_independent_restrictions] with x hx1 hx2
    rw [fderiv_add_const]
    exact ((hx1.hasFDerivAt.const_mul α).add (hx2.hasFDerivAt.const_mul β)).fderiv
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg1 : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold mem_weight_subgroup_of_block_diagonal
  have h2 : HasFDerivAt (fun x => α • fderiv ℝ f x + β • fderiv ℝ g x)
      (α • fderiv ℝ (fderiv ℝ f) y + β • fderiv ℝ (fderiv ℝ g) y) y :=
    (hf1.hasFDerivAt.const_smul α).add (hg1.hasFDerivAt.const_smul β)
  rw [heq.fderiv_eq, h2.fderiv]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma certificate_smul_le {n : ℕ} (y : Space_1 n) (t R : ℝ) (hy : ‖y‖ ≤ R) :
    exists_bounded_radical_certificate (t • y) ≤ t ^ 2 * (n * R ^ 2) := by
  unfold exists_bounded_radical_certificate
  have h : ∀ i, ‖(t • y) i‖ ^ 2 ≤ t ^ 2 * R ^ 2 := by
    intro i
    rw [Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_le_pi_norm y i).trans hy) 2) (sq_nonneg t)
  calc ∑ i, ‖(t • y) i‖ ^ 2 ≤ ∑ _i : Fin n, t ^ 2 * R ^ 2 := Finset.sum_le_sum fun i _ => h i
    _ = t ^ 2 * (n * R ^ 2) := by simp; ring

private lemma cont_diff_radical_certificate {n : ℕ} : ContDiff ℝ 2 (exists_bounded_radical_certificate : Space_1 n → ℝ) := by
  unfold exists_bounded_radical_certificate
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

theorem local_weighted_integral_bound (hL : matrix_analyticity_hypothesis) (hP : analytic_derivative_condition_16) {n : ℕ} {κ : ℝ} {C : NNReal}
    (hE : ∀ k : Space_1 n → ℝ, admissible_weight_1 (ball 0 4) k → (∀ y ∈ ball 0 4, k y ≤ 0) → -κ ≤ k 0 →
      paired_integrals_eq_diagonal (ball 0 1) 1 k ≤ C)
    {W S : Space_1 n → ℝ} {a : Space_1 n} {s L : ℝ} (hs : 0 < s) (h_lt_325 : 0 ≤ L)
    (hW : admissible_weight_1 (ball a (8 * s)) W)
    (hS : ∀ z ∈ ball a (8 * s), ContDiffAt ℝ ∞ S z ∧ ∀ u, mem_weight_subgroup_of_block_diagonal S z u ≤ L * exists_bounded_radical_certificate u)
    (h_loc_8291 : ∀ z ∈ ball a (8 * s), W z ≤ S z) (ha : S a - W a + 64 * n * L * s ^ 2 ≤ κ) :
    ∫⁻ z in ball a (2 * s), ENNReal.ofReal (Real.exp (S z - W z)) ≤
      ENNReal.ofReal ((2 * s) ^ (2 * n)) * C := by
  set t : ℝ := 2 * s with h_arg_6956
  have ht : 0 < t := by positivity
  set c : ℝ := 64 * n * L * s ^ 2 with h_arg_3144
  set vanishing_of_homogeneous_saturation : Space_1 n → Space_1 n := fun ζ => a + t • ζ with h_arg_1953
  have h_cont_18 : Continuous vanishing_of_homogeneous_saturation := continuous_const.add (continuous_const_smul t)
  have h_mem_1356 : ∀ ζ ∈ ball (0 : Space_1 n) 4, vanishing_of_homogeneous_saturation ζ ∈ ball a (8 * s) := by
    intro ζ hζ
    rw [mem_ball, dist_eq_norm] at hζ ⊢
    rw [sub_zero] at hζ
    simp only [vanishing_of_homogeneous_saturation, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    nlinarith
  have h_loc_19176 : vanishing_of_homogeneous_saturation = fun ζ => a + (t : ℂ) • ζ := by
    funext ζ; simp [vanishing_of_homogeneous_saturation, Complex.coe_smul]
  have h_loc_16969 : ∀ ζ, HasFDerivAt (𝕜 := ℂ) vanishing_of_homogeneous_saturation ((t : ℂ) • ContinuousLinearMap.id ℂ (Space_1 n)) ζ := by
    intro ζ
    rw [h_loc_19176]
    exact ((hasFDerivAt_id ζ).const_smul (t : ℂ)).const_add a
  have h_analytic_20 : ∀ ζ, AnalyticAt ℂ vanishing_of_homogeneous_saturation ζ := by
    intro ζ
    rw [h_loc_19176]
    exact analyticAt_const.add
      (((t : ℂ) • ContinuousLinearMap.id ℂ (Space_1 n)).analyticAt ζ)
  have h_loc_13810 : ∀ ζ v, fderiv ℂ vanishing_of_homogeneous_saturation ζ v = t • v := by
    intro ζ v
    rw [(h_loc_16969 ζ).fderiv]
    simp [Complex.coe_smul]
  set W' : Space_1 n → ℝ := fun ζ => W (vanishing_of_homogeneous_saturation ζ) with h_arg_4289
  have hW' : admissible_weight_1 (ball 0 4) W' := by
    obtain ⟨⟨h_loc_8737, hbdd⟩, h_loc_21451⟩ := hW
    refine ⟨⟨h_loc_8737.comp h_cont_18.continuousOn h_mem_1356, ?_⟩, ?_⟩
    · intro y hy
      obtain ⟨b, hb⟩ := hbdd (vanishing_of_homogeneous_saturation y) (h_mem_1356 y hy)
      exact ⟨b, (h_cont_18.tendsto y).eventually hb⟩
    · intro y v wed_100
      have key : ∀ ζ : ℂ, vanishing_of_homogeneous_saturation (y + ζ • v) = vanishing_of_homogeneous_saturation y + ζ • (t • v) := by
        intro ζ
        simp only [vanishing_of_homogeneous_saturation, smul_add, add_assoc, smul_comm t ζ v]
      have := h_loc_21451 (vanishing_of_homogeneous_saturation y) (t • v) (fun ζ hζ => by rw [← key]; exact h_mem_1356 _ (wed_100 ζ hζ))
      simpa only [W', key] using this
  set G : Space_1 n → ℝ := fun x => -1 * S x + L * exists_bounded_radical_certificate (x - a) + -c with h_arg_8043
  have h_loc_18404 : ContDiff ℝ 2 (fun x : Space_1 n => exists_bounded_radical_certificate (x - a)) :=
    cont_diff_radical_certificate.comp (contDiff_id.sub contDiff_const)
  have differential_eq : ∀ x ∈ ball a (8 * s), ContDiffAt ℝ 2 G x := by
    intro x hx
    have hS2 : ContDiffAt ℝ 2 S x := (hS x hx).1.of_le (by norm_cast)
    exact ((contDiffAt_const.mul hS2).add (contDiffAt_const.mul h_loc_18404.contDiffAt)).add contDiffAt_const
  have h_loc_22742 : ∀ x u, mem_weight_subgroup_of_block_diagonal (fun x : Space_1 n => exists_bounded_radical_certificate (x - a)) x u = exists_bounded_radical_certificate u := by
    intro x u
    have hfd : HasFDerivAt (𝕜 := ℂ) (fun x : Space_1 n => x - a) (ContinuousLinearMap.id ℂ (Space_1 n)) x :=
      (hasFDerivAt_id x).sub_const a
    have han : AnalyticAt ℂ (fun x : Space_1 n => x - a) x :=
      (ContinuousLinearMap.id ℂ (Space_1 n)).analyticAt x |>.sub analyticAt_const
    have := hL.2.1 (Space_1 n) (Space_1 n) exists_bounded_radical_certificate (fun x : Space_1 n => x - a) x u
      cont_diff_radical_certificate.contDiffAt han
    rw [hfd.fderiv] at this
    simp only [ContinuousLinearMap.id_apply] at this
    rw [show (fun x : Space_1 n => exists_bounded_radical_certificate (x - a)) = exists_bounded_radical_certificate ∘ (fun x : Space_1 n => x - a) from rfl, this]
    exact (hL.2.2.2 n (x - a) u).1
  have h_mem_2245 : ∀ x ∈ ball a (8 * s), ∀ u, mem_weight_subgroup_of_block_diagonal G x u = -1 * mem_weight_subgroup_of_block_diagonal S x u + L * exists_bounded_radical_certificate u := by
    intro x hx u
    have hS2 : ContDiffAt ℝ 2 S x := (hS x hx).1.of_le (by norm_cast)
    rw [h_arg_8043, directional_operator_affine_combination hS2 h_loc_18404.contDiffAt (-1) L (-c) u, h_loc_22742]
  set Q : Space_1 n → ℝ := fun ζ => G (vanishing_of_homogeneous_saturation ζ) with h_arg_4172
  have hQ : ∀ z ∈ ball (0 : Space_1 n) 4, ContDiffAt ℝ 2 Q z ∧ ∀ v, 0 ≤ mem_weight_subgroup_of_block_diagonal Q z v := by
    intro z hz
    have hx := h_mem_1356 z hz
    have h_loc_18460 : ContDiff ℝ 2 vanishing_of_homogeneous_saturation := contDiff_const.add (contDiff_id.const_smul t)
    refine ⟨(differential_eq _ hx).comp z h_loc_18460.contDiffAt, fun v => ?_⟩
    · have := hL.2.1 (Space_1 n) (Space_1 n) G vanishing_of_homogeneous_saturation z v (differential_eq _ hx) (h_analytic_20 z)
      rw [show Q = G ∘ vanishing_of_homogeneous_saturation from rfl, this, h_loc_13810, block_weight_smul_eq, h_mem_2245 _ hx]
      have h1 := (hS _ hx).2 v
      have : 0 ≤ -1 * mem_weight_subgroup_of_block_diagonal S (vanishing_of_homogeneous_saturation z) v + L * exists_bounded_radical_certificate v := by linarith
      positivity
  have hk := DifferentiableMap_4.admissible_weight_add hP isOpen_ball hW' hQ
  have h_mem_146 : ∀ ζ ∈ ball (0 : Space_1 n) 4, L * exists_bounded_radical_certificate (vanishing_of_homogeneous_saturation ζ - a) ≤ c := by
    intro ζ hζ
    rw [mem_ball, dist_zero_right] at hζ
    have h1 := certificate_smul_le ζ t 4 hζ.le
    simp only [vanishing_of_homogeneous_saturation, add_sub_cancel_left]
    calc L * exists_bounded_radical_certificate (t • ζ) ≤ L * (t ^ 2 * (n * 4 ^ 2)) := mul_le_mul_of_nonneg_left h1 h_lt_325
      _ = c := by rw [h_arg_3144, h_arg_6956]; ring
  have h_ne_zero_162 : ∀ ζ, (W' + Q) ζ = W (vanishing_of_homogeneous_saturation ζ) - S (vanishing_of_homogeneous_saturation ζ) + L * exists_bounded_radical_certificate (vanishing_of_homogeneous_saturation ζ - a) - c := by
    intro ζ; simp only [Pi.add_apply, W', Q, G]; ring
  have h_loc_18941 := hE (W' + Q) hk (fun y hy => by
      rw [h_ne_zero_162]; have := h_loc_8291 _ (h_mem_1356 y hy); have := h_mem_146 y hy; linarith)
    (by
      rw [h_ne_zero_162]
      have h0 : vanishing_of_homogeneous_saturation 0 = a := by simp [vanishing_of_homogeneous_saturation]
      rw [h0, sub_self]
      have : exists_bounded_radical_certificate (0 : Space_1 n) = 0 := by simp [exists_bounded_radical_certificate]
      rw [this]; linarith)
  rw [FiniteMeasureSum_7.lintegral_ball_rescale_1 _ a ht]
  refine mul_le_mul' le_rfl (le_trans ?_ h_loc_18941)
  unfold paired_integrals_eq_diagonal
  refine setLIntegral_mono' measurableSet_ball fun ζ hζ => ?_
  apply ENNReal.ofReal_le_ofReal
  rw [Pi.one_apply, one_mul, h_ne_zero_162]
  apply Real.exp_le_exp.2
  have := h_mem_146 ζ (ball_subset_ball (by norm_num) hζ)
  simp only [vanishing_of_homogeneous_saturation] at this ⊢
  linarith

end w_arith.Hyperbolic_1.AnalyticDerivative_6

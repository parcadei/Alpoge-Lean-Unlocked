import P.Space_M11240

noncomputable section
open Metric Set Filter Topology
open scoped ContDiff

namespace w_arith.Hyperbolic_1.DifferentialIntegration.ambient_condition.ContinuousDerivative_4
open w_arith.Hyperbolic_1

private theorem block_weight_sum {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type} (s : Finset ι)
    (f : ι → E → ℝ) {y : E} (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) y) (v : E) :
    mem_weight_subgroup_of_block_diagonal (fun z => ∑ i ∈ s, f i z) y v = ∑ i ∈ s, mem_weight_subgroup_of_block_diagonal (f i) y v := by
  have exi_115 : ∀ᶠ z in 𝓝 y, ∀ i ∈ s, DifferentiableAt ℝ (f i) z := by
    rw [Filter.eventually_all_finset]
    intro i hi
    filter_upwards [(hf i hi).eventually (by simp)] with z hz
    exact hz.differentiableAt (by norm_num)
  have h1 : (fderiv ℝ (fun z => ∑ i ∈ s, f i z)) =ᶠ[𝓝 y] fun z => ∑ i ∈ s, fderiv ℝ (f i) z := by
    filter_upwards [exi_115] with z hz
    exact fderiv_fun_sum hz
  have h2 : fderiv ℝ (fderiv ℝ (fun z => ∑ i ∈ s, f i z)) y = ∑ i ∈ s, fderiv ℝ (fderiv ℝ (f i)) y := by
    rw [h1.fderiv_eq]
    exact fderiv_fun_sum fun i hi => ((hf i hi).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  simp only [mem_weight_subgroup_of_block_diagonal, h2, FunLike.coe_sum, Finset.sum_apply]
  rw [← Finset.sum_div, Finset.sum_add_distrib]

private def exists_geometric_bound_of_generators {n : ℕ} (j : Fin n) : Space_1 n →L[ℂ] Space_1 1 :=
  ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj j

private theorem coordinate_certificate_eq_norm_sq {n : ℕ} (j : Fin n) (y : Space_1 n) : exists_bounded_radical_certificate (exists_geometric_bound_of_generators j y) = ‖y j‖ ^ 2 := by
  simp [exists_bounded_radical_certificate, exists_geometric_bound_of_generators]

private theorem cont_diff_radical_certificate (m : ℕ) : ContDiff ℝ ∞ (exists_bounded_radical_certificate : Space_1 m → ℝ) := by
  unfold exists_bounded_radical_certificate
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private theorem hyperbolic_bound_nonneg {m : ℕ} (u : Space_1 m) : 0 ≤ exists_bounded_radical_certificate u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem has_deriv_at_inv_sub {R t : ℝ} (ht : t < R ^ 2) :
    HasDerivAt (fun s => (R ^ 2 - s)⁻¹) ((R ^ 2 - t) ^ 2)⁻¹ t := by
  have h := ((hasDerivAt_id t).const_sub (R ^ 2)).inv (sub_ne_zero.2 (ne_of_gt ht))
  convert h using 1
  · ext s
    simp
  · simp

private theorem has_deriv_at_inv_sq_sub_sq {R t : ℝ} (ht : t < R ^ 2) :
    HasDerivAt (fun s => ((R ^ 2 - s) ^ 2)⁻¹) (2 * (R ^ 2 - t) / ((R ^ 2 - t) ^ 2) ^ 2) t := by
  have eva_108 : (R ^ 2 - t) ^ 2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 (ne_of_gt ht))
  have h1 : HasDerivAt (fun s => R ^ 2 - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (R ^ 2)
  have h3 := (h1.pow 2).inv eva_108
  convert h3 using 1
  norm_num

private theorem deriv_inv_sub_nonneg {R t : ℝ} (ht : t < R ^ 2) :
    0 ≤ deriv (fun s => (R ^ 2 - s)⁻¹) t := by
  rw [(has_deriv_at_inv_sub ht).deriv]
  positivity

private theorem second_deriv_inv_sub_nonneg {R t : ℝ} (ht : t < R ^ 2) :
    0 ≤ deriv (deriv fun s => (R ^ 2 - s)⁻¹) t := by
  have exi_115 : deriv (fun s => (R ^ 2 - s)⁻¹) =ᶠ[𝓝 t] fun s => ((R ^ 2 - s) ^ 2)⁻¹ := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact (has_deriv_at_inv_sub hs).deriv
  rw [exi_115.deriv_eq, (has_deriv_at_inv_sq_sub_sq ht).deriv]
  have : 0 < R ^ 2 - t := sub_pos.2 ht
  positivity

theorem analytic_condition_ball (hL : matrix_analyticity_hypothesis) {n : ℕ} {R : ℝ} (hR : 0 < R) :
    domain_condition (ball (0 : Space_1 n) R) := by
  obtain ⟨-, hcomp, hchain, h_loc_16538⟩ := hL
  set χ : ℝ → ℝ := fun s => (R ^ 2 - s)⁻¹ with hχ
  set f : Fin n → Space_1 n → ℝ := fun j => exists_bounded_radical_certificate ∘ exists_geometric_bound_of_generators j with hf
  have h_loc_2504 : ∀ j y, f j y = ‖y j‖ ^ 2 := fun j y => coordinate_certificate_eq_norm_sq j y
  have h_loc_15640 : ∀ j, ContDiff ℝ ∞ (f j) := fun j =>
    (cont_diff_radical_certificate 1).comp ((exists_geometric_bound_of_generators j).contDiff.restrict_scalars ℝ)
  have hlt : ∀ y ∈ ball (0 : Space_1 n) R, ∀ j, f j y < R ^ 2 := by
    intro y hy j
    rw [h_loc_2504]
    have h1 : ‖y j‖ < R := lt_of_le_of_lt (norm_le_pi_norm y j) (by simpa using hy)
    exact pow_lt_pow_left₀ h1 (norm_nonneg _) (by norm_num)
  have h_lt_429 : ∀ t, t < R ^ 2 → ContDiffAt ℝ ∞ χ t := fun t ht =>
    (contDiffAt_const.sub contDiffAt_id).inv (sub_ne_zero.2 (ne_of_gt ht))
  have h_loc_5629 : ∀ y ∈ ball (0 : Space_1 n) R, ∀ j, ContDiffAt ℝ ∞ (χ ∘ f j) y := fun y hy j =>
    (h_lt_429 _ (hlt y hy j)).comp y (h_loc_15640 j).contDiffAt
  refine ⟨isOpen_ball, fun y => ∑ j, (χ ∘ f j) y, ?_, ?_, ?_⟩
  · intro y hy
    exact (ContDiffAt.sum fun j _ => h_loc_5629 y hy j).contDiffWithinAt
  · intro y hy v
    rw [block_weight_sum Finset.univ (fun j => χ ∘ f j) (fun j _ => (h_loc_5629 y hy j).of_le (by simp))]
    refine Finset.sum_nonneg fun j _ => ?_
    rw [hchain (Space_1 n) χ (f j) y v ((h_loc_15640 j).contDiffAt.of_le (by simp))
      ((h_lt_429 _ (hlt y hy j)).of_le (by simp))]
    have h_loc_1296 : 0 ≤ mem_weight_subgroup_of_block_diagonal (f j) y v := by
      rw [hf, hcomp (Space_1 n) (Space_1 1) exists_bounded_radical_certificate (exists_geometric_bound_of_generators j) y v ((cont_diff_radical_certificate 1).contDiffAt.of_le (by simp))
        ((exists_geometric_bound_of_generators j).analyticAt y), (h_loc_16538 1 _ _).1]
      exact hyperbolic_bound_nonneg _
    have := deriv_inv_sub_nonneg (hlt y hy j)
    have := second_deriv_inv_sub_nonneg (hlt y hy j)
    positivity
  · intro a
    set A := max a 1 with hA
    set r := Real.sqrt (R ^ 2 - A⁻¹) with hr
    have h_ne_zero_1198 : 0 < A := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hrR : r < R := (Real.sqrt_lt' hR).2 (by have := inv_pos.2 h_ne_zero_1198; linarith)
    have hsub : {y ∈ ball (0 : Space_1 n) R | ∑ j, (χ ∘ f j) y ≤ a} ⊆ closedBall 0 r := by
      rintro y ⟨hy, hya⟩
      rw [mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
      have hpos : ∀ k, 0 < R ^ 2 - f k y := fun k => sub_pos.2 (hlt y hy k)
      have hle : (χ ∘ f j) y ≤ A := by
        refine le_trans ?_ (le_trans hya (le_max_left _ _))
        exact Finset.single_le_sum (f := fun k => (χ ∘ f k) y)
          (fun k _ => inv_nonneg.2 (hpos k).le) (Finset.mem_univ j)
      have h2 : A⁻¹ ≤ R ^ 2 - f j y := by
        have := (inv_le_comm₀ (hpos j) h_ne_zero_1198).1 hle
        exact this
      rw [h_loc_2504] at h2
      have h3 := Real.abs_le_sqrt (x := ‖y j‖) (y := R ^ 2 - A⁻¹) (by linarith)
      rwa [abs_of_nonneg (norm_nonneg _)] at h3
    have hcont : ContinuousOn (fun y => ∑ j, (χ ∘ f j) y) (closedBall (0 : Space_1 n) r) := by
      intro y hy
      have hy' : y ∈ ball (0 : Space_1 n) R := mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hy) hrR)
      exact (ContDiffAt.sum fun j _ => h_loc_5629 y hy' j).continuousAt.continuousWithinAt
    have hclosed := hcont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic (t := Iic a)
    refine (isCompact_closedBall (0 : Space_1 n) r).of_isClosed_subset ?_ ?_
    · convert hclosed using 1
      ext y
      constructor
      · intro hy
        exact ⟨hsub hy, hy.2⟩
      · rintro ⟨hy, hya⟩
        exact ⟨mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hy) hrR), hya⟩
    · exact hsub

end w_arith.Hyperbolic_1.DifferentialIntegration.ambient_condition.ContinuousDerivative_4

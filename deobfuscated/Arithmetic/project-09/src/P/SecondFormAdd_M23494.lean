import P.Space_M11240

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w_arith.Hyperbolic_1.DifferentialIntegration.ambient_condition.LocalMinimumDerivatives

open w_arith.Hyperbolic_1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma eventually_differentiable_of_cont_diff_at {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) :
    ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z :=
  (hf.eventually (by simp)).mono fun _ hz => hz.differentiableAt (by norm_num)

private lemma differentiable_at_fderiv_of_cont_diff {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) :
    DifferentiableAt ℝ (fderiv ℝ f) y :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)

private lemma second_fderiv_add_1 {f g : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) :
    fderiv ℝ (fderiv ℝ (f + g)) y = fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ g) y := by
  have h : fderiv ℝ (f + g) =ᶠ[𝓝 y] fderiv ℝ f + fderiv ℝ g := by
    filter_upwards [eventually_differentiable_of_cont_diff_at hf, eventually_differentiable_of_cont_diff_at hg] with z hfz h_ne_zero_105
    exact fderiv_add hfz h_ne_zero_105
  rw [h.fderiv_eq]
  exact fderiv_add (differentiable_at_fderiv_of_cont_diff hf) (differentiable_at_fderiv_of_cont_diff hg)

private lemma second_fderiv_sub_1 {f g : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) :
    fderiv ℝ (fderiv ℝ (f - g)) y = fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ g) y := by
  have h : fderiv ℝ (f - g) =ᶠ[𝓝 y] fderiv ℝ f - fderiv ℝ g := by
    filter_upwards [eventually_differentiable_of_cont_diff_at hf, eventually_differentiable_of_cont_diff_at hg] with z hfz h_ne_zero_105
    exact fderiv_sub hfz h_ne_zero_105
  rw [h.fderiv_eq]
  exact fderiv_sub (differentiable_at_fderiv_of_cont_diff hf) (differentiable_at_fderiv_of_cont_diff hg)

theorem second_form_add {f g : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (v : E) :
    mem_weight_subgroup_of_block_diagonal (f + g) y v = mem_weight_subgroup_of_block_diagonal f y v + mem_weight_subgroup_of_block_diagonal g y v := by
  simp only [mem_weight_subgroup_of_block_diagonal, second_fderiv_add_1 hf hg]
  simp
  ring

private lemma weight_subgroup_sub {f g : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (v : E) :
    mem_weight_subgroup_of_block_diagonal (f - g) y v = mem_weight_subgroup_of_block_diagonal f y v - mem_weight_subgroup_of_block_diagonal g y v := by
  simp only [mem_weight_subgroup_of_block_diagonal, second_fderiv_sub_1 hf hg]
  simp
  ring

theorem second_form_const_mul {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (c : ℝ) (v : E) :
    mem_weight_subgroup_of_block_diagonal (fun z => c * f z) y v = c * mem_weight_subgroup_of_block_diagonal f y v := by
  have h : fderiv ℝ (fun z => c * f z) =ᶠ[𝓝 y] fun z => c • fderiv ℝ f z := by
    filter_upwards [eventually_differentiable_of_cont_diff_at hf] with z hz
    exact fderiv_const_mul hz c
  have h2 : fderiv ℝ (fun z => c • fderiv ℝ f z) y = c • fderiv ℝ (fderiv ℝ f) y :=
    fderiv_const_smul (differentiable_at_fderiv_of_cont_diff hf) c
  simp only [mem_weight_subgroup_of_block_diagonal, h.fderiv_eq, h2]
  simp
  ring

private lemma second_derivative_nonneg_at_local_min {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y)
    (hm : IsLocalMin f y) (u : E) : 0 ≤ fderiv ℝ (fderiv ℝ f) y u u := by
  by_contra hneg
  rw [not_le] at hneg
  set L := fderiv ℝ (fderiv ℝ f) y
  set g : ℝ → ℝ := fun t => fderiv ℝ f (y + t • u) u with hg
  have h_loc_17868 : ∀ x : ℝ, HasDerivAt (fun t : ℝ => y + t • u) u x := fun x => by
    simpa using ((hasDerivAt_id x).smul_const u).const_add y
  have hL : HasFDerivAt (fderiv ℝ f) L y := (differentiable_at_fderiv_of_cont_diff hf).hasFDerivAt
  have hg0 : g 0 = 0 := by simp [hg, hm.fderiv_eq_zero]
  have hgd : HasDerivAt g (L u u) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ f (y + t • u)) (L u) 0 := by
      have hL' : HasFDerivAt (fderiv ℝ f) L (y + (0 : ℝ) • u) := by simpa using hL
      exact hL'.comp_hasDerivAt (0 : ℝ) (h_loc_17868 0)
    have := h1.clm_apply (hasDerivAt_const (0 : ℝ) u)
    simpa [hg] using this
  have h_gt_4 : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t < 0 := by
    have hs := hgd.tendsto_slope_zero_right
    have : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • (g (0 + t) - g 0) < 0 :=
      hs.eventually (gt_mem_nhds hneg)
    filter_upwards [this, self_mem_nhdsWithin] with t ht h_lt_269
    simp only [zero_add, hg0, sub_zero, smul_eq_mul] at ht
    exact (mul_neg_iff.mp ht).elim (fun h => h.2) fun h => absurd h.1 (not_lt.mpr (inv_pos.mpr h_lt_269).le)
  have hcont : Continuous fun t : ℝ => y + t • u := by fun_prop
  have htend : Tendsto (fun t : ℝ => y + t • u) (𝓝 0) (𝓝 y) := by simpa using hcont.tendsto 0
  have hdiff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f (y + t • u) :=
    htend.eventually (eventually_differentiable_of_cont_diff_at hf)
  have stable_subspace_of_commuting_span : ∀ᶠ t in 𝓝 (0 : ℝ), f y ≤ f (y + t • u) := htend.eventually hm
  obtain ⟨a, ha, hA⟩ := Metric.eventually_nhds_iff_ball.mp (hdiff.and stable_subspace_of_commuting_span)
  obtain ⟨b, hb, hB⟩ := (mem_nhdsGT_iff_exists_Ioo_subset.mp h_gt_4)
  set t := min (a / 2) (b / 2) with ht
  have h_lt_269 : 0 < t := lt_min (half_pos ha) (by have := hb; simp at this; linarith)
  have denominator_mul_height_le_prod : t < b := by
    have : (0 : ℝ) < b := by simpa using hb
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have global_bound_of_local_estimates : ∀ s ∈ Icc 0 t, s ∈ ball (0 : ℝ) a := fun s hs => by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact lt_of_le_of_lt hs.2 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self ha))
  obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => f (y + s • u)) g h_lt_269
    (fun s hs => ((hA s (global_bound_of_local_estimates s hs)).1.hasFDerivAt.comp_hasDerivAt s (h_loc_17868 s)).continuousAt.continuousWithinAt)
    (fun s hs => by
      exact (hA s (global_bound_of_local_estimates s (Ioo_subset_Icc_self hs))).1.hasFDerivAt.comp_hasDerivAt s (h_loc_17868 s))
  have mem_bot_of_is_algebraic : g c < 0 := hB ⟨hc.1, lt_trans hc.2 denominator_mul_height_le_prod⟩
  have hft := (hA t (global_bound_of_local_estimates t ⟨h_lt_269.le, le_rfl⟩)).2
  rw [hcs] at mem_bot_of_is_algebraic
  simp only [zero_smul, add_zero, sub_zero] at mem_bot_of_is_algebraic
  have : f (y + t • u) - f y < 0 := by
    have := div_neg_iff.mp mem_bot_of_is_algebraic
    rcases this with h | h
    · exact absurd h.2 (not_lt.mpr h_lt_269.le)
    · exact h.1
  linarith

theorem second_variation_nonneg_of_local_min {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (hm : IsLocalMin f y) (v : E) :
    0 ≤ mem_weight_subgroup_of_block_diagonal f y v := by
  unfold mem_weight_subgroup_of_block_diagonal
  have := second_derivative_nonneg_at_local_min hf hm v
  have := second_derivative_nonneg_at_local_min hf hm (I • v)
  positivity

theorem levi_form_le_of_local_max {w ψ : E → ℝ} {y : E} (hw : ContDiffAt ℝ 2 w y) (hψ : ContDiffAt ℝ 2 ψ y)
    (hm : IsLocalMax (w - ψ) y) (v : E) : mem_weight_subgroup_of_block_diagonal w y v ≤ mem_weight_subgroup_of_block_diagonal ψ y v := by
  have stable_subspace_of_commuting_span : IsLocalMin (ψ - w) y := by
    have := hm.neg
    simpa [neg_sub, Pi.neg_def, Pi.sub_def] using this
  have := second_variation_nonneg_of_local_min (hψ.sub hw) stable_subspace_of_commuting_span v
  rw [show (fun x => ψ x - w x) = ψ - w from rfl, weight_subgroup_sub hψ hw] at this
  linarith

variable {n : ℕ}

private lemma directional_smul (g : Space_1 n → ℂ) (y w : Space_1 n) (r : ℝ) :
    directional_derivative g y (r • w) = r * directional_derivative g y w := by
  simp only [directional_derivative]
  rw [show I • (r • w) = r • (I • w) from smul_comm _ _ _, map_smul, map_smul]
  simp only [Complex.real_smul]
  ring

private lemma directional_derivative_imaginary_smul (g : Space_1 n → ℂ) (y w : Space_1 n) : directional_derivative g y (I • w) = -I * directional_derivative g y w := by
  simp only [directional_derivative, smul_smul, I_mul_I, neg_smul, one_smul, map_neg]
  ring_nf
  rw [I_sq]
  ring

private lemma directional_derivative_add_2 (g : Space_1 n → ℂ) (y w z : Space_1 n) : directional_derivative g y (w + z) = directional_derivative g y w + directional_derivative g y z := by
  simp only [directional_derivative, smul_add, map_add]
  ring

private lemma directional_derivative_smul (g : Space_1 n → ℂ) (y w : Space_1 n) (c : ℂ) :
    directional_derivative g y (c • w) = (starRingEnd ℂ) c * directional_derivative g y w := by
  have hc : c • w = (c.re : ℝ) • w + (c.im : ℝ) • (I • w) := by
    conv_lhs => rw [← re_add_im c]
    rw [add_smul, mul_comm, mul_smul, Complex.coe_smul, Complex.coe_smul]
    congr 1
    exact smul_comm _ _ _
  rw [hc, directional_derivative_add_2, directional_smul, directional_smul, directional_derivative_imaginary_smul]
  apply Complex.ext <;> simp

private lemma directional_derivative_eq_coordinate_sum (g : Space_1 n → ℂ) (y v : Space_1 n) :
    directional_derivative g y v = ∑ j, (starRingEnd ℂ) (v j) * directional_derivative g y (drop_nonpos_of_zero_direction j) := by
  have wed_100 : v = ∑ j, v j • drop_nonpos_of_zero_direction j := by
    ext i
    simp [drop_nonpos_of_zero_direction, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [wed_100]
  have : ∀ s : Finset (Fin n), directional_derivative g y (∑ j ∈ s, v j • drop_nonpos_of_zero_direction j) = ∑ j ∈ s, (starRingEnd ℂ) (v j) * directional_derivative g y (drop_nonpos_of_zero_direction j) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have := directional_smul g y 0 0
      simpa using this
    | insert a s is_unit_of_invertible_change ih => rw [Finset.sum_insert is_unit_of_invertible_change, Finset.sum_insert is_unit_of_invertible_change, directional_derivative_add_2, directional_derivative_smul, ih]
  exact this _

theorem directional_derivative_square_bound {g : Space_1 n → ℂ} {y : Space_1 n} (_hg : DifferentiableAt ℝ g y) (v : Space_1 n) :
    ‖directional_derivative g y v‖ ^ 2 ≤ (∑ j, ‖directional_derivative g y (drop_nonpos_of_zero_direction j)‖ ^ 2) * exists_bounded_radical_certificate v := by
  rw [directional_derivative_eq_coordinate_sum]
  have h1 : ‖∑ j, (starRingEnd ℂ) (v j) * directional_derivative g y (drop_nonpos_of_zero_direction j)‖ ≤ ∑ j, ‖v j‖ * ‖directional_derivative g y (drop_nonpos_of_zero_direction j)‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖v j‖) fun j => ‖directional_derivative g y (drop_nonpos_of_zero_direction j)‖
  calc ‖∑ j, (starRingEnd ℂ) (v j) * directional_derivative g y (drop_nonpos_of_zero_direction j)‖ ^ 2 ≤ (∑ j, ‖v j‖ * ‖directional_derivative g y (drop_nonpos_of_zero_direction j)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2
    _ = _ := by rw [exists_bounded_radical_certificate, mul_comm]

end w_arith.Hyperbolic_1.DifferentialIntegration.ambient_condition.LocalMinimumDerivatives

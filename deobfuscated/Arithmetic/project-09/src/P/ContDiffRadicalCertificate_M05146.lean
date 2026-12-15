import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w_arith.Hyperbolic_1.AnalyticCoordinateMaps
open w_arith.Hyperbolic_1
variable {n : ℕ}

private def tower_map_of_zero_length_extension : Space_1 (n + 1) →L[ℂ] Space_1 n := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ

private lemma coe_tower_map_eq_tail : ⇑(tower_map_of_zero_length_extension : Space_1 (n + 1) →L[ℂ] Space_1 n) = Fin.tail := rfl

private lemma restrict_scalars_tail_eq_tail :
    ⇑((tower_map_of_zero_length_extension : Space_1 (n + 1) →L[ℂ] Space_1 n).restrictScalars ℝ) = Fin.tail := rfl

private lemma cont_diff_radical_certificate {m : ℕ} {k : WithTop ℕ∞} : ContDiff ℝ k (exists_bounded_radical_certificate : Space_1 m → ℝ) := by
  unfold exists_bounded_radical_certificate
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private lemma directional_derivative_add_2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (g : E → ℂ) (y v w : E) :
    directional_derivative g y (v + w) = directional_derivative g y v + directional_derivative g y w := by
  simp only [directional_derivative, smul_add, map_add]; ring

private lemma directional_derivative_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (g : E → ℂ) (y v : E) (c : ℂ) :
    directional_derivative g y (c • v) = (starRingEnd ℂ) c * directional_derivative g y v := by
  have h1 : c • v = c.re • v + c.im • (I • v) := by
    conv_lhs => rw [← Complex.re_add_im c]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  have h2 : I • c • v = (-c.im) • v + c.re • (I • v) := by
    rw [← mul_smul]
    conv_lhs => rw [← Complex.re_add_im c]
    have : I * (↑c.re + ↑c.im * I) = ((-c.im : ℝ) : ℂ) + (c.re : ℂ) * I := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [this, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  have hc : (starRingEnd ℂ) c = (c.re : ℂ) - (c.im : ℂ) * I := by
    apply Complex.ext <;> simp
  set D := fderiv ℝ g y
  have e1 : D (c • v) = c.re • D v + c.im • D (I • v) := by
    rw [h1, D.map_add, D.map_smul, D.map_smul]
  have e2 : D (I • c • v) = (-c.im) • D v + c.re • D (I • v) := by
    rw [h2, D.map_add, D.map_smul, D.map_smul]
  simp only [directional_derivative]
  rw [e1, e2, hc]
  simp only [Complex.real_smul]
  push_cast
  linear_combination (↑c.im * D (I • v) / 2) * Complex.I_sq

private lemma directional_derivative_zero_2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (g : E → ℂ) (y : E) :
    directional_derivative g y 0 = 0 := by
  simp [directional_derivative]

private lemma directional_derivative_eq_coordinate_sum {m : ℕ} (g : Space_1 m → ℂ) (y v : Space_1 m) :
    directional_derivative g y v = ∑ j, (starRingEnd ℂ) (v j) * directional_derivative g y (drop_nonpos_of_zero_direction j) := by
  have wed_100 : v = ∑ j, v j • drop_nonpos_of_zero_direction j := by
    ext i; simp [drop_nonpos_of_zero_direction, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [wed_100]
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp [directional_derivative_zero_2]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, directional_derivative_add_2, directional_derivative_smul, ih]

private lemma norm_sum_mul_sq_le {m : ℕ} (a b : Fin m → ℂ) :
    ‖∑ j, a j * b j‖ ^ 2 ≤ (∑ j, ‖a j‖ ^ 2) * ∑ j, ‖b j‖ ^ 2 := by
  calc ‖∑ j, a j * b j‖ ^ 2 ≤ (∑ j, ‖a j‖ * ‖b j‖) ^ 2 := by
        gcongr
        exact (norm_sum_le _ _).trans (le_of_eq (by simp))
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

private lemma directional_derivative_square_bound {m : ℕ} (g : Space_1 m → ℂ) (y v : Space_1 m) :
    ‖directional_derivative g y v‖ ^ 2 ≤ (exists_bounded_radical_certificate fun j => directional_derivative g y (drop_nonpos_of_zero_direction j)) * exists_bounded_radical_certificate v := by
  rw [directional_derivative_eq_coordinate_sum]
  refine (norm_sum_mul_sq_le _ _).trans (le_of_eq ?_)
  simp only [exists_bounded_radical_certificate, Complex.norm_conj]; ring


private lemma has_deriv_at_mul_log_one_add (l : ℝ) {x : ℝ} (hx : 0 < 1 + x) :
    HasDerivAt (fun y => l * Real.log (1 + y)) (l * (1 / (1 + x))) x :=
  (((hasDerivAt_id' x).const_add 1).log hx.ne').const_mul l

private lemma first_and_second_derivatives_scaled_log (l : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    deriv (fun y => l * Real.log (1 + y)) x = l * (1 / (1 + x)) ∧
      deriv (deriv fun y => l * Real.log (1 + y)) x = l * (-1 / (1 + x) ^ 2) := by
  refine ⟨(has_deriv_at_mul_log_one_add l (by linarith)).deriv, ?_⟩
  have he : (deriv fun y => l * Real.log (1 + y)) =ᶠ[𝓝 x] fun y => l * (1 + y)⁻¹ := by
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < x by linarith)] with y hy
    rw [(has_deriv_at_mul_log_one_add l (by linarith [mem_Ioi.mp hy])).deriv, one_div]
  rw [he.deriv_eq]
  have h := (((hasDerivAt_id' x).const_add 1).inv (by linarith : (1 : ℝ) + x ≠ 0)).const_mul l
  exact h.deriv

private lemma derivative_log_tail (hL : matrix_analyticity_hypothesis) {l : ℝ} (hl : 0 < l) (q v : Space_1 (n + 1)) :
    l * exists_bounded_radical_certificate (Fin.tail v) / (1 + exists_bounded_radical_certificate (Fin.tail q)) ^ 2 ≤
      mem_weight_subgroup_of_block_diagonal (fun q => l * Real.log (1 + exists_bounded_radical_certificate (Fin.tail q))) q v := by
  obtain ⟨-, h2, h3, h4⟩ := hL
  have hN : 0 ≤ exists_bounded_radical_certificate (Fin.tail q) := Finset.sum_nonneg fun _ _ => by positivity
  have hV : 0 ≤ exists_bounded_radical_certificate (Fin.tail v) := Finset.sum_nonneg fun _ _ => by positivity
  have h_loc_10520 : ContDiff ℝ 2 (fun q : Space_1 (n + 1) => exists_bounded_radical_certificate (Fin.tail q)) :=
    cont_diff_radical_certificate.comp (tower_map_of_zero_length_extension.restrictScalars ℝ).contDiff
  have h_loc_1296 : mem_weight_subgroup_of_block_diagonal (fun q : Space_1 (n + 1) => exists_bounded_radical_certificate (Fin.tail q)) q v = exists_bounded_radical_certificate (Fin.tail v) := by
    have han : AnalyticAt ℂ (Fin.tail : Space_1 (n + 1) → Space_1 n) q := by
      rw [← coe_tower_map_eq_tail]; exact tower_map_of_zero_length_extension.analyticAt q
    have := h2 (Space_1 (n + 1)) (Space_1 n) exists_bounded_radical_certificate Fin.tail q v cont_diff_radical_certificate.contDiffAt han
    rw [show (fun q : Space_1 (n + 1) => exists_bounded_radical_certificate (Fin.tail q)) = exists_bounded_radical_certificate ∘ Fin.tail from rfl, this]
    rw [show fderiv ℂ (Fin.tail : Space_1 (n + 1) → Space_1 n) q = tower_map_of_zero_length_extension by
      rw [← coe_tower_map_eq_tail]; exact tower_map_of_zero_length_extension.fderiv]
    exact (h4 n _ _).1
  have h_loc_11417 : exists_real_invertible_intertwiner (fun z : Space_1 (n + 1) => ((exists_bounded_radical_certificate (Fin.tail z) : ℝ) : ℂ)) q v = star (Fin.tail q) ⬝ᵥ Fin.tail v := by
    have hG : DifferentiableAt ℝ (fun z : Space_1 n => (exists_bounded_radical_certificate z : ℂ)) (Fin.tail q) :=
      Complex.ofRealCLM.differentiableAt.comp _ (cont_diff_radical_certificate (k := 1)).differentiable_one.differentiableAt
    have hfd := fderiv_comp q hG ((tower_map_of_zero_length_extension.restrictScalars ℝ).differentiableAt)
    rw [show fderiv ℝ (Fin.tail : Space_1 (n + 1) → Space_1 n) q = tower_map_of_zero_length_extension.restrictScalars ℝ by
      rw [← restrict_scalars_tail_eq_tail]; exact (tower_map_of_zero_length_extension.restrictScalars ℝ).fderiv] at hfd
    have := (h4 n (Fin.tail q) (Fin.tail v)).2
    simp only [exists_real_invertible_intertwiner] at this ⊢
    erw [hfd]
    exact this
  have h_loc_20861 : ContDiffAt ℝ 2 (fun x => l * Real.log (1 + x)) (exists_bounded_radical_certificate (Fin.tail q)) :=
    contDiffAt_const.mul ((contDiffAt_const.add contDiffAt_id).log (by positivity))
  have hχ := h3 (Space_1 (n + 1)) (fun x => l * Real.log (1 + x)) (fun q => exists_bounded_radical_certificate (Fin.tail q)) q v
    h_loc_10520.contDiffAt h_loc_20861
  obtain ⟨exists_normalized_moment_derivative, has_deriv_at_linear_mul_difference⟩ := first_and_second_derivatives_scaled_log l hN
  rw [show (fun q : Space_1 (n + 1) => l * Real.log (1 + exists_bounded_radical_certificate (Fin.tail q))) =
    (fun x => l * Real.log (1 + x)) ∘ (fun q => exists_bounded_radical_certificate (Fin.tail q)) from rfl, hχ, h_loc_1296, h_loc_11417, exists_normalized_moment_derivative, has_deriv_at_linear_mul_difference]
  have hP : ‖star (Fin.tail q) ⬝ᵥ Fin.tail v‖ ^ 2 ≤ exists_bounded_radical_certificate (Fin.tail q) * exists_bounded_radical_certificate (Fin.tail v) := by
    have := norm_sum_mul_sq_le (fun i => star (Fin.tail q i)) (Fin.tail v)
    simpa [dotProduct, exists_bounded_radical_certificate, norm_star] using this
  set N := exists_bounded_radical_certificate (Fin.tail q)
  set V := exists_bounded_radical_certificate (Fin.tail v)
  set P := ‖star (Fin.tail q) ⬝ᵥ Fin.tail v‖ ^ 2
  have key : l * (1 / (1 + N)) * V + l * (-1 / (1 + N) ^ 2) * P - l * V / (1 + N) ^ 2 =
      l * (N * V - P) / (1 + N) ^ 2 := by
    field_simp; ring
  have : 0 ≤ l * (N * V - P) / (1 + N) ^ 2 :=
    div_nonneg (mul_nonneg hl.le (sub_nonneg.2 hP)) (by positivity)
  linarith

private lemma continuous_tail : Continuous (Fin.tail : Space_1 (n + 1) → Space_1 n) := by
  rw [← coe_tower_map_eq_tail]; exact tower_map_of_zero_length_extension.continuous

private lemma directional_derivative_tail {g : Space_1 n → ℂ} {q : Space_1 (n + 1)} (hg : DifferentiableAt ℝ g (Fin.tail q))
    (v : Space_1 (n + 1)) : directional_derivative (fun q => g (Fin.tail q)) q v = directional_derivative g (Fin.tail q) (Fin.tail v) := by
  have hfd := fderiv_comp q hg ((tower_map_of_zero_length_extension.restrictScalars ℝ).differentiableAt)
  rw [show fderiv ℝ (Fin.tail : Space_1 (n + 1) → Space_1 n) q = tower_map_of_zero_length_extension.restrictScalars ℝ by
    rw [← restrict_scalars_tail_eq_tail]; exact (tower_map_of_zero_length_extension.restrictScalars ℝ).fderiv] at hfd
  simp only [directional_derivative]
  erw [hfd]
  rfl

theorem continuous_root_branch_relation (hL : matrix_analyticity_hypothesis) {Ω : Set (Space_1 (n + 1))} (h_mem_2487 : IsOpen Ω) {root : Space_1 (n + 1) → ℂ}
    (scaled_root_bound : ContinuousOn root Ω) {U : Set (Space_1 n)} (hUo : IsOpen U) {t : Space_1 n → ℂ} (ht : ContinuousOn t U)
    (heq : ∀ q ∈ Ω, Fin.tail q ∈ U → root q = t (Fin.tail q) → ∀ᶠ q' in 𝓝 q, root q' = t (Fin.tail q'))
    {y₀ : Space_1 n} {r : ℝ} (hU : closedBall y₀ r ⊆ U) {g : Space_1 n → ℂ} (hg : analytic_on_domain_1 (ball y₀ r) g) {l : ℝ}
    (hl : 0 < l) :
    valuation_compatible_subalgebra Ω ({q : Space_1 (n + 1) | Fin.tail q ∈ U ∧ root q = t (Fin.tail q)}.indicator fun q => g (Fin.tail q))
      ({q : Space_1 (n + 1) | Fin.tail q ∈ U ∧ root q = t (Fin.tail q)}.indicator fun q =>
        (1 + exists_bounded_radical_certificate (Fin.tail q)) ^ 2 / l * exists_bounded_radical_certificate fun j => directional_derivative g (Fin.tail q) (drop_nonpos_of_zero_direction j))
      fun q => l * Real.log (1 + exists_bounded_radical_certificate (Fin.tail q)) := by
  have mem_bot_of_is_algebraic : ContDiff ℝ ∞ g := hg.1
  have polynomial_criterion_of_level_bounds : tsupport g ⊆ closedBall y₀ r := hg.2.2.trans ball_subset_closedBall
  have hg0 : ∀ ξ, ξ ∉ closedBall y₀ r → g ξ = 0 := fun ξ hξ =>
    image_eq_zero_of_notMem_tsupport fun h => hξ (polynomial_criterion_of_level_bounds h)
  have h_loc_9689 : ∀ ξ, ξ ∉ closedBall y₀ r → ∀ v, directional_derivative g ξ v = 0 := by
    intro ξ hξ v
    have : fderiv ℝ g ξ = 0 := by
      by_contra h
      exact hξ (polynomial_criterion_of_level_bounds (support_fderiv_subset ℝ h))
    simp [directional_derivative, this]
  set S : Set (Space_1 (n + 1)) := {q | Fin.tail q ∈ U ∧ root q = t (Fin.tail q)} with h_loc_17124
  set k : Space_1 n → ℝ := fun ξ => (1 + exists_bounded_radical_certificate ξ) ^ 2 / l * exists_bounded_radical_certificate fun j => directional_derivative g ξ (drop_nonpos_of_zero_direction j) with hk
  have matrix_comparison_of_local_data : ∀ ξ, ξ ∉ closedBall y₀ r → k ξ = 0 := by
    intro ξ hξ; simp [hk, h_loc_9689 ξ hξ, exists_bounded_radical_certificate]
  have h_loc_891 : ∀ m : ℕ, Continuous (exists_bounded_radical_certificate : Space_1 m → ℝ) := fun m => (cont_diff_radical_certificate (k := 0)).continuous
  have h_cont_126 : Continuous k := by
    have hD : ∀ j, Continuous fun ξ => directional_derivative g ξ (drop_nonpos_of_zero_direction j) := by
      intro j
      have hfc := mem_bot_of_is_algebraic.continuous_fderiv (by simp)
      simp only [directional_derivative]
      fun_prop
    have hN : Continuous fun ξ => exists_bounded_radical_certificate fun j => directional_derivative g ξ (drop_nonpos_of_zero_direction j) := by
      simp only [exists_bounded_radical_certificate]; fun_prop
    simp only [hk]
    exact (((continuous_const.add (h_loc_891 n)).pow 2).div_const l).mul hN
  have hloc : ∀ q ∈ Ω,
      ((S.indicator fun q => g (Fin.tail q)) =ᶠ[𝓝 q] (fun q => g (Fin.tail q)) ∧
        (S.indicator fun q => k (Fin.tail q)) =ᶠ[𝓝 q] (fun q => k (Fin.tail q))) ∨
      ((S.indicator fun q => g (Fin.tail q)) =ᶠ[𝓝 q] 0 ∧ (S.indicator fun q => k (Fin.tail q)) =ᶠ[𝓝 q] 0) := by
    intro q hq
    by_cases h_mem_1460 : q ∈ S
    · left
      have exi_115 : ∀ᶠ q' in 𝓝 q, q' ∈ S := by
        filter_upwards [heq q hq h_mem_1460.1 h_mem_1460.2,
          continuous_tail.continuousAt.preimage_mem_nhds (hUo.mem_nhds h_mem_1460.1)] with q' h1 h2
        exact ⟨h2, h1⟩
      constructor <;> filter_upwards [exi_115] with q' hq' <;> simp [Set.indicator_of_mem hq']
    · right
      by_cases h_mem_2319 : Fin.tail q ∈ U
      · have eva_108 : root q ≠ t (Fin.tail q) := fun h => h_mem_1460 ⟨h_mem_2319, h⟩
        have hc : ContinuousAt (fun q' => root q' - t (Fin.tail q')) q :=
          (scaled_root_bound.continuousAt (h_mem_2487.mem_nhds hq)).sub
            ((ht.continuousAt (hUo.mem_nhds h_mem_2319)).comp continuous_tail.continuousAt)
        have exi_115 : ∀ᶠ q' in 𝓝 q, q' ∉ S := by
          filter_upwards [hc.eventually_ne (sub_ne_zero.2 eva_108)] with q' h hS'
          exact h (sub_eq_zero.2 hS'.2)
        constructor <;> filter_upwards [exi_115] with q' hq' <;> simp [Set.indicator_of_notMem hq']
      · have h_loc_18040 : Fin.tail q ∉ closedBall y₀ r := fun h => h_mem_2319 (hU h)
        have exi_115 : ∀ᶠ q' in 𝓝 q, (Fin.tail q' : Space_1 n) ∉ closedBall y₀ r :=
          continuous_tail.continuousAt.preimage_mem_nhds (isClosed_closedBall.isOpen_compl.mem_nhds h_loc_18040)
        constructor <;> filter_upwards [exi_115] with q' hq' <;>
          by_cases h : q' ∈ S <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, h, hg0 _ hq', matrix_comparison_of_local_data _ hq']
  have hgt : ContDiff ℝ ∞ fun q : Space_1 (n + 1) => g (Fin.tail q) :=
    mem_bot_of_is_algebraic.comp (tower_map_of_zero_length_extension.restrictScalars ℝ).contDiff
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases hloc q hq with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact (hgt.contDiffAt.congr_of_eventuallyEq h1).contDiffWithinAt
    · exact (contDiff_const.contDiffAt.congr_of_eventuallyEq h1).contDiffWithinAt
  · refine ContDiff.contDiffOn ?_
    refine contDiff_const.mul (ContDiff.log (contDiff_const.add
      (cont_diff_radical_certificate.comp (tower_map_of_zero_length_extension.restrictScalars ℝ).contDiff)) fun q => ?_)
    have : 0 ≤ exists_bounded_radical_certificate (Fin.tail q) := Finset.sum_nonneg fun _ _ => by positivity
    change 1 + exists_bounded_radical_certificate (Fin.tail q) ≠ 0
    positivity
  · intro q hq
    rcases hloc q hq with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact ((h_cont_126.comp continuous_tail).continuousAt.congr_of_eventuallyEq h2).continuousWithinAt
    · exact (continuous_const.continuousAt.congr_of_eventuallyEq h2).continuousWithinAt
  · intro q hq
    have hN : 0 ≤ exists_bounded_radical_certificate (Fin.tail q) := Finset.sum_nonneg fun _ _ => by positivity
    have h_le_5788 : 0 ≤ k (Fin.tail q) := by
      simp only [hk]
      exact mul_nonneg (div_nonneg (by positivity) hl.le) (Finset.sum_nonneg fun _ _ => by positivity)
    refine ⟨Set.indicator_nonneg (fun q' _ => ?_) q, fun v => ⟨?_, ?_⟩⟩
    · have : 0 ≤ exists_bounded_radical_certificate (Fin.tail q') := Finset.sum_nonneg fun _ _ => by positivity
      exact mul_nonneg (div_nonneg (by positivity) hl.le) (Finset.sum_nonneg fun _ _ => by positivity)
    · have hV : 0 ≤ exists_bounded_radical_certificate (Fin.tail v) := Finset.sum_nonneg fun _ _ => by positivity
      exact le_trans (by positivity) (derivative_log_tail hL hl q v)
    · rcases hloc q hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hd : directional_derivative (S.indicator fun q => g (Fin.tail q)) q v = directional_derivative g (Fin.tail q) (Fin.tail v) := by
          rw [← directional_derivative_tail (mem_bot_of_is_algebraic.differentiable (by simp)).differentiableAt v]
          simp only [directional_derivative, h1.fderiv_eq]
        rw [hd, h2.eq_of_nhds]
        refine (directional_derivative_square_bound g (Fin.tail q) (Fin.tail v)).trans ?_
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (derivative_log_tail hL hl q v) h_le_5788)
        simp only [hk]
        field_simp
      · have hd : directional_derivative (S.indicator fun q => g (Fin.tail q)) q v = 0 := by
          simp only [directional_derivative, h1.fderiv_eq]; simp
        rw [hd, h2.eq_of_nhds]
        simp

end w_arith.Hyperbolic_1.AnalyticCoordinateMaps

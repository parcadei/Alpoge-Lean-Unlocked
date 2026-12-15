import P.NormalLevelSubgroup_M10377

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis

open Hyperbolic_1 (matrix_analyticity_hypothesis analytic_map_measure_condition analytic_map_differential_condition differential_data_analytic_condition)

namespace continuous_polynomial_evaluation_1

open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate mem_weight_subgroup_of_block_diagonal exists_real_invertible_intertwiner domain_condition)
open Filter Topology Metric
open scoped ContDiff

theorem cont_diff_radical_certificate {ι : Type} [Fintype ι] {r : ℕ∞ω} : ContDiff ℝ r (exists_bounded_radical_certificate : (ι → ℂ) → ℝ) := by
  show ContDiff ℝ r (fun v : ι → ℂ => ∑ i, ‖v i‖ ^ 2)
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℂ).comp (contDiff_apply ℝ ℂ i)

theorem hyperbolic_bound_nonneg {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ exists_bounded_radical_certificate v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem second_form_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (v : E) :
    mem_weight_subgroup_of_block_diagonal (f + g) y v = mem_weight_subgroup_of_block_diagonal f y v + mem_weight_subgroup_of_block_diagonal g y v := by
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg1 : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have exi_115 : fderiv ℝ (f + g) =ᶠ[𝓝 y] fderiv ℝ f + fderiv ℝ g := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with z coordinate_height_bound_one hz2
    exact fderiv_add (coordinate_height_bound_one.differentiableAt (by norm_num)) (hz2.differentiableAt (by norm_num))
  have h2 : fderiv ℝ (fderiv ℝ (f + g)) y = fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ g) y := by
    rw [exi_115.fderiv_eq]; exact fderiv_add hf1 hg1
  unfold mem_weight_subgroup_of_block_diagonal
  rw [h2]
  simp only [FunLike.coe_add, Pi.add_apply]
  ring

theorem derivative_comp_certificate (hL : matrix_analyticity_hypothesis) {m j : ℕ} {H : Space_1 m → Space_1 j} {q : Space_1 m}
    (hH : AnalyticAt ℂ H q)
    (v : Space_1 m) : mem_weight_subgroup_of_block_diagonal (exists_bounded_radical_certificate ∘ H) q v = exists_bounded_radical_certificate (fderiv ℂ H q v) := by
  rw [hL.2.1 (Space_1 m) (Space_1 j) exists_bounded_radical_certificate H q v cont_diff_radical_certificate.contDiffAt hH]
  exact (hL.2.2.2 j (H q) (fderiv ℂ H q v)).1

theorem deriv_inv_one_sub {y : ℝ} (hy : y < 1) :
    deriv (fun x : ℝ => (1 - x)⁻¹) y = ((1 - y) ^ 2)⁻¹ := by
  have eva_108 : (1 : ℝ) - y ≠ 0 := by linarith
  have h := ((hasDerivAt_id y).const_sub 1).inv eva_108
  rw [show (fun x : ℝ => (1 - x)⁻¹) = (fun x => 1 - id x)⁻¹ from rfl, h.deriv]
  simp

theorem second_deriv_inv_one_sub_nonneg {y : ℝ} (hy : y < 1) :
    0 ≤ deriv (deriv fun x : ℝ => (1 - x)⁻¹) y := by
  have exi_115 : deriv (fun x : ℝ => (1 - x)⁻¹) =ᶠ[𝓝 y] fun x => ((1 - x) ^ 2)⁻¹ := by
    filter_upwards [Iio_mem_nhds hy] with x hx using deriv_inv_one_sub hx
  have eva_108 : ((1 : ℝ) - y) ^ 2 ≠ 0 := pow_ne_zero _ (by linarith)
  have h := (((hasDerivAt_id y).const_sub 1).pow 2).inv eva_108
  rw [exi_115.deriv_eq, show (fun x : ℝ => ((1 - x) ^ 2)⁻¹) = ((fun x => 1 - id x) ^ 2)⁻¹ from rfl,
    h.deriv]
  have hpos : 0 < 1 - y := by linarith
  simp only [id]
  apply div_nonneg _ (by positivity)
  norm_num
  nlinarith [hpos]

theorem small_certificate_locus_estimate (hL : matrix_analyticity_hypothesis) {m k : ℕ} {g : Space_1 m → ℂ}
    {F : Space_1 m → Space_1 k}
    (hg : Continuous g) (hgA : ∀ q, g q ≠ 0 → AnalyticAt ℂ g q)
    (h_ne_zero_1014 : ∀ q, g q ≠ 0 → AnalyticAt ℂ F q) :
    domain_condition {q | g q ≠ 0 ∧ exists_bounded_radical_certificate (F q) < 1} := by
  set Ω := {q | g q ≠ 0 ∧ exists_bounded_radical_certificate (F q) < 1} with h_mem_2487
  set G : Space_1 m → Space_1 (m + 1) := fun q => Fin.cons (g q)⁻¹ q with hG
  set χ : ℝ → ℝ := fun x => (1 - x)⁻¹ with hχ
  have h_mem_251 : ∀ q, g q ≠ 0 → AnalyticAt ℂ G q := by
    intro q hq
    refine analyticAt_pi_iff.mpr fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero]
      exact (hgA q hq).inv hq
    · simp only [Fin.cons_succ]
      exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i).analyticAt q
  have h_loc_7550 : ∀ x : ℝ, x < 1 → ContDiffAt ℝ ∞ χ x := fun x hx =>
    (contDiffAt_const.sub contDiffAt_id).inv (by simp only [id]; linarith)
  have h_ne_zero_496 : ∀ q, g q ≠ 0 → ContDiffAt ℝ ∞ (exists_bounded_radical_certificate ∘ G) q := fun q hq =>
    cont_diff_radical_certificate.contDiffAt.comp q (((h_mem_251 q hq).contDiffAt).restrict_scalars ℝ)
  have h_loc_12245 : ∀ q, g q ≠ 0 → ContDiffAt ℝ ∞ (exists_bounded_radical_certificate ∘ F) q := fun q hq =>
    cont_diff_radical_certificate.contDiffAt.comp q (((h_ne_zero_1014 q hq).contDiffAt).restrict_scalars ℝ)
  have hρ : ∀ q ∈ Ω, ContDiffAt ℝ ∞ (exists_bounded_radical_certificate ∘ G + χ ∘ (exists_bounded_radical_certificate ∘ F)) q := fun q hq =>
    (h_ne_zero_496 q hq.1).add ((h_loc_7550 _ hq.2).comp q (h_loc_12245 q hq.1))
  have h_loc_12792 : ∀ x : ℝ, x < 1 → 0 < χ x := fun x hx => inv_pos.mpr (by linarith)
  have h_loc_19882 : ∀ q, exists_bounded_radical_certificate (G q) = ‖(g q)⁻¹‖ ^ 2 + exists_bounded_radical_certificate q := fun q => by
    simp only [hG, exists_bounded_radical_certificate, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have hFc : ∀ q, g q ≠ 0 → ContinuousAt (fun z => exists_bounded_radical_certificate (F z)) q := fun q hq =>
    (cont_diff_radical_certificate (r := 0)).continuous.continuousAt.comp (h_ne_zero_1014 q hq).continuousAt
  have hopen : IsOpen Ω := by
    refine isOpen_iff_mem_nhds.mpr fun q hq => ?_
    have h1 : ∀ᶠ z in 𝓝 q, g z ≠ 0 := hg.continuousAt.eventually_ne hq.1
    have h2 : ∀ᶠ z in 𝓝 q, exists_bounded_radical_certificate (F z) < 1 := (hFc q hq.1).eventually_lt continuousAt_const hq.2
    filter_upwards [h1, h2] with z coordinate_height_bound_one hz2
    exact ⟨coordinate_height_bound_one, hz2⟩
  refine ⟨hopen, exists_bounded_radical_certificate ∘ G + χ ∘ (exists_bounded_radical_certificate ∘ F), fun q hq => (hρ q hq).contDiffWithinAt, ?_, ?_⟩
  · intro q hq v
    have h_loc_335 : (2 : ℕ∞ω) ≤ ∞ := by
      simp
    have nor_101 : ContDiffAt ℝ 2 (χ ∘ (exists_bounded_radical_certificate ∘ F)) q :=
      ((h_loc_7550 _ hq.2).comp q (h_loc_12245 q hq.1)).of_le h_loc_335
    rw [second_form_add ((h_ne_zero_496 q hq.1).of_le h_loc_335) nor_101,
      derivative_comp_certificate hL (h_mem_251 q hq.1),
      hL.2.2.1 (Space_1 m) χ (exists_bounded_radical_certificate ∘ F) q v ((h_loc_12245 q hq.1).of_le h_loc_335)
        ((h_loc_7550 _ hq.2).of_le h_loc_335),
      derivative_comp_certificate hL (h_ne_zero_1014 q hq.1)]
    have exists_normalized_moment_derivative : 0 ≤ deriv χ ((exists_bounded_radical_certificate ∘ F) q) := by
      rw [Function.comp_apply, hχ, deriv_inv_one_sub hq.2]; positivity
    have has_deriv_at_linear_mul_difference := second_deriv_inv_one_sub_nonneg hq.2
    have := hyperbolic_bound_nonneg (fderiv ℂ G q v)
    have := hyperbolic_bound_nonneg (fderiv ℂ F q v)
    have : 0 ≤ deriv χ ((exists_bounded_radical_certificate ∘ F) q) * exists_bounded_radical_certificate (fderiv ℂ F q v) := mul_nonneg exists_normalized_moment_derivative (hyperbolic_bound_nonneg _)
    have h_le_8625 : 0 ≤ deriv (deriv χ) ((exists_bounded_radical_certificate ∘ F) q) := by
      rw [Function.comp_apply, hχ]; exact has_deriv_at_linear_mul_difference
    exact add_nonneg (hyperbolic_bound_nonneg _)
      (add_nonneg (mul_nonneg exists_normalized_moment_derivative (hyperbolic_bound_nonneg _)) (mul_nonneg h_le_8625 (sq_nonneg _)))
  · intro c
    have h_loc_15676 : ∀ y ∈ Ω, (exists_bounded_radical_certificate ∘ G + χ ∘ (exists_bounded_radical_certificate ∘ F)) y ≤ c →
        exists_bounded_radical_certificate y ≤ c ∧ 1 ≤ c * ‖g y‖ ^ 2 ∧ c * exists_bounded_radical_certificate (F y) ≤ c - 1 := by
      intro y hy h_mem_134
      simp only [Pi.add_apply, Function.comp_apply, h_loc_19882] at h_mem_134
      have hx0 := hyperbolic_bound_nonneg (F y)
      have h1x : 0 < 1 - exists_bounded_radical_certificate (F y) := by linarith [hy.2]
      have h_loc_5658 : χ (exists_bounded_radical_certificate (F y)) * (1 - exists_bounded_radical_certificate (F y)) = 1 := by
        simp only [hχ]; exact inv_mul_cancel₀ h1x.ne'
      have h_le_4882 := h_loc_12792 _ hy.2
      have h_lt_593 : 0 < ‖g y‖ ^ 2 := by have := norm_pos_iff.mpr hy.1; positivity
      have h_le_4874 : ‖(g y)⁻¹‖ ^ 2 * ‖g y‖ ^ 2 = 1 := by
        rw [norm_inv, inv_pow]; exact inv_mul_cancel₀ h_lt_593.ne'
      have h_le_8294 : 0 ≤ ‖(g y)⁻¹‖ ^ 2 := by positivity
      have hy0 := hyperbolic_bound_nonneg y
      refine ⟨by linarith, ?_, ?_⟩
      · nlinarith
      · nlinarith
    by_cases hc : c < 1
    · convert isCompact_empty
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro hy
      by_contra hle
      push Not at hle
      obtain ⟨h1, h2, h3⟩ := h_loc_15676 y hy hle
      nlinarith [hyperbolic_bound_nonneg (F y), hyperbolic_bound_nonneg y, sq_nonneg ‖g y‖]
    push Not at hc
    set K0 := {q : Space_1 m | exists_bounded_radical_certificate q ≤ c ∧ 1 ≤ c * ‖g q‖ ^ 2} with h_arg_14166
    have hK0 : IsClosed K0 :=
      (isClosed_le (cont_diff_radical_certificate (r := 0)).continuous continuous_const).inter
        (isClosed_le continuous_const (continuous_const.mul (hg.norm.pow 2)))
    have h_ne_zero_312 : ∀ q ∈ K0, g q ≠ 0 := fun q hq h => by
      have := hq.2
      rw [h, norm_zero] at this
      norm_num at this
    set K := K0 ∩ (fun z => exists_bounded_radical_certificate (F z)) ⁻¹' {x | c * x ≤ c - 1} with h_loc_10744
    have hK : IsClosed K := ContinuousOn.preimage_isClosed_of_isClosed
      (fun q hq => (hFc q (h_ne_zero_312 q hq)).continuousWithinAt) hK0
      (isClosed_le (continuous_const.mul continuous_id) continuous_const)
    have h_subset_14 : K ⊆ Ω := fun q hq => ⟨h_ne_zero_312 q hq.1, by
      have h := hq.2
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at h
      nlinarith⟩
    have hS : {y ∈ Ω | (exists_bounded_radical_certificate ∘ G + χ ∘ (exists_bounded_radical_certificate ∘ F)) y ≤ c} =
        K ∩ (exists_bounded_radical_certificate ∘ G + χ ∘ (exists_bounded_radical_certificate ∘ F)) ⁻¹' Set.Iic c := by
      ext y
      constructor
      · rintro ⟨hy, h_mem_134⟩
        obtain ⟨h1, h2, h3⟩ := h_loc_15676 y hy h_mem_134
        exact ⟨⟨⟨h1, h2⟩, h3⟩, h_mem_134⟩
      · rintro ⟨hy, h_mem_134⟩
        exact ⟨h_subset_14 hy, h_mem_134⟩
    rw [hS]
    have nonvanishing_on_closed_ball_of_frequently : IsClosed (K ∩ (exists_bounded_radical_certificate ∘ G + χ ∘ (exists_bounded_radical_certificate ∘ F)) ⁻¹' Set.Iic c) :=
      ContinuousOn.preimage_isClosed_of_isClosed
        (fun q hq => (hρ q (h_subset_14 hq)).continuousAt.continuousWithinAt) hK isClosed_Iic
    refine (isCompact_closedBall (0 : Space_1 m) (c + 1)).of_isClosed_subset nonvanishing_on_closed_ball_of_frequently fun y hy => ?_
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun i => ?_
    have hyc := hy.1.1.1
    have hi : ‖y i‖ ^ 2 ≤ exists_bounded_radical_certificate y :=
      Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg ‖y j‖)
        (Finset.mem_univ i)
    nlinarith [sq_nonneg (‖y i‖ - 1), norm_nonneg (y i)]


theorem quadratic_value_smul_eq_sq_mul {ι : Type} [Fintype ι] (c : ℂ) (v : ι → ℂ) : exists_bounded_radical_certificate (c • v) = ‖c‖ ^ 2 * exists_bounded_radical_certificate v := by
  simp only [exists_bounded_radical_certificate, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

theorem norm_sq_cons {m : ℕ} (a : ℂ) (q : Space_1 m) :
    exists_bounded_radical_certificate (Fin.cons a q : Space_1 (m + 1)) = ‖a‖ ^ 2 + exists_bounded_radical_certificate q := by
  simp only [exists_bounded_radical_certificate, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

def B {m : ℕ} (g : Space_1 m → ℂ) (k : ℕ) : Set (Space_1 m) :=
  {q | g q ≠ 0 ∧ exists_bounded_radical_certificate q + ‖(g q)⁻¹‖ ^ 2 < k + 1}

theorem analytic_domain_of_nonzero_locus (hL : Hyperbolic_1.matrix_analyticity_hypothesis) {m : ℕ} {g : Space_1 m → ℂ} (hg : Continuous g)
    (hgA : ∀ q, g q ≠ 0 → AnalyticAt ℂ g q) (k : ℕ) : domain_condition (B g k) := by
  set c : ℂ := Complex.ofReal (Real.sqrt ((k : ℝ) + 1))⁻¹ with hc
  set F : Space_1 m → Space_1 (m + 1) := fun q => c • (Fin.cons (g q)⁻¹ q : Space_1 (m + 1)) with hF
  have h_ne_zero_1014 : ∀ q, g q ≠ 0 → AnalyticAt ℂ F q := by
    intro q hq
    have hG : AnalyticAt ℂ (fun q => (Fin.cons (g q)⁻¹ q : Space_1 (m + 1))) q := by
      refine analyticAt_pi_iff.mpr fun i => ?_
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero]
        exact (hgA q hq).inv hq
      · simp only [Fin.cons_succ]
        exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i).analyticAt q
    exact hG.const_smul (c := c)
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have nor_101 : ‖c‖ ^ 2 = ((k : ℝ) + 1)⁻¹ := by
    rw [hc, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hk.le]
  have h_loc_4613 : B g k = {q | g q ≠ 0 ∧ exists_bounded_radical_certificate (F q) < 1} := by
    ext q
    simp only [B, Set.mem_ofPred_eq, hF, quadratic_value_smul_eq_sq_mul, norm_sq_cons, nor_101]
    refine and_congr_right fun _ => ?_
    rw [inv_mul_lt_iff₀ hk, mul_one, add_comm (exists_bounded_radical_certificate q)]
  rw [h_loc_4613]
  exact small_certificate_locus_estimate hL hg hgA h_ne_zero_1014

theorem compact_closure_subset_nonzero_locus {m : ℕ} {g : Space_1 m → ℂ} (hg : Continuous g) (k : ℕ) :
    IsCompact (closure (B g k)) ∧ closure (B g k) ⊆ {q | g q ≠ 0} := by
  set c : ℝ := (k : ℝ) + 1 with hc
  have hk : (0 : ℝ) < c := by positivity
  set K := {q : Space_1 m | exists_bounded_radical_certificate q ≤ c ∧ 1 ≤ c * ‖g q‖ ^ 2} with h_loc_10744
  have hK : IsClosed K :=
    (isClosed_le (cont_diff_radical_certificate (r := 0)).continuous continuous_const).inter
      (isClosed_le continuous_const (continuous_const.mul (hg.norm.pow 2)))
  have hBK : B g k ⊆ K := by
    intro q hq
    obtain ⟨h1, h2⟩ := hq
    have h_lt_593 : 0 < ‖g q‖ ^ 2 := by have := norm_pos_iff.mpr h1; positivity
    have h_le_4874 : ‖(g q)⁻¹‖ ^ 2 * ‖g q‖ ^ 2 = 1 := by
      rw [norm_inv, inv_pow]; exact inv_mul_cancel₀ h_lt_593.ne'
    have h_le_8294 : 0 ≤ ‖(g q)⁻¹‖ ^ 2 := by positivity
    have tan_101 := hyperbolic_bound_nonneg q
    refine ⟨by linarith, ?_⟩
    nlinarith
  have nonvanishing_on_closed_ball_of_frequently : closure (B g k) ⊆ K := closure_minimal hBK hK
  refine ⟨(isCompact_closedBall (0 : Space_1 m) (c + 1)).of_isClosed_subset isClosed_closure
    (nonvanishing_on_closed_ball_of_frequently.trans fun y hy => ?_), nonvanishing_on_closed_ball_of_frequently.trans fun q hq h => ?_⟩
  · rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun i => ?_
    have hyc := hy.1
    have hi : ‖y i‖ ^ 2 ≤ exists_bounded_radical_certificate y :=
      Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg ‖y j‖)
        (Finset.mem_univ i)
    nlinarith [sq_nonneg (‖y i‖ - 1), norm_nonneg (y i)]
  · have := hq.2
    rw [h, norm_zero] at this
    norm_num at this

end continuous_polynomial_evaluation_1

theorem continuous_polynomial_evaluation_1 : core_boundedness_1 := by
  intro exists_map_of_projective_relations n Δ
  have hg : Continuous fun ξ : Hyperbolic_1.Space_1 n => MvPolynomial.eval ξ Δ :=
    MvPolynomial.continuous_eval Δ
  have hgA : ∀ q : Hyperbolic_1.Space_1 n, MvPolynomial.eval q Δ ≠ 0 →
      AnalyticAt ℂ (fun ξ : Hyperbolic_1.Space_1 n => MvPolynomial.eval ξ Δ) q :=
    fun q _ => AnalyticOnNhd.eval_mvPolynomial Δ q (Set.mem_univ q)
  refine ⟨continuous_polynomial_evaluation_1.B (fun ξ => MvPolynomial.eval ξ Δ), ?_, ?_, fun k =>
    ⟨continuous_polynomial_evaluation_1.analytic_domain_of_nonzero_locus exists_map_of_projective_relations.mem_weight_subgroup_of_block_diagonal hg hgA k, continuous_polynomial_evaluation_1.compact_closure_subset_nonzero_locus hg k⟩⟩
  · intro a b hab q hq
    refine ⟨hq.1, lt_of_lt_of_le hq.2 ?_⟩
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    linarith
  · ext ξ
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk⟩
      exact hk.1
    · intro h
      obtain ⟨k, hk⟩ := exists_nat_gt (Hyperbolic_1.exists_bounded_radical_certificate ξ + ‖(MvPolynomial.eval ξ Δ)⁻¹‖ ^ 2)
      exact ⟨k, h, by linarith [continuous_polynomial_evaluation_1.hyperbolic_bound_nonneg ξ]⟩

end w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis

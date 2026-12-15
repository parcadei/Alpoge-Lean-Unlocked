import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open Set Filter Topology Complex ContinuousLinearMap
open scoped ContDiff

namespace w_arith.Hyperbolic_1.DifferentialIntegration.uniqueness_hypothesis.QuadraticScaling

open w_arith.Hyperbolic_1

variable {n : ℕ}

theorem hyperbolic_bound_nonneg (v : Space_1 n) : 0 ≤ exists_bounded_radical_certificate v :=
  Finset.sum_nonneg fun i _ => by positivity

theorem norm_sq_real_smul (c : ℝ) (w : Space_1 n) : exists_bounded_radical_certificate (fun j => (c : ℂ) * w j) = c ^ 2 * exists_bounded_radical_certificate w := by
  unfold exists_bounded_radical_certificate
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

theorem cont_diff_radical_certificate : ContDiff ℝ ∞ (exists_bounded_radical_certificate : Space_1 n → ℝ) := by
  unfold exists_bounded_radical_certificate
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

theorem second_form_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (v : E) :
    mem_weight_subgroup_of_block_diagonal (fun z => f z + g z) y v = mem_weight_subgroup_of_block_diagonal f y v + mem_weight_subgroup_of_block_diagonal g y v := by
  have exi_115 : fderiv ℝ (fun z => f z + g z) =ᶠ[𝓝 y] fun z => fderiv ℝ f z + fderiv ℝ g z := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with z hfz h_ne_zero_105
    exact fderiv_add (hfz.differentiableAt (by norm_num)) (h_ne_zero_105.differentiableAt (by norm_num))
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg1 : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold mem_weight_subgroup_of_block_diagonal
  have hs : fderiv ℝ (fun z => fderiv ℝ f z + fderiv ℝ g z) y = fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ g) y :=
    (hf1.hasFDerivAt.add hg1.hasFDerivAt).fderiv
  rw [exi_115.fderiv_eq, hs]
  simp only [add_apply]
  ring

theorem directional_derivative_comp_scalar {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ℝ} {χ : ℝ → ℝ}
    {y : E} {c : ℝ} (hf : DifferentiableAt ℝ f y) (hχ : HasDerivAt χ c (f y)) (v : E) :
    exists_real_invertible_intertwiner (fun z => (χ (f z) : ℂ)) y v = c * exists_real_invertible_intertwiner (fun z => (f z : ℂ)) y v := by
  have h1 : fderiv ℝ (fun z => (χ (f z) : ℂ)) y = ofRealCLM.comp (c • fderiv ℝ f y) :=
    (ofRealCLM.hasFDerivAt.comp y (hχ.comp_hasFDerivAt y hf.hasFDerivAt)).fderiv
  have h2 : fderiv ℝ (fun z => (f z : ℂ)) y = ofRealCLM.comp (fderiv ℝ f y) :=
    (ofRealCLM.hasFDerivAt.comp y hf.hasFDerivAt).fderiv
  unfold exists_real_invertible_intertwiner
  rw [h1, h2]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, ofRealCLM_apply,
    ofReal_mul]
  ring

theorem directional_derivative_norm_bound {Ω : Set (Space_1 n)} (h_mem_2487 : IsOpen Ω) {f : Space_1 n → ℂ}
    (hf : ContDiffOn ℝ ∞ f Ω) :
    ContinuousOn (fun y => exists_bounded_radical_certificate fun j => exists_real_invertible_intertwiner f y (drop_nonpos_of_zero_direction j)) Ω ∧
      ContinuousOn (fun y => exists_bounded_radical_certificate fun j => directional_derivative f y (drop_nonpos_of_zero_direction j)) Ω := by
  have hd : ContinuousOn (fderiv ℝ f) Ω := hf.continuousOn_fderiv_of_isOpen h_mem_2487 (by simp)
  have wed_100 : ∀ w : Space_1 n, ContinuousOn (fun y => fderiv ℝ f y w) Ω := fun w =>
    hd.clm_apply continuousOn_const
  unfold exists_bounded_radical_certificate exists_real_invertible_intertwiner directional_derivative
  constructor
  · exact continuousOn_finsetSum _ fun j _ =>
      ((((wed_100 _).sub (continuousOn_const.mul (wed_100 _))).div_const 2).norm).pow 2
  · exact continuousOn_finsetSum _ fun j _ =>
      ((((wed_100 _).add (continuousOn_const.mul (wed_100 _))).div_const 2).norm).pow 2

end w_arith.Hyperbolic_1.DifferentialIntegration.uniqueness_hypothesis.QuadraticScaling

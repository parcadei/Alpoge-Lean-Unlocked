module

public import P.FgAdjoinAndIsTranscendenceBasis_M46146

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace Ari_102

structure BoundedMeasurableFunction (F : ℝ → ℝ) : Prop where
  mea_102 : Measurable F
  bdd : ∃ B, ∀ x, |F x| ≤ B

structure BoundedDerivativePair (f f' : ℝ → ℝ) (L : ℝ) : Prop where
  aev_100 : ∀ x, HasDerivAt f (f' x) x
  bdd : BoundedMeasurableFunction f
  integrability_data : BoundedMeasurableFunction f'
  exists_eval_growth_lipschitz : ∀ x y, |f' x - f' y| ≤ L * |x - y|

section Test
variable {f f' F : ℝ → ℝ} {L : ℝ}

theorem BoundedMeasurableFunction.eval_weighted_homogeneous_scale (h : BoundedMeasurableFunction F) (a u : ℝ) : BoundedMeasurableFunction fun x => a * F (u * x) := by
  obtain ⟨mea_102, B, hB⟩ := h
  exact ⟨by fun_prop, |a| * B, fun x => (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hB _) (abs_nonneg a))⟩

theorem BoundedMeasurableFunction.int_101 {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} (h : BoundedMeasurableFunction F) {X V : Ω → ℝ}
    (hX : Integrable X ν) (hV : Measurable V) : Integrable (fun ω => X ω * F (V ω)) ν := by
  obtain ⟨mea_102, B, hB⟩ := h
  exact hX.mul_bdd (c := B) (mea_102.comp hV).aestronglyMeasurable (ae_of_all _ fun ω => hB _)

theorem BoundedMeasurableFunction.integrable_comp_measurable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] (h : BoundedMeasurableFunction F)
    {V : Ω → ℝ} (hV : Measurable V) : Integrable (fun ω => F (V ω)) ν := by
  simpa using h.int_101 (integrable_const 1) hV

theorem BoundedDerivativePair.nonneg_of_invariant_approximation (h : BoundedDerivativePair f f' L) : 0 ≤ L := by
  simpa using (abs_nonneg _).trans (h.exists_eval_growth_lipschitz 1 0)

theorem BoundedDerivativePair.eval_weighted_homogeneous_scale (h : BoundedDerivativePair f f' L) (u : ℝ) :
    BoundedDerivativePair (fun x => f (u * x)) (fun x => u * f' (u * x)) (u ^ 2 * L) where
  aev_100 x := mul_comm (f' (u * x)) u ▸ (h.aev_100 (u * x)).comp x (hasDerivAt_const_mul u)
  bdd := by simpa using h.bdd.eval_weighted_homogeneous_scale 1 u
  integrability_data := h.integrability_data.eval_weighted_homogeneous_scale u u
  exists_eval_growth_lipschitz x y := by
    rw [← mul_sub, abs_mul, ← sq_abs u]
    refine (mul_le_mul_of_nonneg_left (h.exists_eval_growth_lipschitz _ _) (abs_nonneg u)).trans_eq ?_
    rw [← mul_sub, abs_mul]
    ring

theorem bounded_derivative_pair_sin_cos : BoundedDerivativePair Real.sin Real.cos 1 :=
  ⟨Real.hasDerivAt_sin, ⟨by fun_prop, 1, Real.abs_sin_le_one⟩, ⟨by fun_prop, 1, Real.abs_cos_le_one⟩,
    fun x y => by simpa using Real.abs_cos_sub_cos_le x y⟩

theorem bounded_derivative_pair_cos : BoundedDerivativePair Real.cos (fun x => -Real.sin x) 1 :=
  ⟨Real.hasDerivAt_cos, ⟨by fun_prop, 1, Real.abs_cos_le_one⟩,
    ⟨by fun_prop, 1, fun x => by simpa using Real.abs_sin_le_one x⟩,
    fun x y => by simpa [neg_add_eq_sub, abs_sub_comm y x] using Real.abs_sin_sub_sin_le y x⟩

theorem BoundedDerivativePair.exists_eval_sub_eq_sum (h : BoundedDerivativePair f f' L) (v x : ℝ) : |f (v + x) - f v - x * f' v| ≤ L * x ^ 2 := by
  have aev_100 : ∀ y ∈ uIcc v (v + x), HasDerivWithinAt (fun y => f y - y * f' v) (f' y - f' v) (uIcc v (v + x)) y :=
    fun y _ => ((h.aev_100 y).sub (hasDerivAt_mul_const (f' v))).hasDerivWithinAt
  have small : ∀ y ∈ uIcc v (v + x), ‖f' y - f' v‖ ≤ L * |x| := fun y hy =>
    (h.exists_eval_growth_lipschitz y v).trans (mul_le_mul_of_nonneg_left (by simpa using abs_sub_left_of_mem_uIcc hy) h.nonneg_of_invariant_approximation)
  have := (convex_uIcc v (v + x)).norm_image_sub_le_of_norm_hasDerivWithin_le aev_100 small left_mem_uIcc right_mem_uIcc
  rw [add_sub_cancel_left, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] at this
  convert this using 2
  ring
end Test

section Sum
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {f f' : ℝ → ℝ} {L : ℝ}

theorem BoundedDerivativePair.integral_mul_shift_bound (h : BoundedDerivativePair f f' L) {X V : Ω → ℝ} (hX : HasAllAbsoluteMoments ν X) (hV : Measurable V) {c : ℝ} (hc : 0 ≤ c)
    (integral_mul_sum_sub_pow_eq_zero : ∫ ω, X ω * f (V ω) ∂ν = 0) (var : ∫ ω, X ω ^ 2 * f' (V ω) ∂ν = c * ∫ ω, f' (V ω) ∂ν) :
    |∫ ω, X ω * f (V ω + X ω) ∂ν - c * ∫ ω, f' (V ω + X ω) ∂ν| ≤ L * (∫ ω, |X ω| ^ 3 ∂ν + c * ∫ ω, |X ω| ∂ν) := by
  have hU : Measurable fun ω => V ω + X ω := hV.add hX.mea_102
  have i₁ := h.bdd.int_101 hX.integrable_comp_measurable hU
  have i₂ := h.bdd.int_101 hX.integrable_comp_measurable hV
  have i₃ := h.integrability_data.int_101 (hX.pow 2).integrable_comp_measurable hV
  have i₄ := (h.integrability_data.integrable_comp_measurable (ν := ν) hU).const_mul c
  have i₅ := (h.integrability_data.integrable_comp_measurable (ν := ν) hV).const_mul c
  have i₆ := hX.integrable_comp_measurable.abs.const_mul c
  have split : ∫ ω, X ω * f (V ω + X ω) ∂ν - c * ∫ ω, f' (V ω + X ω) ∂ν =
      ∫ ω, (X ω * f (V ω + X ω) - X ω * f (V ω) - X ω ^ 2 * f' (V ω)) + (c * f' (V ω) - c * f' (V ω + X ω)) ∂ν := by
    rw [integral_add (((i₁.sub' i₂)).sub' i₃) (i₅.sub' i₄), integral_sub (i₁.sub' i₂) i₃,
      integral_sub i₁ i₂, integral_sub i₅ i₄, integral_mul_sum_sub_pow_eq_zero, var, integral_const_mul, integral_const_mul]
    ring
  rw [split, ← integral_const_mul, ← integral_add (hX.int 3) i₆, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (((hX.int 3).add i₆).const_mul L) (ae_of_all _ fun ω => ?_)
  have taylor := mul_le_mul_of_nonneg_left (h.exists_eval_sub_eq_sum (V ω) (X ω)) (abs_nonneg (X ω))
  have exists_eval_growth_lipschitz := mul_le_mul_of_nonneg_left (h.exists_eval_growth_lipschitz (V ω) (V ω + X ω)) hc
  rw [sub_add_cancel_left, abs_neg, ← abs_of_nonneg hc, ← abs_mul, abs_of_nonneg hc, mul_sub] at exists_eval_growth_lipschitz
  rw [← abs_mul, ← sq_abs (X ω)] at taylor
  refine (norm_add_le _ _).trans ((add_le_add (le_of_eq_of_le ?_ taylor) exists_eval_growth_lipschitz).trans_eq (by ring))
  rw [Real.norm_eq_abs]
  congr 1
  ring

theorem BoundedDerivativePair.bound_of_disjoint_prime_supports (h : BoundedDerivativePair f f' L) {J : Type*} [Fintype J] {X : J → Ω → ℝ} (hX : ∀ j, HasAllAbsoluteMoments ν (X j))
    {c : J → ℝ} (hc : ∀ j, 0 ≤ c j) (integral_mul_sum_sub_pow_eq_zero : ∀ j, ∫ ω, X j ω * f (∑ i, X i ω - X j ω) ∂ν = 0)
    (var : ∀ j, ∫ ω, X j ω ^ 2 * f' (∑ i, X i ω - X j ω) ∂ν = c j * ∫ ω, f' (∑ i, X i ω - X j ω) ∂ν) :
    |∫ ω, (∑ i, X i ω) * f (∑ i, X i ω) ∂ν - (∑ j, c j) * ∫ ω, f' (∑ i, X i ω) ∂ν| ≤
      L * ∑ j, (∫ ω, |X j ω| ^ 3 ∂ν + c j * ∫ ω, |X j ω| ∂ν) := by
  have hU : HasAllAbsoluteMoments ν fun ω => ∑ i, X i ω := .pol_100 _ fun j _ => hX j
  have split : ∫ ω, (∑ i, X i ω) * f (∑ i, X i ω) ∂ν = ∑ j, ∫ ω, X j ω * f (∑ i, X i ω) ∂ν := by
    rw [← integral_finsetSum _ fun j _ => h.bdd.int_101 (hX j).integrable_comp_measurable hU.mea_102]
    simp only [Finset.sum_mul]
  rw [split, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  simpa only [sub_add_cancel] using h.integral_mul_shift_bound (hX j) (hU.fg_adjoin_and_is_transcendence_basis (hX j)).mea_102 (hc j) (integral_mul_sum_sub_pow_eq_zero j) (var j)
end Sum

section Char
open Complex
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {c : ℝ≥0}

omit [IsProbabilityMeasure μ] in
private theorem integral_mul_exp_eq_cos_sin {g : ℝ → ℝ} (hg : Integrable g μ) (s : ℝ) : ∫ x, g x * exp (s * x * I) ∂μ =
    (∫ x, g x * Real.cos (s * x) ∂μ : ℝ) + (∫ x, g x * Real.sin (s * x) ∂μ : ℝ) * I := by
  have i₁ : Integrable (fun x => ((g x * Real.cos (s * x) : ℝ) : ℂ)) μ :=
    ((bounded_derivative_pair_cos.eval_weighted_homogeneous_scale s).bdd.int_101 hg measurable_id').ofReal
  have i₂ : Integrable (fun x => ((g x * Real.sin (s * x) : ℝ) : ℂ)) μ :=
    ((bounded_derivative_pair_sin_cos.eval_weighted_homogeneous_scale s).bdd.int_101 hg measurable_id').ofReal
  rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const, ← integral_add i₁ (i₂.mul_const I)]
  congr 1
  ext x
  rw [exp_mul_I]
  simp
  ring

private theorem has_deriv_at_char_fun_of_stein (int : Integrable id μ)
    (h_arg_13220 : ∀ f f' L, BoundedDerivativePair f f' L → ∫ x, x * f x ∂μ = c * ∫ x, f' x ∂μ) (s : ℝ) :
    HasDerivAt (charFun μ) (-(c * s) * charFun μ s) s := by
  have lp : MemLp id (1 : ℕ) μ := by simpa using memLp_one_iff_integrable.2 int
  have aev_100 := ((contDiff_charFun lp).differentiable (by simp) s).hasDerivAt
  have val := iteratedDeriv_charFun (t := s) lp
  have char := integral_mul_exp_eq_cos_sin (μ := μ) (integrable_const 1) s
  have exists_eq_of_mixed_moments := integral_mul_exp_eq_cos_sin int s
  have cos := h_arg_13220 _ _ _ (bounded_derivative_pair_cos.eval_weighted_homogeneous_scale s)
  have sin := h_arg_13220 _ _ _ (bounded_derivative_pair_sin_cos.eval_weighted_homogeneous_scale s)
  simp only [iteratedDeriv_one, pow_one] at val
  simp only [ofReal_one, one_mul, ← charFun_apply_real] at char
  simp only [id] at exists_eq_of_mixed_moments
  rw [integral_const_mul, integral_neg] at cos
  rw [integral_const_mul] at sin
  rw [val, exists_eq_of_mixed_moments, cos, sin] at aev_100
  convert aev_100 using 1
  rw [char]
  push_cast
  linear_combination -(c * s * (∫ x, Real.cos (s * x) ∂μ : ℝ)) * I_mul_I

theorem eq_gaussian_of_stein_identity (int : Integrable id μ)
    (h_arg_13220 : ∀ f f' L, BoundedDerivativePair f f' L → ∫ x, x * f x ∂μ = c * ∫ x, f' x ∂μ) : μ = gaussianReal 0 c := by
  have factor : ∀ s : ℝ, HasDerivAt (fun s : ℝ => exp (c * s ^ 2 / 2)) (exp (c * s ^ 2 / 2) * (c * s)) s := fun s => by
    have := ((((hasDerivAt_pow 2 (s : ℂ)).const_mul (c : ℂ)).div_const 2).cexp).comp_ofReal
    convert this using 1
    simp
    ring
  have flat : ∀ s : ℝ, HasDerivAt (fun s : ℝ => charFun μ s * exp (c * s ^ 2 / 2)) 0 s := fun s => by
    convert (has_deriv_at_char_fun_of_stein int h_arg_13220 s).mul (factor s) using 1
    ring
  refine Measure.ext_of_charFun (funext fun s => ?_)
  have const := is_const_of_deriv_eq_zero (fun s => (flat s).differentiableAt) (fun s => (flat s).deriv) s 0
  simp only [charFun_zero, probReal_univ, ofReal_one, ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_div, exp_zero, mul_one] at const
  rw [charFun_gaussianReal, eq_inv_of_mul_eq_one_left const, ← exp_neg]
  simp
end Char

end Ari_102

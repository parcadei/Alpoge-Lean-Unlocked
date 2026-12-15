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
  obtain ⟨B, hB⟩ := h.bdd
  refine ⟨measurable_const.mul (h.mea_102.comp (measurable_id'.const_mul u)), |a| * B, fun x => ?_⟩
  rw [abs_mul]
  gcongr
  exact hB _

theorem BoundedMeasurableFunction.int_101 {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} (h : BoundedMeasurableFunction F)
    {X V : Ω → ℝ} (hX : Integrable X ν) (hV : Measurable V) :
    Integrable (fun ω => X ω * F (V ω)) ν := by
  obtain ⟨B, hB⟩ := h.bdd
  exact hX.mul_bdd (h.mea_102.comp hV).aestronglyMeasurable
    (.of_forall fun ω => by simpa using hB (V ω))

theorem BoundedMeasurableFunction.integrable_comp_measurable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    (h : BoundedMeasurableFunction F) {V : Ω → ℝ} (hV : Measurable V) : Integrable (fun ω => F (V ω)) ν := by
  simpa using h.int_101 (integrable_const (1 : ℝ)) hV

theorem BoundedDerivativePair.nonneg_of_invariant_approximation (h : BoundedDerivativePair f f' L) : 0 ≤ L := by
  simpa using (abs_nonneg _).trans (h.exists_eval_growth_lipschitz 1 0)

theorem BoundedDerivativePair.eval_weighted_homogeneous_scale (h : BoundedDerivativePair f f' L) (u : ℝ) :
    BoundedDerivativePair (fun x => f (u * x)) (fun x => u * f' (u * x)) (u ^ 2 * L) := by
  refine ⟨fun x => ?_, by simpa using h.bdd.eval_weighted_homogeneous_scale 1 u, h.integrability_data.eval_weighted_homogeneous_scale u u, fun x y => ?_⟩
  · simpa [Function.comp_def, mul_comm] using
      (h.aev_100 (u * x)).comp x ((hasDerivAt_id' x).const_mul u)
  · rw [← mul_sub, abs_mul]
    calc _ ≤ |u| * (L * |u * x - u * y|) := by gcongr; exact h.exists_eval_growth_lipschitz _ _
      _ = _ := by rw [← mul_sub, abs_mul, ← sq_abs u]; ring

theorem bounded_derivative_pair_sin_cos : BoundedDerivativePair Real.sin Real.cos 1 :=
  ⟨Real.hasDerivAt_sin, ⟨Real.continuous_sin.measurable, 1, Real.abs_sin_le_one⟩,
    ⟨Real.continuous_cos.measurable, 1, Real.abs_cos_le_one⟩,
    fun x y => by rw [one_mul]; exact Real.abs_cos_sub_cos_le x y⟩

theorem bounded_derivative_pair_cos : BoundedDerivativePair Real.cos (fun x => -Real.sin x) 1 :=
  ⟨Real.hasDerivAt_cos, ⟨Real.continuous_cos.measurable, 1, Real.abs_cos_le_one⟩,
    ⟨Real.continuous_sin.neg.measurable, 1, fun x => by rw [abs_neg]; exact Real.abs_sin_le_one x⟩,
    fun x y => by rw [one_mul, neg_sub_neg, abs_sub_comm]; exact Real.abs_sin_sub_sin_le x y⟩

theorem BoundedDerivativePair.exists_eval_sub_eq_sum (h : BoundedDerivativePair f f' L) (v x : ℝ) :
    |f (v + x) - f v - x * f' v| ≤ L * x ^ 2 := by
  have hL := h.nonneg_of_invariant_approximation
  have hd : ∀ t, HasDerivAt (fun t => f (v + t) - t * f' v) (f' (v + t) - f' v) t := fun t => by
    convert ((h.aev_100 (v + t)).comp t ((hasDerivAt_id' t).const_add v)).sub
      ((hasDerivAt_id' t).mul_const (f' v)) using 1 <;> first | rfl | simp
  have hb : ∀ t ∈ uIcc 0 x, ‖f' (v + t) - f' v‖ ≤ L * |x| := fun t ht => by
    calc _ ≤ L * |v + t - v| := h.exists_eval_growth_lipschitz _ _
      _ ≤ L * |x| := by gcongr L * ?_; simpa using abs_sub_left_of_mem_uIcc ht
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hd t).hasDerivWithinAt) hb (convex_uIcc 0 x) left_mem_uIcc right_mem_uIcc
  simpa [sub_right_comm, sq, mul_assoc] using key
end Test

section Sum
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {f f' : ℝ → ℝ} {L : ℝ}

theorem BoundedDerivativePair.integral_mul_shift_bound (h : BoundedDerivativePair f f' L) {X V : Ω → ℝ} (hX : HasAllAbsoluteMoments ν X) (hV : Measurable V)
    {c : ℝ} (hc : 0 ≤ c) (integral_mul_sum_sub_pow_eq_zero : ∫ ω, X ω * f (V ω) ∂ν = 0)
    (var : ∫ ω, X ω ^ 2 * f' (V ω) ∂ν = c * ∫ ω, f' (V ω) ∂ν) :
    |∫ ω, X ω * f (V ω + X ω) ∂ν - c * ∫ ω, f' (V ω + X ω) ∂ν| ≤
      L * (∫ ω, |X ω| ^ 3 ∂ν + c * ∫ ω, |X ω| ∂ν) := by
  have h_le_6203 : Measurable fun ω => V ω + X ω := hV.add hX.mea_102
  have ist_101 := h.bdd.int_101 hX.integrable_comp_measurable h_le_6203
  have ite_101 := h.bdd.int_101 hX.integrable_comp_measurable hV
  have e1 : ∫ ω, X ω * f (V ω + X ω) ∂ν - c * ∫ ω, f' (V ω + X ω) ∂ν =
      ∫ ω, X ω * (f (V ω + X ω) - f (V ω) - X ω * f' (V ω)) ∂ν -
        c * ∫ ω, (f' (V ω + X ω) - f' (V ω)) ∂ν := by
    simp_rw [mul_sub, ← mul_assoc, ← sq]
    rw [integral_sub ?_ (h.integrability_data.int_101 (hX.pow 2).integrable_comp_measurable hV), integral_sub ist_101 ite_101,
      integral_sub (h.integrability_data.integrable_comp_measurable h_le_6203) (h.integrability_data.integrable_comp_measurable hV), integral_mul_sum_sub_pow_eq_zero, var]
    · ring
    · exact ist_101.sub ite_101
  have evr_100 : |∫ ω, X ω * (f (V ω + X ω) - f (V ω) - X ω * f' (V ω)) ∂ν| ≤
      L * ∫ ω, |X ω| ^ 3 ∂ν := by
    rw [← Real.norm_eq_abs, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((hX.int 3).const_mul L) (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, pow_succ', sq_abs, mul_left_comm]
    gcongr
    exact h.exists_eval_sub_eq_sum _ _
  have blm_100 : |∫ ω, (f' (V ω + X ω) - f' (V ω)) ∂ν| ≤ L * ∫ ω, |X ω| ∂ν := by
    rw [← Real.norm_eq_abs, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (by simpa using (hX.int 1).const_mul L)
      (.of_forall fun ω => ?_)
    simpa using h.exists_eval_growth_lipschitz (V ω + X ω) (V ω)
  rw [e1, abs_le] at *
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left blm_100.1 hc, mul_le_mul_of_nonneg_left blm_100.2 hc]

theorem BoundedDerivativePair.bound_of_disjoint_prime_supports (h : BoundedDerivativePair f f' L) {J : Type*} [Fintype J] {X : J → Ω → ℝ}
    (hX : ∀ j, HasAllAbsoluteMoments ν (X j)) {c : J → ℝ} (hc : ∀ j, 0 ≤ c j)
    (integral_mul_sum_sub_pow_eq_zero : ∀ j, ∫ ω, X j ω * f (∑ i, X i ω - X j ω) ∂ν = 0)
    (var : ∀ j, ∫ ω, X j ω ^ 2 * f' (∑ i, X i ω - X j ω) ∂ν =
      c j * ∫ ω, f' (∑ i, X i ω - X j ω) ∂ν) :
    |∫ ω, (∑ i, X i ω) * f (∑ i, X i ω) ∂ν - (∑ j, c j) * ∫ ω, f' (∑ i, X i ω) ∂ν| ≤
      L * ∑ j, (∫ ω, |X j ω| ^ 3 ∂ν + c j * ∫ ω, |X j ω| ∂ν) := by
  have hS : Measurable fun ω => ∑ i, X i ω := Finset.measurable_sum _ fun i _ => (hX i).mea_102
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ fun j _ => h.bdd.int_101 (hX j).integrable_comp_measurable hS,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have h_loc_652 : Measurable fun ω => ∑ i, X i ω - X j ω := hS.sub (hX j).mea_102
  simpa only [sub_add_cancel] using h.integral_mul_shift_bound (hX j) h_loc_652 (hc j) (integral_mul_sum_sub_pow_eq_zero j) (var j)
end Sum

section Char
open Complex
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {c : ℝ≥0}

omit [IsProbabilityMeasure μ] in
private theorem integral_mul_exp_eq_cos_sin {g : ℝ → ℝ} (hg : Integrable g μ) (s : ℝ) :
    ∫ x, g x * exp (s * x * I) ∂μ =
      (∫ x, g x * Real.cos (s * x) ∂μ : ℝ) + (∫ x, g x * Real.sin (s * x) ∂μ : ℝ) * I := by
  rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const,
    ← integral_add ?_ ?_]
  · congr 1 with x
    push_cast
    rw [exp_mul_I]
    ring
  · exact (bounded_derivative_pair_sin_cos.integrability_data.int_101 hg (measurable_id'.const_mul s)).ofReal
  · exact (bounded_derivative_pair_sin_cos.bdd.int_101 hg (measurable_id'.const_mul s)).ofReal.mul_const I

private theorem has_deriv_at_char_fun_of_stein (int : Integrable id μ)
    (h_arg_13220 : ∀ f f' L, BoundedDerivativePair f f' L → ∫ x, x * f x ∂μ = c * ∫ x, f' x ∂μ) (s : ℝ) :
    HasDerivAt (charFun μ) (-(c * s) * charFun μ s) s := by
  have hnorm : ∀ t x : ℝ, ‖exp (t * x * I)‖ = 1 := fun t x => by
    rw [← ofReal_mul, norm_exp_ofReal_mul_I]
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := s)
    (F := fun t x : ℝ => exp (t * x * I)) (F' := fun t x : ℝ => exp (t * x * I) * (1 * x * I))
    (bound := fun x => |x|) Filter.univ_mem (.of_forall fun t => by fun_prop)
    (.of_bound (by fun_prop) 1 (.of_forall fun x => (hnorm s x).le)) (by fun_prop)
    (.of_forall fun x t _ => by simp [hnorm]) int.abs (.of_forall fun x t _ =>
      (((hasDerivAt_id' (t : ℂ)).mul_const (x : ℂ)).mul_const I).cexp.comp_ofReal)).2
  simp only [← charFun_apply_real] at hd
  refine hd.congr_deriv ?_
  have h_mem_2166 := h_arg_13220 _ _ _ (bounded_derivative_pair_sin_cos.eval_weighted_homogeneous_scale s)
  have hcos := h_arg_13220 _ _ _ (bounded_derivative_pair_cos.eval_weighted_homogeneous_scale s)
  simp only [mul_neg, integral_neg, integral_const_mul] at h_mem_2166 hcos
  simp_rw [one_mul, ← mul_assoc, integral_mul_const, mul_comm (exp _)]
  have h0 := integral_mul_exp_eq_cos_sin (μ := μ) int s
  have h1 := integral_mul_exp_eq_cos_sin (μ := μ) (integrable_const (1 : ℝ)) s
  simp only [id, ofReal_one, one_mul] at h0 h1
  rw [h0, charFun_apply_real, h1, h_mem_2166, hcos]
  push_cast
  ring_nf
  rw [I_sq]
  ring

theorem eq_gaussian_of_stein_identity (int : Integrable id μ)
    (h_arg_13220 : ∀ f f' L, BoundedDerivativePair f f' L → ∫ x, x * f x ∂μ = c * ∫ x, f' x ∂μ) :
    μ = gaussianReal 0 c := by
  refine Measure.ext_of_charFun (funext fun s => ?_)
  rw [charFun_gaussianReal]
  have hψ : ∀ t : ℝ, HasDerivAt (fun t : ℝ => charFun μ t * exp (((c : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2))
      0 t := fun t => by
    convert (has_deriv_at_char_fun_of_stein int h_arg_13220 t).mul
      (((hasDerivAt_pow 2 (t : ℂ)).const_mul ((c : ℝ) : ℂ)).div_const 2).cexp.comp_ofReal using 1
    push_cast
    ring
  have hk := is_const_of_deriv_eq_zero (fun t => (hψ t).differentiableAt) (fun t => (hψ t).deriv)
    s 0
  simp at hk
  rw [eq_inv_of_mul_eq_one_left hk, ← exp_neg]
  congr 1
  push_cast
  ring
end Char

end Ari_102

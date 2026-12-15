import Mathlib
import P.PolynomialExpressionBoundMapOfMonomial_M10695
import P.ComplexCrossRatio_M58674

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ContinuousDifferentiability_1.K.ContinuousDifferentials

open Metric Set Module ContinuousDerivative_3 ContinuousDifferential_2 DifferentialContinuity_1 DifferentiableMaps_1

theorem has_deriv_at_cross_ratio (t : ℝ) : complex_cross_ratio t ^ 2 < 1 ∧ t = complex_cross_ratio t * (1 - complex_cross_ratio t * complex_cross_ratio t)⁻¹ ∧
    HasDerivAt complex_cross_ratio ((1 - complex_cross_ratio t * complex_cross_ratio t) * (1 - complex_cross_ratio t * complex_cross_ratio t) * (1 + complex_cross_ratio t * complex_cross_ratio t)⁻¹) t := by
  have h0 : 0 < 1 + 4 * t ^ 2 := by positivity
  have hs := Real.sqrt_pos.2 h0
  have hss := Real.mul_self_sqrt h0.le
  have hd : HasDerivAt (fun t : ℝ => 1 + 4 * t ^ 2) (8 * t) t :=
    (((hasDerivAt_pow 2 t).const_mul 4).const_add 1).congr_deriv (by simp; ring)
  have has_deriv_at_radial_eval := ((hasDerivAt_id t).const_mul 2).div ((hd.sqrt h0.ne').const_add 1) (by positivity)
  unfold complex_cross_ratio
  refine ⟨?_, ?_, has_deriv_at_radial_eval.congr_deriv ?_⟩ <;> generalize Real.sqrt (1 + 4 * t ^ 2) = s at *
  all_goals
    have e1 : 2 * t / (1 + s) * (2 * t / (1 + s)) = (s - 1) / (s + 1) := by
      rw [add_comm 1 s]; field_simp; linear_combination (-1 : ℝ) * hss
  · rw [sq, e1, div_lt_one (by positivity)]; linarith
  · rw [e1, show 1 - (s - 1) / (s + 1) = 2 / (s + 1) by field_simp; ring]; field_simp; ring
  · rw [e1, show 1 - (s - 1) / (s + 1) = 2 / (s + 1) by field_simp; ring,
      show 1 + (s - 1) / (s + 1) = 2 * s / (s + 1) by field_simp; ring, add_comm 1 s]
    simp only [id]
    field_simp
    linear_combination (2 : ℝ) * hss

theorem has_deriv_at_weight (u : ℝ) : 0 < sign_order_of_weights_3 u ∧ u = sign_order_of_weights_3 u + (-1) * (sign_order_of_weights_3 u)⁻¹ ∧
    HasDerivAt sign_order_of_weights_3 (sign_order_of_weights_3 u * sign_order_of_weights_3 u * (1 + sign_order_of_weights_3 u * sign_order_of_weights_3 u)⁻¹) u := by
  have h0 : 0 < u ^ 2 + 4 := by positivity
  have hs := Real.sqrt_pos.2 h0
  have hss := Real.mul_self_sqrt h0.le
  have hd : HasDerivAt (fun t : ℝ => t ^ 2 + 4) (2 * u) u :=
    ((hasDerivAt_pow 2 u).add_const 4).congr_deriv (by simp)
  have has_deriv_at_radial_eval := ((hasDerivAt_id u).add (hd.sqrt h0.ne')).div_const 2
  unfold sign_order_of_weights_3
  refine ⟨?_, ?_, has_deriv_at_radial_eval.congr_deriv ?_⟩ <;> generalize Real.sqrt (u ^ 2 + 4) = s at *
  all_goals have hp : 0 < u + s := by nlinarith
  · positivity
  · field_simp; linear_combination (-1 : ℝ) * hss
  · rw [show 1 + (u + s) / 2 * ((u + s) / 2) = s * ((u + s) / 2) by linear_combination (-1 / 4 : ℝ) * hss]
    field_simp
    ring

theorem complex_phase_re (t u : ℝ) : (complex_phase_1 t u).re = complex_cross_ratio t := by simp [complex_phase_1]
theorem complex_phase_im (t u : ℝ) : (complex_phase_1 t u).im = 3 / 4 + sign_order_of_weights_3 u := by simp [complex_phase_1]

theorem complex_phase_bounds (t u : ℝ) : |(complex_phase_1 t u).re| < 1 ∧ 3 / 4 < (complex_phase_1 t u).im := by
  rw [complex_phase_re, complex_phase_im]
  exact ⟨(sq_lt_one_iff_abs_lt_one _).1 (has_deriv_at_cross_ratio t).1, by linarith [(has_deriv_at_weight u).1]⟩

theorem cont_diff_complex_phase (k : ℕ) : ContDiff ℝ k (fun p : ℝ × ℝ => complex_phase_1 p.1 p.2) := by
  have h1 : ContDiff ℝ k complex_cross_ratio := by
    unfold complex_cross_ratio
    exact ContDiff.div (by fun_prop) (contDiff_const.add (ContDiff.sqrt (by fun_prop)
      fun t => by positivity)) fun t => by positivity
  have h2 : ContDiff ℝ k sign_order_of_weights_3 := by
    unfold sign_order_of_weights_3
    exact (contDiff_id.add (ContDiff.sqrt (by fun_prop) fun t => by positivity)).div_const 2
  unfold complex_phase_1
  exact (Complex.ofRealCLM.contDiff.comp (h1.comp contDiff_fst)).add
    ((contDiff_const.add (Complex.ofRealCLM.contDiff.comp (h2.comp contDiff_snd))).mul contDiff_const)

theorem range_complex_phase : range (fun p : ℝ × ℝ => complex_phase_1 p.1 p.2) = {z | |z.re| < 1 ∧ 3 / 4 < z.im} := by
  ext z
  refine ⟨by rintro ⟨p, rfl⟩; exact complex_phase_bounds _ _, fun ⟨h1, h2⟩ => ?_⟩
  have hx : 0 < 1 - z.re ^ 2 := by linarith [(sq_lt_one_iff_abs_lt_one _).2 h1]
  have hy : 0 < z.im - 3 / 4 := by linarith
  refine ⟨(z.re / (1 - z.re ^ 2), (z.im - 3 / 4) - 1 / (z.im - 3 / 4)), Complex.ext ?_ ?_⟩
  · show (complex_phase_1 _ _).re = _
    rw [complex_phase_re, complex_cross_ratio, show 1 + 4 * (z.re / (1 - z.re ^ 2)) ^ 2 = ((1 + z.re ^ 2) / (1 - z.re ^ 2)) ^ 2 by
      field_simp; ring, Real.sqrt_sq (by positivity),
      show 1 + (1 + z.re ^ 2) / (1 - z.re ^ 2) = 2 / (1 - z.re ^ 2) by field_simp; ring]
    field_simp
  · show (complex_phase_1 _ _).im = _
    rw [complex_phase_im, sign_order_of_weights_3]
    generalize hY : z.im - 3 / 4 = Y at hy
    rw [show (Y - 1 / Y) ^ 2 + 4 = (Y + 1 / Y) ^ 2 by field_simp; ring, Real.sqrt_sq (by positivity)]
    linarith

noncomputable def ComplexMatrixIdentities : List (ℂ → ℂ) := [id, component_mul_projection_apply, complex_auxiliary_function_1, projection_relations_vanish, fun z => (bounded_relation_complexity_of_projection z)⁻¹]
noncomputable def ad_action_eq_commutator (z : ℂ) : ℝ := (1 + z.re * z.re)⁻¹
noncomputable def adjoint_intertwining (z : ℂ) : ℝ := (1 + (z.im - 3 / 4) * (z.im - 3 / 4))⁻¹
noncomputable def growth_subalgebra : List (ℂ → ℝ) :=
  ad_action_eq_commutator :: adjoint_intertwining :: (ComplexMatrixIdentities.map (fun f z => (f z).re) ++ ComplexMatrixIdentities.map (fun f z => (f z).im))

theorem mem_growth_subalgebra_iff {h : ℂ → ℝ} : h ∈ growth_subalgebra ↔ h = ad_action_eq_commutator ∨ h = adjoint_intertwining ∨ (∃ f ∈ ComplexMatrixIdentities, (fun z => (f z).re) = h) ∨
    ∃ f ∈ ComplexMatrixIdentities, (fun z => (f z).im) = h := by
  simp only [growth_subalgebra, List.mem_cons, List.mem_append, List.mem_map]

theorem auxiliary_function_cases {f : ℂ → ℂ} : f ∈ ComplexMatrixIdentities ↔ f = id ∨ f = component_mul_projection_apply ∨ f = complex_auxiliary_function_1 ∨ f = projection_relations_vanish ∨ f = fun z => (bounded_relation_complexity_of_projection z)⁻¹ := by
  simp only [ComplexMatrixIdentities, List.mem_cons, List.not_mem_nil, or_false]

theorem is_open_matrix_compatibility : IsOpen EllipticFunctionArithmetic.matrix_point_compatibility := isOpen_lt continuous_const Complex.continuous_im

theorem fderiv_inv_apply_1 (eventually_eq_of_equal_invariants : complex_block_matrix) {z : ℂ} (hz : z ∈ EllipticFunctionArithmetic.matrix_point_compatibility) :
    HasDerivAt (fun z => (bounded_relation_complexity_of_projection z)⁻¹) (-complex_normalization_constant * (component_mul_projection_apply z * (bounded_relation_complexity_of_projection z)⁻¹)) z := by
  obtain ⟨a1, a2, -, -, a3, -⟩ := eventually_eq_of_equal_invariants.1 z hz
  refine (((a3.fun_pow 6).fun_inv (pow_ne_zero _ a1)).congr_deriv ?_).congr_of_eventuallyEq
    (Filter.mem_of_superset (is_open_matrix_compatibility.mem_nhds hz) fun w hw => ?_)
  · rw [← a2, commute_or_bounded_common_multiple]; push_cast; field_simp
  · show (bounded_relation_complexity_of_projection w)⁻¹ = (complex_transform w ^ 6)⁻¹
    rw [(eventually_eq_of_equal_invariants.1 w hw).2.1]

theorem cont_diff_on_matrix_domain (eventually_eq_of_equal_invariants : complex_block_matrix) {f : ℂ → ℂ} (hf : f ∈ ComplexMatrixIdentities) (k : ℕ) : ContDiffOn ℝ k f EllipticFunctionArithmetic.matrix_point_compatibility := by
  have : DifferentiableOn ℂ f EllipticFunctionArithmetic.matrix_point_compatibility := fun z hz => by
    obtain ⟨-, -, -, -, -, -, -, -, a1, a2, a3⟩ := eventually_eq_of_equal_invariants.1 z hz
    rcases auxiliary_function_cases.1 hf with rfl | rfl | rfl | rfl | rfl
    exacts [differentiableWithinAt_id, a1.differentiableAt.differentiableWithinAt,
      a2.differentiableAt.differentiableWithinAt, a3.differentiableAt.differentiableWithinAt,
      (fderiv_inv_apply_1 eventually_eq_of_equal_invariants hz).differentiableAt.differentiableWithinAt]
  exact (this.contDiffOn is_open_matrix_compatibility).restrict_scalars ℝ

theorem cont_diff_on_growth_algebra (eventually_eq_of_equal_invariants : complex_block_matrix) {h : ℂ → ℝ} (hh : h ∈ growth_subalgebra) (k : ℕ) : ContDiffOn ℝ k h EllipticFunctionArithmetic.matrix_point_compatibility := by
  have c1 : ContDiff ℝ k (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  have c2 : ContDiff ℝ k (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  rcases mem_growth_subalgebra_iff.1 hh with rfl | rfl | ⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩
  · exact ((contDiff_const.add (c1.mul c1)).inv fun z => by
      have := mul_self_nonneg z.re; positivity).contDiffOn
  · exact ((contDiff_const.add ((c2.sub contDiff_const).mul (c2.sub contDiff_const))).inv fun z => by
      have := mul_self_nonneg (z.im - 3 / 4); positivity).contDiffOn
  · exact c1.comp_contDiffOn (cont_diff_on_matrix_domain eventually_eq_of_equal_invariants hf k)
  · exact c2.comp_contDiffOn (cont_diff_on_matrix_domain eventually_eq_of_equal_invariants hf k)

def ad_on_lower_blocks : ScaledLaurentMonomialData ℂ := ⟨EllipticFunctionArithmetic.matrix_point_compatibility, {h | h ∈ growth_subalgebra}⟩

theorem differential_order_one {f : ℂ → ℂ} (hf : f ∈ ComplexMatrixIdentities) : differential_order_condition_1 ad_on_lower_blocks 1 f :=
  (complex_degree_bound_iff _ _).2 ⟨.gen (mem_growth_subalgebra_iff.2 (Or.inr (Or.inr (Or.inl ⟨f, hf, rfl⟩)))),
    .gen (mem_growth_subalgebra_iff.2 (Or.inr (Or.inr (Or.inr ⟨f, hf, rfl⟩))))⟩

theorem coeff_mul_sub_extremes_mem {d e : ℕ} {f g : ℂ → ℂ} (hf : differential_order_condition_1 ad_on_lower_blocks d f) (hg : differential_order_condition_1 ad_on_lower_blocks e g) :
    differential_order_condition_1 ad_on_lower_blocks (d + e) (fun z => f z * g z) := (coordinate_field_property ℂ ad_on_lower_blocks).2.2.2.2.2.2 d e f g hf hg

theorem adjoint_intertwining_2 {f g h : ℂ → ℂ} (hf : differential_order_condition_1 ad_on_lower_blocks 2 f) (hg : differential_order_condition_1 ad_on_lower_blocks 2 g) (a b : ℂ)
    (e : ∀ z ∈ EllipticFunctionArithmetic.matrix_point_compatibility, h z = a * f z + b * g z) : differential_order_condition_1 ad_on_lower_blocks 3 h := fun l =>
  .congr (fun z hz => by rw [e z hz, map_add]) (.mono (by omega)
    (.add (coeff_mul_sub_extremes_mem (d := 0) (f := fun _ => a) (fun _ => .const _) hf l)
      (coeff_mul_sub_extremes_mem (d := 0) (f := fun _ => b) (fun _ => .const _) hg l)))

theorem differential_order_directional (eventually_eq_of_equal_invariants : complex_block_matrix) {f : ℂ → ℂ} (hf : f ∈ ComplexMatrixIdentities) (e : ℂ) : differential_order_condition_1 ad_on_lower_blocks 3 (fun z => fderiv ℝ f z e) := by
  have fd : ∀ {f : ℂ → ℂ} {w z : ℂ}, HasDerivAt f w z → fderiv ℝ f z e = e * w := fun h => by
    rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]; simp
  have P := differential_order_one (auxiliary_function_cases.2 (Or.inr (Or.inl rfl)))
  have Q := differential_order_one (auxiliary_function_cases.2 (Or.inr (Or.inr (Or.inl rfl))))
  have R := differential_order_one (auxiliary_function_cases.2 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have I := differential_order_one (auxiliary_function_cases.2 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  rcases auxiliary_function_cases.1 hf with rfl | rfl | rfl | rfl | rfl
  · exact fun l => .congr (fun z _ => congrArg l (DFunLike.congr_fun fderiv_id e)) (.mono (Nat.zero_le _) (.const (l e)))
  · exact adjoint_intertwining_2 (coeff_mul_sub_extremes_mem P P) (differential_order_mono_1 Q (by omega)) (e * complex_normalization_constant / 12) (-(e * complex_normalization_constant / 12)) fun z hz => by
      rw [fd (eventually_eq_of_equal_invariants.1 z hz).2.2.2.2.2.2.2.2.1]; ring
  · exact adjoint_intertwining_2 (coeff_mul_sub_extremes_mem P Q) (differential_order_mono_1 R (by omega)) (e * complex_normalization_constant / 3) (-(e * complex_normalization_constant / 3)) fun z hz => by
      rw [fd (eventually_eq_of_equal_invariants.1 z hz).2.2.2.2.2.2.2.2.2.1]; ring
  · exact adjoint_intertwining_2 (coeff_mul_sub_extremes_mem P R) (coeff_mul_sub_extremes_mem Q Q) (e * complex_normalization_constant / 2) (-(e * complex_normalization_constant / 2)) fun z hz => by
      rw [fd (eventually_eq_of_equal_invariants.1 z hz).2.2.2.2.2.2.2.2.2.2]; ring
  · exact adjoint_intertwining_2 (coeff_mul_sub_extremes_mem P I) (coeff_mul_sub_extremes_mem P I) (-(e * complex_normalization_constant)) 0 fun z hz => by rw [fd (fderiv_inv_apply_1 eventually_eq_of_equal_invariants hz)]; ring

theorem pre : GeneratedDegreeBound ad_on_lower_blocks 1 (fun z => z.re) := ((complex_degree_bound_iff _ _).1 (differential_order_one (auxiliary_function_cases.2 (Or.inl rfl)))).1
theorem generated_degree_im_sub : GeneratedDegreeBound ad_on_lower_blocks 1 (fun z => z.im - 3 / 4) := .congr (fun z _ => sub_eq_add_neg _ _)
  (.add ((complex_degree_bound_iff _ _).1 (differential_order_one (auxiliary_function_cases.2 (Or.inl rfl)))).2 (.mono (by omega) (.const (-(3 / 4)))))
theorem normalized_coordinate_ratio_succ : GeneratedDegreeBound ad_on_lower_blocks 1 ad_action_eq_commutator := .gen (mem_growth_subalgebra_iff.2 (Or.inl rfl))
theorem generated_degree_bound_one : GeneratedDegreeBound ad_on_lower_blocks 1 adjoint_intertwining := .gen (mem_growth_subalgebra_iff.2 (Or.inr (Or.inl rfl)))

theorem generated_degree_bound_fderiv (eventually_eq_of_equal_invariants : complex_block_matrix) {h : ℂ → ℝ} (hh : h ∈ growth_subalgebra) (e : ℂ) : GeneratedDegreeBound ad_on_lower_blocks 3 (fun z => fderiv ℝ h z e) := by
  have key : ∀ (a : ℂ → ℝ) (l : ℂ →L[ℝ] ℝ) (z : ℂ), HasFDerivAt a l z →
      fderiv ℝ (fun z => (1 + a z * a z)⁻¹) z e =
        (-2 * l e) * (a z * (1 + a z * a z)⁻¹ * (1 + a z * a z)⁻¹) := by
    intro a l z ha
    have eva_108 : 1 + a z * a z ≠ 0 := by have := mul_self_nonneg (a z); positivity
    have := ((hasDerivAt_inv eva_108).comp_hasFDerivAt z ((ha.fun_mul ha).const_add 1)).fderiv
    show fderiv ℝ ((fun y => y⁻¹) ∘ fun z => 1 + a z * a z) z e = _
    rw [this]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul, sq, mul_inv]
    ring
  have hl : ∀ f ∈ ComplexMatrixIdentities, ∀ l : ℂ →L[ℝ] ℝ, GeneratedDegreeBound ad_on_lower_blocks 3 fun z => fderiv ℝ (fun z => l (f z)) z e :=
    fun f hf l => .congr (fun z hz => DFunLike.congr_fun (l.hasFDerivAt.comp z
      (((cont_diff_on_matrix_domain eventually_eq_of_equal_invariants hf 1).differentiableOn (by simp)).differentiableAt
        (is_open_matrix_compatibility.mem_nhds hz)).hasFDerivAt).fderiv _) (differential_order_directional eventually_eq_of_equal_invariants hf e l)
  rcases mem_growth_subalgebra_iff.1 hh with rfl | rfl | ⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩
  · exact .congr (fun z _ => key _ _ z Complex.reCLM.hasFDerivAt) (generated_degree_const_mul (.mul (.mul pre normalized_coordinate_ratio_succ) normalized_coordinate_ratio_succ) _)
  · exact .congr (fun z _ => key _ _ z (Complex.imCLM.hasFDerivAt.sub_const (3 / 4)))
      (generated_degree_const_mul (.mul (.mul generated_degree_im_sub generated_degree_bound_one) generated_degree_bound_one) _)
  · exact hl f hf Complex.reCLM
  · exact hl f hf Complex.imCLM

theorem lower_block_differential_order (eventually_eq_of_equal_invariants : complex_block_matrix) : differential_order_condition_1 ad_on_lower_blocks 4 EllipticFunctionArithmetic.complex_differential_factor := by
  have Q := differential_order_one (auxiliary_function_cases.2 (Or.inr (Or.inr (Or.inl rfl))))
  have I := differential_order_one (auxiliary_function_cases.2 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  refine fun l => .congr (fun z hz => congrArg l ?_) (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem Q Q) Q) I l)
  obtain ⟨a1, a2, -, le_one_sub_inv_mul, -⟩ := eventually_eq_of_equal_invariants.1 z hz
  rw [le_one_sub_inv_mul, ← a2, prod_ratio_le_of_pointwise_le]; field_simp

end ContinuousDifferentiability_1.K.ContinuousDifferentials

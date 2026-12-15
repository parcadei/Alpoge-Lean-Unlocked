import Mathlib
import P.RationalCoefficientBound_M17385
import P.DirectionalDerivativeComp_M95539
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms

theorem eventually_matrix_analytic {m n : Type} [Fintype m] [Fintype n] {f : ℂ → Matrix m n ℝ} {u : ℂ} (h : matrix_analytic_on ℝ f {u}) :
    ∀ᶠ z in 𝓝 u, matrix_analytic_on ℝ f {z} := by
  have : ∀ᶠ z in 𝓝 u, ∀ i j, AnalyticAt ℝ (fun x => f x i j) z :=
    eventually_all.2 fun i => eventually_all.2 fun j => (h i j u rfl).eventually_analyticAt
  filter_upwards [this] with z hz i j x hx
  exact hx ▸ hz i j

theorem directional_derivative_add {m n : Type} {f f' : ℂ → Matrix m n ℝ} {u : ℂ} (h : matrix_analytic_on ℝ f {u}) (h' : matrix_analytic_on ℝ f' {u}) :
    matrix_analytic_on ℝ (fun z => f z + f' z) {u} ∧ ∀ w, matrix_directional_derivative ℝ (fun z => f z + f' z) u w = matrix_directional_derivative ℝ f u w + matrix_directional_derivative ℝ f' u w := by
  refine ⟨fun i j => (h i j).add (h' i j), fun w => ?_⟩
  ext i j
  simp only [matrix_directional_derivative, of_apply, Matrix.add_apply]
  rw [fderiv_fun_add (h i j u rfl).differentiableAt (h' i j u rfl).differentiableAt]
  rfl

theorem analytic_trace_product_and_derivative (u1 : dedekind_valuation_condition_1) {p r : Type} [Fintype p] [Fintype r] {a b : ℂ → Matrix p r ℝ} {u : ℂ} (ha : matrix_analytic_on ℝ a {u})
    (hb : matrix_analytic_on ℝ b {u}) : AnalyticAt ℝ (fun z => ((a z)ᵀ * b z).trace) u ∧ ∀ w,
      fderiv ℝ (fun z => ((a z)ᵀ * b z).trace) u w = ((matrix_directional_derivative ℝ a u w)ᵀ * b u).trace + ((a u)ᵀ * matrix_directional_derivative ℝ b u w).trace := by
  obtain ⟨h1, h2⟩ := (u1 ℝ ℂ {u}).1 _ _ _ (fun z => (a z)ᵀ) b (fun i j => ha j i) hb
  refine ⟨analytic_linear_map_matrix (traceLinearMap r ℝ ℝ) fun i j => h1 i j u rfl, fun w => ?_⟩
  refine (fderiv_matrix_linear_form (traceLinearMap r ℝ ℝ) (fun i j => (h1 i j u rfl).differentiableAt) w).trans ?_
  rw [h2 u rfl, map_add]
  rfl

theorem iterated_directional_derivative_sum_eq_zero (u1 : dedekind_valuation_condition_1) {m n : Type} {f : ℂ → Matrix m n ℝ} {u : ℂ} (h : matrix_analytic_on ℝ f {u}) :
    matrix_directional_derivative ℝ (fun z => matrix_directional_derivative ℝ f z (I * 1)) u 1 + matrix_directional_derivative ℝ (fun z => matrix_directional_derivative ℝ f z (I * I)) u I = 0 := by
  have h1 := fun v v' => ((u1 ℝ ℂ {u}).2.1 _ _ f h v).2 u rfl v'
  rw [h1 (I * I), mul_one, I_mul_I]
  ext i j
  simp [matrix_directional_derivative]

theorem sqrt_second_directional_derivative {ψ : ℂ → ℝ} {u : ℂ} (hψ : AnalyticAt ℝ ψ u) (h0 : 0 ≤ ψ u) (w : ℂ) :
    fderiv ℝ (fun z => fderiv ℝ (fun x => √(1 + ψ x)) z w) u w =
      (2 * (1 + ψ u) * fderiv ℝ (fun z => fderiv ℝ ψ z w) u w - fderiv ℝ ψ u w ^ 2) / (4 * √(1 + ψ u) ^ 3) := by
  have h1 : 0 < 1 + ψ u := by linarith
  have h2 : (fun z => fderiv ℝ (fun x => √(1 + ψ x)) z w) =ᶠ[𝓝 u] fun z => (2 * √(1 + ψ z))⁻¹ * fderiv ℝ ψ z w := by
    filter_upwards [hψ.eventually_analyticAt,
      (continuousAt_const.add hψ.continuousAt).eventually (lt_mem_nhds h1)] with z hz hz'
    rw [((hz.differentiableAt.hasFDerivAt.const_add 1).sqrt (ne_of_gt hz')).fderiv]
    simp
  have hs := Real.sqrt_pos.2 h1
  have h3 := (((Real.hasDerivAt_sqrt h1.ne').const_mul 2).fun_inv (by positivity)).comp_hasFDerivAt
    (f := fun z => 1 + ψ z) u (hψ.differentiableAt.hasFDerivAt.const_add 1)
  have h4 : DifferentiableAt ℝ (fun z => fderiv ℝ ψ z w) u :=
    hψ.fderiv.differentiableAt.clm_apply (differentiableAt_const w)
  rw [h2.fderiv_eq]
  refine (congrArg (fun L => L w) (h3.fun_mul h4.hasFDerivAt).fderiv).trans ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Function.comp]
  have h5 := Real.sq_sqrt h1.le
  generalize √(1 + ψ u) = s at *
  rw [← h5]
  field_simp
  ring

theorem trace_transpose_mul_swap {p r : Type} [Fintype p] [Fintype r] {M : Matrix p p ℝ} (h : Mᵀ = M) (a b : Matrix p r ℝ) :
    (aᵀ * (M * b)).trace = (bᵀ * (M * a)).trace := by
  rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, h, Matrix.mul_assoc]

theorem trace_quadratic_nonneg_and_eq_zero {p r : Type} [Fintype p] [Fintype r] {M : Matrix p p ℝ} (h : M.PosDef) (a : Matrix p r ℝ) :
    0 ≤ (aᵀ * (M * a)).trace ∧ ((aᵀ * (M * a)).trace = 0 → a = 0) := by
  have h1 : ∀ j, 0 ≤ (aᵀ * (M * a)) j j := fun j => h.posSemidef.dotProduct_mulVec_nonneg (aᵀ j)
  refine ⟨Finset.sum_nonneg fun j _ => h1 j, fun h0 => ?_⟩
  ext i j
  by_contra eva_108
  exact (h.dotProduct_mulVec_pos (x := aᵀ j) fun e => eva_108 (congrFun e i)).ne'
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => h1 j).1 h0 j (Finset.mem_univ j))

theorem trace_cauchy_schwarz {p r : Type} [Fintype p] [Fintype r] {M : Matrix p p ℝ} (h : M.PosDef) (a b : Matrix p r ℝ) :
    (aᵀ * (M * b)).trace ^ 2 ≤ (aᵀ * (M * a)).trace * (bᵀ * (M * b)).trace := by
  have := discrim_le_zero (a := (bᵀ * (M * b)).trace) (b := 2 * (aᵀ * (M * b)).trace) (c := (aᵀ * (M * a)).trace)
    fun t => by
      have h1 := (trace_quadratic_nonneg_and_eq_zero h (a + t • b)).1
      simp only [transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        trace_add, trace_smul, smul_eq_mul, trace_transpose_mul_swap (M := M) h.1.eq b a] at h1
      linarith
  rw [discrim] at this
  linarith

theorem analytic_differential_result : trace_sqrt_derivative_criterion := by
  intro u1 p r _ _ _ H K y q u0 hH hK hy hq exi_115
  simp only [Matrix.mul_assoc]
  set ψ : ℂ → ℝ := fun u => ((y u)ᵀ * (H u * y u)).trace with hψ
  have mul := fun u => (u1 ℝ ℂ {u}).1
  obtain ⟨hP, hD⟩ := exi_115.self_of_nhds
  have d1 : ∀ w, ∀ᶠ u in 𝓝 u0, fderiv ℝ ψ u w =
      ((y u)ᵀ * (matrix_directional_derivative ℝ q u (I * w) + matrix_directional_derivative ℝ q u (I * w) + H u * (matrix_directional_derivative ℝ K u (I * w) * y u))).trace := fun w => by
    filter_upwards [exi_115, eventually_matrix_analytic hH, eventually_matrix_analytic hy] with u h1 h2 h3
    obtain ⟨h4, h5⟩ := mul u _ _ _ H y h2 h3
    rw [(analytic_trace_product_and_derivative u1 h3 h4).2, h5 u rfl, trace_transpose_mul_swap (M := H u) h1.1.1.eq, (h1.2 w).1, (h1.2 w).2]
    simp only [Matrix.mul_add, trace_add, Matrix.mul_assoc]
    ring
  have hsym : ∀ w, (H u0 * matrix_directional_derivative ℝ K u0 (I * w))ᵀ = H u0 * matrix_directional_derivative ℝ K u0 (I * w) := fun w => by
    rw [← (hD w).1]
    exact directional_derivative_congr_2 (f := fun z => (H z)ᵀ) (exi_115.mono fun z hz => hz.1.1.eq) w
  have d2 : ∀ w, ∃ n : ℝ, ((matrix_directional_derivative ℝ y u0 w)ᵀ * (H u0 * matrix_directional_derivative ℝ y u0 w)).trace ≤ n ∧ fderiv ℝ ψ u0 w ^ 2 ≤ 2 * ψ u0 * n ∧
      fderiv ℝ (fun z => fderiv ℝ ψ z w) u0 w = n + 2 * ((y u0)ᵀ * matrix_directional_derivative ℝ (fun z => matrix_directional_derivative ℝ q z (I * w)) u0 w).trace +
        ((y u0)ᵀ * (H u0 * (matrix_directional_derivative ℝ (fun z => matrix_directional_derivative ℝ K z (I * w)) u0 w * y u0))).trace := fun w => by
    have a1 := ((u1 ℝ ℂ {u0}).2.1 _ _ q hq (I * w)).1
    obtain ⟨a2, a3⟩ := mul u0 _ _ _ _ y ((u1 ℝ ℂ {u0}).2.1 _ _ K hK (I * w)).1 hy
    obtain ⟨le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := mul u0 _ _ _ H _ hH a2
    obtain ⟨iterate_ack_le_higher_ack, a7⟩ := directional_derivative_add a1 a1
    obtain ⟨iterate_ack_six_le_ack_eight, hierarchy_le_of_domain_vector⟩ := directional_derivative_add iterate_ack_le_higher_ack le_one_sub_inv_mul
    rw [Filter.EventuallyEq.fderiv_eq (d1 w), (analytic_trace_product_and_derivative u1 hy iterate_ack_six_le_ack_eight).2, hierarchy_le_of_domain_vector, a7, iterate_two_pow_le_ack u0 rfl, a3 u0 rfl, (d1 w).self_of_nhds,
      (hD w).1, ← (hD w).2]
    have s1 := trace_transpose_mul_swap (r := r) (hsym w) (y u0)
    simp only [Matrix.mul_assoc] at s1
    generalize matrix_directional_derivative ℝ K u0 (I * w) = A, matrix_directional_derivative ℝ y u0 w = x at *
    have c1 := trace_cauchy_schwarz hP (y u0) x
    have c2 := trace_cauchy_schwarz hP (y u0) (x + A * y u0)
    refine ⟨(xᵀ * (H u0 * x)).trace + ((x + A * y u0)ᵀ * (H u0 * (x + A * y u0))).trace,
      le_add_of_nonneg_right (trace_quadratic_nonneg_and_eq_zero hP _).1, ?_, ?_⟩
    · rw [add_assoc, ← Matrix.mul_add (H u0), Matrix.mul_add (y u0)ᵀ, trace_add]
      nlinarith [sq_nonneg (((y u0)ᵀ * (H u0 * x)).trace - ((y u0)ᵀ * (H u0 * (x + A * y u0))).trace)]
    · have s2 := trace_transpose_mul_swap (M := H u0) hP.1.eq (A * y u0) x
      simp only [transpose_add, Matrix.add_mul, Matrix.mul_add, trace_add, Matrix.mul_assoc]
      linarith [s1 x, s1 (A * y u0)]
  obtain ⟨n1, evr_100, blm_100, def_100⟩ := d2 1
  obtain ⟨power_growth_estimate_of_le_pow, par_102, auxiliary_height_bound, polynomial_matrix_data_1⟩ := d2 I
  have e1 := congrArg (fun Z => ((y u0)ᵀ * Z).trace) (iterated_directional_derivative_sum_eq_zero u1 hq)
  have e2 := congrArg (fun Z => ((y u0)ᵀ * (H u0 * (Z * y u0))).trace) (iterated_directional_derivative_sum_eq_zero u1 hK)
  simp only [Matrix.add_mul, Matrix.mul_add, trace_add, Matrix.mul_zero, Matrix.zero_mul, trace_zero] at e1 e2
  have p0 : 0 ≤ ψ u0 := (trace_quadratic_nonneg_and_eq_zero hP _).1
  have ana_103 : AnalyticAt ℝ ψ u0 := (analytic_trace_product_and_derivative u1 hy (mul u0 _ _ _ H y hH hy).1).1
  have p1 := trace_quadratic_nonneg_and_eq_zero hP (matrix_directional_derivative ℝ y u0 1)
  have p2 := (trace_quadratic_nonneg_and_eq_zero hP (matrix_directional_derivative ℝ y u0 I)).1
  have hs : 0 < 4 * √(1 + ψ u0) ^ 3 := by positivity
  have key : 2 * (n1 + power_growth_estimate_of_le_pow) ≤ etale_solution_det (fun u => √(1 + ψ u)) u0 * (4 * √(1 + ψ u0) ^ 3) := by
    have spe_100 : fderiv ℝ (fun z => fderiv ℝ ψ z I) u0 I = n1 + power_growth_estimate_of_le_pow - fderiv ℝ (fun z => fderiv ℝ ψ z 1) u0 1 := by
      linarith
    rw [etale_solution_det, sqrt_second_directional_derivative ana_103 p0, sqrt_second_directional_derivative ana_103 p0, ← add_div, div_mul_cancel₀ _ hs.ne', spe_100]
    linarith
  refine ⟨nonneg_of_mul_nonneg_left (le_trans (by linarith [p1.1]) key) hs, fun h0 => p1.2 ?_⟩
  rw [h0, zero_mul] at key
  linarith [p1.1]

end is_admissible_matrix.holds_for_admissible_forms

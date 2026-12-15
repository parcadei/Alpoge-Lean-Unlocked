import P.WedgeDerivativePullbackSmul_M39739
import P.TrdegOfIndependentCoordinatePolynomial_M23399
import P.ContDiffAtSmulFderivApply_M93986
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector
namespace ProjectiveVarieties_1.centralizes_rational_vector
namespace rational_matrix_subspace_power_bounds
variable {m n r N e : ℕ} {f h : GeneratedDegreeBound N} {x : E N}

def valuation_eval_degree_bound (f h : GeneratedDegreeBound N) (x : E N) : ℂ := eval x f / eval x h

theorem polynomial_intertwine_of_linear (f : GeneratedDegreeBound N) (x : E N) : AnalyticAt ℂ (fun z => eval z f) x := AnalyticOnNhd.eval_mvPolynomial f _ (Set.mem_univ _)
theorem ana_103 (h0 : eval x h ≠ 0) : AnalyticAt ℂ (valuation_eval_degree_bound f h) x := (polynomial_intertwine_of_linear f x).div (polynomial_intertwine_of_linear h x) h0

theorem local_orbit_comparison (h0 : eval x h ≠ 0) (w : E N) :
    ∑ i, eval x (h * pderiv i f - f * pderiv i h) / eval x h ^ 2 * w i = fderiv ℂ (valuation_eval_degree_bound f h) x w := by
  have d2 := (AnalyticDerivative_2.exists_bounded_annihilating_polynomials (AnalyticDerivative_2.exists_branched_fibers_and_pullback x w) f).fun_div (AnalyticDerivative_2.exists_bounded_annihilating_polynomials (AnalyticDerivative_2.exists_branched_fibers_and_pullback x w) h) (by simpa using h0)
  rw [(AnalyticDerivative_2.det_linear_evaluations_eq_det_mul_det (ana_103 h0).differentiableAt w).unique d2]
  simp only [zero_smul, add_zero, map_sub, map_mul]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem det_linear_evaluations_eq_det_mul_det (L : Fin r × Fin n → E (r * n) →L[ℂ] ℂ) (u : Fin r × Fin n → E (r * n)) :
    (Matrix.of fun a b => L b (u a)).det = (Matrix.of fun a k => u a (finProdFinEquiv k)).det *
      (Matrix.of fun k b => L b (Pi.single (finProdFinEquiv k) 1)).det := by
  rw [← det_mul]
  congr 1
  ext a b
  rw [mul_apply, of_apply]
  conv_lhs => rw [pi_eq_sum_univ' (u a), map_sum, ← finProdFinEquiv.sum_comp]
  simp only [map_smul, smul_eq_mul, of_apply]

section
variable (hf : f.IsHomogeneous e) (hh : h.IsHomogeneous e)
include hf hh
theorem scaled_from_cols_weight_le {t : ℂ} (t0 : t ≠ 0) (x : E N) : valuation_eval_degree_bound f h (t • x) = valuation_eval_degree_bound f h x := by
  rw [valuation_eval_degree_bound, valuation_eval_degree_bound, AnalyticDerivative_2.scaled_from_cols_weight_le hf, AnalyticDerivative_2.scaled_from_cols_weight_le hh, mul_div_mul_left _ _ (pow_ne_zero _ t0)]
theorem van_200 (h0 : eval x h ≠ 0) {t : ℂ} (t0 : t ≠ 0) (a : ℂ) (w : E N) :
    fderiv ℂ (valuation_eval_degree_bound f h) (t • x) (t • (a • x + w)) = fderiv ℂ (valuation_eval_degree_bound f h) x w := by
  have h1 : eval (t • x) h ≠ 0 := by
    rw [AnalyticDerivative_2.scaled_from_cols_weight_le hh]
    exact mul_ne_zero (pow_ne_zero _ t0) h0
  have e1 : fderiv ℂ (valuation_eval_degree_bound f h) x x = 0 := (AnalyticDerivative_2.det_linear_evaluations_eq_det_mul_det (ana_103 h0).differentiableAt x).unique
    ((hasDerivAt_const (0 : ℂ) (valuation_eval_degree_bound f h x)).congr_of_eventuallyEq (by
      filter_upwards [(by fun_prop : ContinuousAt (fun s : ℂ => 1 + s) 0).eventually_ne (y := 0) (by simp)] with s s0
      rw [← scaled_from_cols_weight_le hf hh s0 x, add_smul, one_smul]))
  have e2 := (AnalyticDerivative_2.det_linear_evaluations_eq_det_mul_det (ana_103 (f := f) h1).differentiableAt (t • (a • x + w))).unique
    ((AnalyticDerivative_2.det_linear_evaluations_eq_det_mul_det (ana_103 (f := f) h0).differentiableAt (a • x + w)).congr_of_eventuallyEq (.of_forall fun s => by
      dsimp only
      rw [smul_comm s t, ← smul_add, scaled_from_cols_weight_le hf hh t0]))
  rw [e2, map_add, map_smul, e1, smul_zero, zero_add]
end

variable {σ : ValuativeRankOneBounds} {J J' : Type} {G : J → GeneratedDegreeBound σ.N} {G' : J' → GeneratedDegreeBound σ.N'} {P : CompatibleCoordinateModel σ ℂ} {β : Fin σ.q}

theorem gradient_eq_fderiv_sum {x : E σ.N'} (h0 : eval x (P.h β) ≠ 0) (w : Fin σ.r × Fin σ.n → E σ.N') : P.gram_form_eq_quadratic_of_sum (RingHom.id ℂ) β x w =
    valuation_eval_degree_bound (P.u β) (P.h β) x * (Matrix.of fun a b : Fin σ.r × Fin σ.n =>
      fderiv ℂ (valuation_eval_degree_bound (P.ψ β b.1 (σ.S β b.1 b.2)) (P.h β)) x (w a)).det :=
  congrArg₂ (fun a b : ℂ => a * b) rfl (congrArg det (Matrix.ext fun a _ => local_orbit_comparison h0 (w a)))

theorem polynomial_expression_bound_map_of_monomials {p : E (σ.r * σ.n) → E σ.N'} {y : E (σ.r * σ.n)} (h0 : eval (p y) (P.h β) ≠ 0)
    (u : Fin σ.r × Fin σ.n → E (σ.r * σ.n)) : P.gram_form_eq_quadratic_of_sum (RingHom.id ℂ) β (p y) (fun a => fderiv ℂ p y (u a)) =
      (Matrix.of fun a k => u a (finProdFinEquiv k)).det * P.gram_form_eq_quadratic_of_sum (RingHom.id ℂ) β (p y) (exists_homogeneous_of_bounded_polynomial p y) := by
  rw [gradient_eq_fderiv_sum h0 (exists_homogeneous_of_bounded_polynomial p y), mul_left_comm, gradient_eq_fderiv_sum h0]
  exact congrArg₂ (fun a b : ℂ => a * b) rfl (det_linear_evaluations_eq_det_mul_det (fun b => fderiv ℂ (valuation_eval_degree_bound (P.ψ β b.1 (σ.S β b.1 b.2)) (P.h β)) (p y) ∘L fderiv ℂ p y) u)

theorem hom (hP : HomogeneousCoordinateCompatibility G G' P) {x : E σ.N'} (h0 : eval x (P.h β) ≠ 0) {t : ℂ} (t0 : t ≠ 0) : eval (t • x) (P.h β) ≠ 0 ∧
    ∀ (a : Fin σ.r × Fin σ.n → ℂ) (w : Fin σ.r × Fin σ.n → E σ.N'),
      P.gram_form_eq_quadratic_of_sum (RingHom.id ℂ) β (t • x) (fun i => t • (a i • x + w i)) = P.gram_form_eq_quadratic_of_sum (RingHom.id ℂ) β x w := by
  obtain ⟨a1, a2, a3⟩ := hP.hom β
  have h1 : eval (t • x) (P.h β) ≠ 0 := by
    rw [AnalyticDerivative_2.scaled_from_cols_weight_le a1]
    exact mul_ne_zero (pow_ne_zero _ t0) h0
  refine ⟨h1, fun a w => ?_⟩
  rw [gradient_eq_fderiv_sum h0, gradient_eq_fderiv_sum h1, scaled_from_cols_weight_le a2 a1 t0]
  exact congrArg₂ (fun a b : ℂ => a * b) rfl (congrArg det (Matrix.ext fun i b => van_200 ((a3 _).2 _) a1 h0 t0 _ _))

theorem analytic_coordinates_of_denominator_ne_zero {p : E (σ.r * σ.n) → E σ.N'} {y : E (σ.r * σ.n)} (a : AnalyticAt ℂ p y) (h0 : eval (p y) (P.h β) ≠ 0) :
    (∀ i, AnalyticAt ℂ (fun z => P.field_range_le_of_ratios_generate (RingHom.id ℂ) β (p z) i) y) ∧ P.gram_form_eq_quadratic_of_sum (RingHom.id ℂ) β (p y) (exists_homogeneous_of_bounded_polynomial p y) =
      eval (p y) (P.u β) / eval (p y) (P.h β) * (Matrix.of fun a b : Fin σ.r × Fin σ.n =>
        exists_polynomial_eval_sum_det (fun z => P.field_range_le_of_ratios_generate (RingHom.id ℂ) β (p z) b.1) y (finProdFinEquiv a) (σ.S β b.1 b.2)).det := by
  have k : ∀ i, AnalyticAt ℂ (fun z => P.field_range_le_of_ratios_generate (RingHom.id ℂ) β (p z) i) y := fun i =>
    analyticAt_pi_iff.2 fun j => AnalyticAt.comp (g := valuation_eval_degree_bound (P.ψ β i j) (P.h β)) (ana_103 h0) a
  refine ⟨k, (gradient_eq_fderiv_sum h0 _).trans (congrArg₂ (fun a b : ℂ => a * b) rfl (congrArg det (Matrix.ext fun i b => ?_)))⟩
  exact congrArg (· (Pi.single (finProdFinEquiv i) 1))
    (((ana_103 (f := P.ψ β b.1 (σ.S β b.1 b.2)) h0).differentiableAt.hasFDerivAt.comp y a.differentiableAt.hasFDerivAt).unique
      (hasFDerivAt_pi'.1 (k b.1).differentiableAt.hasFDerivAt (σ.S β b.1 b.2)))

theorem homogeneous_relations_change_basis (hP : HomogeneousCoordinateCompatibility G G' P) {p p' : E (σ.r * σ.n) → E σ.N'} {τ : E (σ.r * σ.n) → E (σ.r * σ.n)}
    {s : E (σ.r * σ.n) → ℂ} {y : E (σ.r * σ.n)} (a : AnalyticAt ℂ p y) (a' : AnalyticAt ℂ p' (τ y)) (h_loc_17664 : AnalyticAt ℂ τ y)
    (as : AnalyticAt ℂ s y) (q : ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ p' (τ z) = s z • p z) (h0 : eval (p y) (P.h β) ≠ 0) :
    eval (p' (τ y)) (P.h β) ≠ 0 ∧ (exists_section_derivative_matrix (fderiv ℝ τ y)).det * P.gram_form_eq_quadratic_of_sum (RingHom.id ℂ) β (p' (τ y)) (exists_homogeneous_of_bounded_polynomial p' (τ y)) =
      P.gram_form_eq_quadratic_of_sum (RingHom.id ℂ) β (p y) (exists_homogeneous_of_bounded_polynomial p y) := by
  obtain ⟨s0, e0⟩ := q.self_of_nhds
  obtain ⟨h1, h2⟩ := hom hP h0 s0
  have d : ∀ w, fderiv ℂ p' (τ y) (fderiv ℂ τ y w) = s y • fderiv ℂ p y w + fderiv ℂ s y w • p y := fun w =>
    congrArg (· w) ((a'.differentiableAt.hasFDerivAt.comp y h_loc_17664.differentiableAt.hasFDerivAt).unique
      ((as.differentiableAt.hasFDerivAt.fun_smul a.differentiableAt.hasFDerivAt).congr_of_eventuallyEq
        (q.mono fun _ h => h.2)))
  rw [← e0] at h1
  refine ⟨h1, ?_⟩
  rw [← h2 fun i => (s y)⁻¹ * fderiv ℂ s y (Pi.single (finProdFinEquiv i) 1), ← e0, ← det_transpose,
    ← det_submatrix_equiv_self finProdFinEquiv, (h_loc_17664.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  refine (polynomial_expression_bound_map_of_monomials h1 fun i => fderiv ℂ τ y (Pi.single (finProdFinEquiv i) 1)).symm.trans (congrArg _ (funext fun i => ?_))
  rw [d, smul_add, smul_smul, mul_inv_cancel_left₀ s0, add_comm]
  rfl

end rational_matrix_subspace_power_bounds

open rational_matrix_subspace_power_bounds in
theorem analytic_matrix_of_continuity_1 : AnalyticContinuityHypotheses → analytic_differential_condition_38 := by
  intro o σ J J' G G' P Z ε hP pj
  have pt := o.exists_minor_with_bounded_coordinates_1 (σ.r * σ.n) σ.N' 0 J' Z.M G' ε
  have cl := o.PolynomialReduction_3 σ.N' J' G'
  choose Q hQ using fun x : Z.M => (pj.integral_of_derivation_valuation_bounds _).1 (Z.integral_of_derivation_valuation_bounds x) x (mem_chart_source _ x)
  refine ⟨?_, fun t x m β w hw => ?_, fun p y β => analytic_coordinates_of_denominator_ne_zero⟩
  · have k := fun x => hP.homogeneous_system_of_integral_extension ℂ (RingHom.id ℂ) _ ((cl _).1.2 (hQ x).2.self_of_nhds.2.1)
    choose B hB using fun x => (k x).1
    have key : ∀ (c : AnalyticLocalSection (σ.r * σ.n) Z.M) p x β, HomogeneousEliminationData G' ε c p x → eval (p (c x)) (P.h β) ≠ 0 →
        local_section_value_1 (fun x => P.gram_form_eq_quadratic_of_sum (RingHom.id ℂ) (B x) (Q x (chartAt (E (σ.r * σ.n)) x x))
          (exists_homogeneous_of_bounded_polynomial (Q x) (chartAt (E (σ.r * σ.n)) x x))) c (c x) = P.gram_form_eq_quadratic_of_sum (RingHom.id ℂ) β (p (c x)) (exists_homogeneous_of_bounded_polynomial p (c x)) := by
      intro c p x β hp h0
      obtain ⟨-, t, s, derivative_transformed_section, w⟩ := (pt c _ p (Q x) x).2 ((pt c c p p x).1 hp).1 ((pt _ c _ p x).1 (hQ x)).1
      have u := (hQ x).2.self_of_nhds
      have e : (chartAt (E (σ.r * σ.n)) x ∘ c.symm) (c x) = chartAt (E (σ.r * σ.n)) x x := congrArg _ (c.left_inv hp.1)
      obtain ⟨h1, h2⟩ := homogeneous_relations_change_basis (p' := Q x) hP hp.2.self_of_nhds.1.1 (by rw [e]; exact u.1.1) t derivative_transformed_section w h0
      rw [e] at h1 h2
      rw [local_section_value_1, toP, c.left_inv hp.1, ← h2]
      exact congrArg₂ (fun a b : ℂ => a * b) rfl ((((k x).2 β h1).2 _ (hB x)).2 _ fun a =>
        ((cl _).2.1 u.2.1 _).2 ((u.2.2.2 _).2 ⟨0, Pi.single (finProdFinEquiv a) 1, by rw [zero_smul, zero_add]; rfl⟩))
    refine ⟨_, fun x => ⟨_, Z.integral_of_derivation_valuation_bounds x, mem_chart_source _ x, ?_⟩, fun c p x β _ => key c p x β⟩
    have q := hQ x
    have n0 : eval (Q x (chartAt (E (σ.r * σ.n)) x x)) (P.h (B x)) ≠ 0 := hB x
    generalize chartAt (E (σ.r * σ.n)) x = c at q n0 ⊢
    generalize Q x = p at q n0
    generalize B x = β at n0
    have a := q.2.self_of_nhds.1.1
    have f : AnalyticAt ℂ (fun y => valuation_eval_degree_bound (P.u β) (P.h β) (p y) * (Matrix.of fun a b : Fin σ.r × Fin σ.n =>
        exists_polynomial_eval_sum_det (fun z => P.field_range_le_of_ratios_generate (RingHom.id ℂ) β (p z) b.1) y (finProdFinEquiv a) (σ.S β b.1 b.2)).det) (c x) := by
      refine (AnalyticAt.comp (g := valuation_eval_degree_bound (P.u β) (P.h β)) (ana_103 n0) a).mul ?_
      simp only [det_apply', of_apply]
      exact Finset.analyticAt_fun_sum _ fun π _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ =>
        analyticAt_pi_iff.1 (first_variable_not_mem_ideal.analytic_at_coordinate_derivative ((analytic_coordinates_of_denominator_ne_zero a n0).1 _) _) _)
    refine (f.congr ?_).eventually_analyticAt.mono fun _ => AnalyticAt.differentiableAt
    filter_upwards [((pt c c p p x).1 q).2, (AnalyticAt.comp (g := fun z => eval z (P.h β)) (polynomial_intertwine_of_linear _ _) a).continuousAt.eventually_ne n0,
      c.eventually_right_inverse' q.1, q.2] with y r n1 m u
    have t := key c p _ β r (by rw [m]; exact n1)
    rw [m] at t
    exact (t.trans (analytic_coordinates_of_denominator_ne_zero u.1.1 n1).2).symm
  · by_cases h0 : eval x (P.h β) = 0
    · exact mul_eq_zero_of_left (div_eq_zero_iff.2 (.inr h0)) _
    obtain ⟨z, e⟩ := pj.lines.2.ge ⟨x, m, rfl⟩
    have q := hQ z
    have hc := Z.integral_of_derivation_valuation_bounds z
    generalize chartAt (E (σ.r * σ.n)) z = c at q hc
    generalize Q z = p at q
    have u := q.2.self_of_nhds
    rw [c.left_inv q.1, e] at u
    obtain ⟨a, a0, rfl⟩ := (((cl _).2.2.2.1 u.2.1.1).2.2 x m.1).1 u.2.2.1
    have h1 := (hom hP h0 (inv_ne_zero a0)).1
    rw [inv_smul_smul₀ a0] at h1
    choose b v wed_100 using fun i => (u.2.2.2 (w i)).1
      (((((cl _).2.2.2.2 _ pj.form u.2.1).2 a a0).2 _).1 (((cl _).2.1 m _).1 (hw i)))
    have e1 : w = fun i => a • ((a⁻¹ * b i) • p (c z) + fderiv ℂ p (c z) (a⁻¹ • v i)) := funext fun i => by
      rw [wed_100, map_smul, mul_smul, ← smul_add, smul_inv_smul₀ a0]
    rw [e1, (hom hP h1 a0).2, polynomial_expression_bound_map_of_monomials h1, ← t.2 c p z β hc q h1, local_section_value_1, Pi.zero_apply, mul_zero, mul_zero]

end ProjectiveVarieties_1.centralizes_rational_vector

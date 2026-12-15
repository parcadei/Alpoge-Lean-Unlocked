import P.ExistsIntermediateFieldWithIndepGenera_M97115
import P.TrdegOfIndependentCoordinatePolynomial_M23399
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ProjectiveVarieties_1.centralizes_rational_vector.AnalyticMatrices
open first_variable_not_mem_ideal
variable {n N : ℕ} {p p' : E n → E N} {y : E n}

theorem o153732 {x : E N} (x0 : x ≠ 0) (u : E N) : 0 ≤ analytic_pairing_at x u u := by
  by_cases h : ∀ a : ℂ, a • x + u ≠ 0
  · exact (first_variable_not_mem_ideal.localized_indicator_weight_sub_eq x0 h).le
  · obtain ⟨a, z⟩ := not_forall.1 h
    have e := first_variable_not_mem_ideal.exi_104 one_ne_zero x0 u u a a
    rw [one_smul, one_smul, add_comm, not_not.1 z] at e
    rw [← e]
    simp [analytic_pairing_at, matrix_family_bilinear_form]

theorem extended_imaginary_part_bound (h : p y ≠ 0) : (exists_local_analytic_test p y).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.2 ⟨Matrix.ext fun i j => star_analytic_pairing _ _ _, fun w => ?_⟩
  have := o153732 h (fderiv ℂ p y (star w))
  rwa [addition_formula_derivatives, star_star] at this

theorem analytic_pullback_of_unit_mul {τ : E n → E n} {s : E n → ℂ} {y' : E n} (h : AnalyticAt ℂ p y ∧ p y ≠ 0) (h' : AnalyticAt ℂ p' y') (t : τ y = y')
    (hτ : AnalyticAt ℂ τ y) (hs : AnalyticAt ℂ s y) (e : ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ p' (τ z) = s z • p z) :
    pull (fderiv ℝ τ y) (exists_local_analytic_test p' y') = exists_local_analytic_test p y := by
  subst t
  obtain ⟨s0, e0⟩ := e.self_of_nhds
  have d1 := h'.differentiableAt.hasFDerivAt.comp y hτ.differentiableAt.hasFDerivAt
  have d2 := hs.differentiableAt.hasFDerivAt.fun_smul h.1.differentiableAt.hasFDerivAt
  have d : ∀ w, fderiv ℂ p' (τ y) (fderiv ℂ τ y w) = s y • fderiv ℂ p y w + fderiv ℂ s y w • p y := fun w =>
    congrArg (· w) (d1.unique (d2.congr_of_eventuallyEq (e.mono fun _ a => a.2)))
  rw [(hτ.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  refine Matrix.ext fun j l => ?_
  have := addition_formula_derivatives p' (τ y) (fderiv ℂ τ y (Pi.single j 1)) (fderiv ℂ τ y (Pi.single l 1))
  rw [d, d, e0, first_variable_not_mem_ideal.exi_104 s0 h.2] at this
  rw [pull, Matrix.mul_assoc]
  exact this.symm

theorem field_range_le_of_ratios_generate (a : AnalyticAt ℂ p y) (b : p y ≠ 0) : ContDiffAt ℝ ∞ (wedge_derivative_formula p) y ∧
    ∀ j k, exists_simple_lie_algebra_realization k (fun z => wedge_derivative_formula p z j) y = exists_local_analytic_test p y j k ∧ dependent_pair_germ_bound k (fun z => wedge_derivative_formula p z j) y = dependent_pair_germ_bound j (fun z => wedge_derivative_formula p z k) y := by
  refine ⟨contDiffAt_pi.2 fun j => ?_, fun j k => ⟨(exists_germ_determinant_bound a b (analytic_at_coordinate_derivative a j) k).1, ?_⟩⟩
  · simp only [wedge_derivative_formula, div_eq_mul_inv]
    exact (smooth_bilinear_pairing (analytic_implies_real_smooth a) (analytic_implies_real_smooth (analytic_at_coordinate_derivative a j))).mul ((smooth_bilinear_pairing (analytic_implies_real_smooth a) (analytic_implies_real_smooth a)).inv (bilinear_self_pos b).ne')
  · refine (exists_germ_determinant_bound a b (analytic_at_coordinate_derivative a j) k).2.trans (Eq.trans ?_ (exists_germ_determinant_bound a b (analytic_at_coordinate_derivative a k) j).2.symm)
    rw [exists_continuous_polynomial_divided_difference a j k, mul_comm]
end ProjectiveVarieties_1.centralizes_rational_vector.AnalyticMatrices

namespace ProjectiveVarieties_1.centralizes_rational_vector
open AnalyticMatrices in
theorem analytic_lattice_continuity : AnalyticLatticeHypotheses → analytic_section_differentiability_condition → exists_chart_coordinates_of_local_sections := fun o cl n N Z e h => by
  have k : ∀ x (c : AnalyticLocalSection n Z.M), differentiable_chart_transitions c → x ∈ c.source → ∃ q, local_section_compatibility e c q x := fun x c a b =>
    let ⟨_, _, l⟩ := h x
    ⟨_, aeval_preserves_congruence o l a b⟩
  choose P Q using fun x => k x _ (Z.integral_of_derivation_valuation_bounds x) (mem_chart_source _ x)
  refine ⟨fun x => exists_local_analytic_test (P x) (chartAt (E n) x x), fun x => ⟨extended_imaginary_part_bound (val (Q x)).1.2, k x⟩, fun c q x l => ?_⟩
  have r : local_section_transform_3 (fun x => exists_local_analytic_test (P x) (chartAt (E n) x x)) c =ᶠ[𝓝 (c x)] exists_local_analytic_test q := nondegenerate_matrix_conditions.eventually_eq_of_chart_comp l.2.1 ((AnalyticMatrices.ev l).mono fun z a => by
    obtain ⟨s, s1, s2⟩ := exists_rescaled_parameter_bounds o cl a (Q z)
    unfold local_section_transform_3
    rw [nondegenerate_matrix_conditions.to_point_chart_eq a.2.1, c.left_inv a.2.1]
    exact analytic_pullback_of_unit_mul (val a).1 (val (Q z)).1.1 (congrArg (chartAt (E n) z) (c.left_inv a.2.1)) (ana_103 o a.1 (Z.integral_of_derivation_valuation_bounds z) a.2.1 (Q z).2.1) s1 s2)
  refine ⟨r, (Eventually.and r l.2.2).mono fun y a => ?_⟩
  rw [a.1]
  exact AnalyticMatrices.field_range_le_of_ratios_generate a.2.1 a.2.2.1
end ProjectiveVarieties_1.centralizes_rational_vector

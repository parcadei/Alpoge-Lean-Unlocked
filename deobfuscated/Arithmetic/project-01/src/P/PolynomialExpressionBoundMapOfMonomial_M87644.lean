import P.WedgeDerivativePullbackSmul_M39739
import P.TrdegOfIndependentCoordinatePolynomial_M23399
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector
namespace ProjectiveVarieties_1.centralizes_rational_vector
namespace elliptic_derivative_bound
variable {m n r N : ℕ}

theorem polynomial_expression_bound_map_of_monomials (B : E n →L[ℂ] E n) (w : E n) (b : Fin n) : B w b = ∑ k, w k * B (Pi.single k 1) b := by
  conv_lhs => rw [pi_eq_sum_univ' w]
  simp [map_sum, Finset.sum_apply]

theorem eval_sum_elim_eq_algebra_map_mul (A : Fin r → E (r * n) →L[ℂ] E n) (B : Fin r → E n →L[ℂ] E n) (D : E (r * n) →L[ℝ] E (r * n))
    (hD : ∀ w, D w = flat_bound_of_surjective_tests fun i => A i w) :
    (Matrix.of fun a b : Fin r × Fin n => B b.1 (A b.1 (Pi.single (finProdFinEquiv a) 1)) b.2).det =
      (∏ i, (Matrix.of fun a b => B i (Pi.single a 1) b).det) * (exists_section_derivative_matrix D).det := by
  rw [← det_blockDiagonal, ← det_submatrix_equiv_self (Equiv.prodComm (Fin r) (Fin n)) (blockDiagonal _),
    ← det_transpose (exists_section_derivative_matrix D), ← det_submatrix_equiv_self finProdFinEquiv (exists_section_derivative_matrix D)ᵀ, mul_comm (_ : ℂ), ← det_mul]
  congr 1
  ext a b
  rw [mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single b.1, of_apply, polynomial_expression_bound_map_of_monomials]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp [exists_section_derivative_matrix, hD, flat_bound_of_surjective_tests, blockDiagonal_apply, -finProdFinEquiv_symm_apply]
  · intro i _ h
    simp [blockDiagonal_apply, h]
  · simp

theorem fderiv_assembled_family {τ : Fin r → E (r * n) → E n} {y : E (r * n)} (h : ∀ i, AnalyticAt ℂ (τ i) y) (w : E (r * n)) :
    fderiv ℝ (fun y => flat_bound_of_surjective_tests fun i => τ i y) y w = flat_bound_of_surjective_tests fun i => fderiv ℂ (τ i) y w := by
  have d : HasFDerivAt (fun y => flat_bound_of_surjective_tests fun i => τ i y) _ y := hasFDerivAt_pi.2 fun a =>
    hasFDerivAt_pi'.1 ((h (finProdFinEquiv.symm a).1).differentiableAt.hasFDerivAt.restrictScalars ℝ)
      (finProdFinEquiv.symm a).2
  rw [d.fderiv]
  rfl

theorem fderiv_local_analytic_factorization {F : E m → E N} {τ : E m → E n} {κ : E n → E n} {y : E m} {j : Fin N} {b : Fin n} (estimate_of_bounded_index : AnalyticAt ℂ F y)
    (h_loc_17664 : AnalyticAt ℂ τ y) (h_arg_516 : AnalyticAt ℂ κ (τ y)) (e : ∀ᶠ z in 𝓝 y, F z j = κ (τ z) b) (k : Fin m) :
    exists_polynomial_eval_sum_det F y k j = fderiv ℂ κ (τ y) (fderiv ℂ τ y (Pi.single k 1)) b :=
  congrArg (· (Pi.single k 1)) ((hasFDerivAt_pi'.1 estimate_of_bounded_index.differentiableAt.hasFDerivAt j).unique
    ((hasFDerivAt_pi'.1 (h_arg_516.differentiableAt.hasFDerivAt.comp y h_loc_17664.differentiableAt.hasFDerivAt) b).congr_of_eventuallyEq e))

theorem dependent_mul_vec (g : transform_compatible N) {p : E n → E N} {y : E n} (h : AnalyticAt ℂ p y) (j : Fin N) :
    AnalyticAt ℂ (fun z => (g *ᵥ p z) j) y :=
  analyticAt_pi_iff.1 (((LinearMap.toContinuousLinearMap g.mulVecLin).analyticAt _).comp h) j

theorem polynomial_intertwine_of_linear {p : E n → E N} {y : E n} (h : AnalyticAt ℂ p y) (f : GeneratedDegreeBound N) : AnalyticAt ℂ (fun z => eval (p z) f) y :=
  AnalyticAt.comp (g := fun x => eval x f) (AnalyticOnNhd.eval_mvPolynomial f _ (Set.mem_univ _)) h

end elliptic_derivative_bound

open elliptic_derivative_bound in
theorem finite_condition_of_matrix_and_ring : AnalyticContinuityHypotheses → analytic_differential_condition_38 → transformed_local_section_compatibility → analytic_family_regularity := by
  intro o t1 dot_product_singleton_words σ J J' G G' P Z ε hP pj G₁ X ε₁ g Ω h_arg_7986 symmetric_shear_conjugation hg h_mem_2487
  obtain ⟨⟨e, he⟩, hl⟩ := dot_product_singleton_words σ J J' G G' P Z ε hP pj g⁻¹ (isUnit_nonsing_inv_det g (Ne.isUnit symmetric_shear_conjugation)).ne_zero
  obtain ⟨level_ne_one, exc_100⟩ := hl e he
  have gg : ∀ x, g *ᵥ (g⁻¹ *ᵥ x) = x := fun x => by rw [mulVec_mulVec, mul_nonsing_inv _ (Ne.isUnit symmetric_shear_conjugation), one_mulVec]
  have ex : ∀ i z, ∃ x, ε₁ x = e i z := fun i z => by
    obtain ⟨x, m, r⟩ := pj.lines.2.le ⟨z, rfl⟩
    obtain ⟨⟨β, b⟩, h⟩ := hP.homogeneous_system_of_integral_extension ℂ (RingHom.id ℂ) x ((o.PolynomialReduction_3 _ _ _ _).1.2 m)
    refine h_arg_7986.lines.2.ge ⟨_, (hg _).2 ?_, (he x m β z i b r.symm).symm⟩
    rw [gg]
    exact (o.PolynomialReduction_3 _ _ _ _).1.1 ((h β b).1 i)
  choose ψ hψ using ex
  obtain rfl : (fun i z => ε₁ (ψ i z)) = e := funext fun i => funext (hψ i)
  have h_loc_12373 : ∀ i, Continuous (ψ i) := fun i => h_arg_7986.lines.1.continuous_iff.2 (continuous_iff_continuousAt.2 fun z => by
    obtain ⟨c, q, -, m, h⟩ := level_ne_one i z
    have h0 := h.self_of_nhds
    have : ContinuousAt (fun x => proj_comp_smul_add (q (c x))) z := ContinuousAt.comp (g := proj_comp_smul_add) (f := fun x => q (c x))
      ((o.PolynomialReduction_3 _ J G _).2.2.2.1 h0.2.1).1 (ContinuousAt.comp (g := q) h0.1.continuousAt (c.continuousAt m))
    refine this.congr ?_
    filter_upwards [(c.continuousAt m).eventually h, c.open_source.mem_nhds m] with x a b
    rw [a.2.2, c.left_inv b]
    rfl)
  refine ⟨ψ, he, h_loc_12373, fun z => ?_⟩
  obtain ⟨c, p₀, hc, hp⟩ : ∃ (c : AnalyticLocalSection (σ.r * σ.n) Z.M), ∃ p₀, differentiable_chart_transitions c ∧ HomogeneousEliminationData G' ε c p₀ z :=
    ((pj.integral_of_derivation_valuation_bounds _).1 (Z.integral_of_derivation_valuation_bounds z) z (mem_chart_source _ z)).elim fun p h => ⟨_, p, Z.integral_of_derivation_valuation_bounds z, h⟩
  have ex : ∀ i, ∃ (c' : AnalyticLocalSection σ.n X.M), ∃ p₁, differentiable_chart_transitions c' ∧ HomogeneousEliminationData G₁ ε₁ c' p₁ (ψ i z) := fun i =>
    ((h_arg_7986.integral_of_derivation_valuation_bounds _).1 (X.integral_of_derivation_valuation_bounds (ψ i z)) _ (mem_chart_source _ _)).elim fun p h => ⟨_, p, X.integral_of_derivation_valuation_bounds _, h⟩
  choose c' p₁ hc' hp₁ using ex
  have h0 := hp.2.self_of_nhds
  obtain ⟨β, hβ⟩ : ∃ β, eval (p₀ (c z)) (P.h β) ≠ 0 := (hP.homogeneous_system_of_integral_extension ℂ (RingHom.id ℂ) _ ((o.PolynomialReduction_3 _ _ _ _).1.2 h0.2.1)).1
  have common_divisor_coordinates := (polynomial_intertwine_of_linear h0.1.1 (P.h β)).continuousAt.eventually_ne hβ
  let κ : Fin σ.r → E σ.n → E σ.n := fun i u b => (g *ᵥ p₁ i u) (σ.S β i b) / (g *ᵥ p₁ i u) (σ.l β i)
  have k : ∀ i, AnalyticAt ℂ (exists_summable_local_majorant (ψ i) c (c' i)) (c z) ∧ AnalyticAt ℂ (κ i) (exists_summable_local_majorant (ψ i) c (c' i) (c z)) ∧
      ∀ᶠ y in 𝓝 (c z), ∀ b, P.field_range_le_of_ratios_generate (RingHom.id ℂ) β (p₀ y) i (σ.S β i b) = κ i (exists_summable_local_majorant (ψ i) c (c' i) y) b := fun i => by
    have h_lt_532 : exists_summable_local_majorant (ψ i) c (c' i) (c z) = c' i (ψ i z) := congrArg (fun x => c' i (ψ i x)) (c.left_inv hp.1)
    have matrix_reduction_of_auxiliary_bounds : Tendsto (fun y => ψ i (c.symm y)) (𝓝 (c z)) (𝓝 (ψ i z)) :=
      (h_loc_12373 i).continuousAt.tendsto.comp (c.tendsto_symm hp.1)
    have card_ne_of_card_eq_succ : Tendsto (exists_summable_local_majorant (ψ i) c (c' i)) (𝓝 (c z)) (𝓝 (c' i (ψ i z))) :=
      ((c' i).continuousAt (hp₁ i).1).tendsto.comp matrix_reduction_of_auxiliary_bounds
    have im : parametrized_analytic_family_condition (p₁ i) (exists_summable_local_majorant (ψ i) c (c' i) (c z)) := by
      rw [h_lt_532]
      exact (hp₁ i).2.self_of_nhds.1
    have hq := (exc_100 c p₀ z β i hc hp hβ).2.2
    obtain ⟨h_loc_17664, s, -, eval_sum_smul_basis⟩ := (o.AnalyticContinuity_4 _ _ _ (p₁ i) _ _ _ im hq.self_of_nhds.1).1 (by rw [ContinuousAt, h_lt_532]; exact card_ne_of_card_eq_succ)
      hq.self_of_nhds.2.1 (by
        filter_upwards [hq, card_ne_of_card_eq_succ.eventually (hp₁ i).2, matrix_reduction_of_auxiliary_bounds.eventually ((c' i).open_source.mem_nhds (hp₁ i).1)] with y a b l
        exact a.2.2.trans (b.2.2.1.trans (congrArg ε₁ ((c' i).left_inv l))).symm)
    have e2 : ∀ᶠ y in 𝓝 (c z), s y * (g *ᵥ p₁ i (exists_summable_local_majorant (ψ i) c (c' i) y)) (σ.l β i) = 1 ∧
        ∀ j, P.field_range_le_of_ratios_generate (RingHom.id ℂ) β (p₀ y) i j = s y * (g *ᵥ p₁ i (exists_summable_local_majorant (ψ i) c (c' i) y)) j := by
      filter_upwards [eval_sum_smul_basis, common_divisor_coordinates] with y a b
      have t := congrArg (g *ᵥ ·) a.2
      simp only [gg, mulVec_smul] at t
      refine ⟨(congrFun t _).symm.trans ?_, congrFun t⟩
      rw [CompatibleCoordinateModel.field_range_le_of_ratios_generate, ((hP.hom β).2.2 i).1]
      exact div_self b
    refine ⟨h_loc_17664, analyticAt_pi_iff.2 fun b => (dependent_mul_vec g im.1 _).div (dependent_mul_vec g im.1 _)
      (right_ne_zero_of_mul_eq_one e2.self_of_nhds.1), e2.mono fun y a b => ?_⟩
    rw [a.2, eq_inv_of_mul_eq_one_left a.1, inv_mul_eq_div]
  refine ⟨c, c', fun y => eval (p₀ y) (P.u β) / eval (p₀ y) (P.h β) *
    ∏ i, (Matrix.of fun a b => fderiv ℂ (κ i) (exists_summable_local_majorant (ψ i) c (c' i) y) (Pi.single a 1) b).det, hc, hp.1,
    (AnalyticAt.eventually_analyticAt ?_).mono fun _ h => h.differentiableAt,
    fun i => ⟨hc' i, (hp₁ i).1, (k i).1.eventually_analyticAt.mono fun _ h => h.differentiableAt⟩, ?_⟩
  · refine ((polynomial_intertwine_of_linear h0.1.1 _).div (polynomial_intertwine_of_linear h0.1.1 _) hβ).mul (Finset.analyticAt_fun_prod _ fun i _ => ?_)
    refine (first_variable_not_mem_ideal.cont_diff_at_det (k := ω) fun a b => AnalyticAt.contDiffAt ?_).analyticAt
    exact analyticAt_pi_iff.1 (AnalyticAt.comp (g := fun u => exists_polynomial_eval_sum_det (κ i) u a) (first_variable_not_mem_ideal.analytic_at_coordinate_derivative (k i).2.1 a) (k i).1) b
  · filter_upwards [((o.exists_minor_with_bounded_coordinates_1 _ _ 0 _ _ G' ε c c p₀ p₀ z).1 hp).2, c.eventually_right_inverse' hp.1, common_divisor_coordinates, hp.2,
      eventually_all.2 fun i => (k i).1.eventually_analyticAt,
      eventually_all.2 fun i => (k i).1.continuousAt.eventually (k i).2.1.eventually_analyticAt,
      eventually_all.2 fun i => (k i).2.2.eventually_nhds] with y a b h1 h2 h3 h4 h5
    have t := h_mem_2487.2 c p₀ _ β hc a (by rw [b]; exact h1)
    rw [b] at t
    obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := (t1 σ J J' G G' P Z ε hP pj).2.2 p₀ y β h2.1.1 h1
    rw [t, mem_subfield_of_algebraic_sequence, mul_assoc, ← eval_sum_elim_eq_algebra_map_mul _ _ _ (fderiv_assembled_family h3)]
    congr 2
    ext a b
    exact fderiv_local_analytic_factorization (u1 b.1) (h3 b.1) (h4 b.1) ((h5 b.1).mono fun _ h => h b.2) _

end ProjectiveVarieties_1.centralizes_rational_vector

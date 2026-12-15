import P.MatrixMeasureMulLe_M94434
import P.HeightGrowthBoundsMono_M77963
import P.WeightedProductPosAndBound_M69756
import P.LocalOrbitComparison_M84186
import P.MatrixBoundsOfEntrywiseApprox_M26085

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PolynomialMethods.AnalyticCoordinates
open Matrix MvPolynomial finite_scale_index finite_scale_index.IsHypersurfacePresentation adjoint_mem_and_neg_eigenvalue Filter Topology K

open Finsupp in
theorem polynomial_relation_of_bounded_coefficients {σ : Type} {b c R : ℕ} {ζ : ℂ}
    (q : ∀ z : ℂ, is_dependent_over_set b z → ∃ q : Polynomial ℚ, q.natDegree ≤ c ∧ (∀ i, is_dependent_over_set c (q.coeff i)) ∧ Polynomial.aeval ζ q = z)
    (l : c + b ≤ R) (l' : c.factorial * c ≤ R) {G : MvPolynomial σ ℂ} (h : ZeroFreePolydisc b G) : complex_polynomial_condition_2 ![ζ] R ((c.factorial : ℂ) • G) := by
  choose Q bracket_quadratic_form_le definable_formula_exists_arrays eva_104 using fun m => q _ (h.2 m)
  choose w tez_100 twm_100 using fun t : (σ →₀ ℕ) × ℕ => PadicComplexRealization.exists_common_denominator box_parametrization_principle.arithmetic_valuation_condition_holds (definable_formula_exists_arrays t.1 t.2)
  refine ⟨∑ t ∈ G.support ×ˢ Finset.range (c + 1), monomial (Finsupp.single (.inl 0) t.2 + mapDomain .inr t.1) (w t),
    PadicComplexRealization.exists_uniform_sum_complexity_bound (fun t t' e => ?_) (fun t u => ?_) fun t => (tez_100 t).trans (Nat.cast_le.2 l'), ?_⟩
  · have n : ∀ m : σ →₀ ℕ, mapDomain Sum.inr m (.inl (0 : Fin 1)) = 0 := fun m => mapDomain_notin_range _ _ (by simp)
    have e2 : t.2 = t'.2 := by simpa [n] using DFunLike.congr_fun e (.inl 0)
    simp only [e2, add_right_inj] at e
    exact Prod.ext (mapDomain_injective Sum.inr_injective e) e2
  · rw [sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), sum_single_index rfl, sum_mapDomain_index_inj Sum.inr_injective]
    exact (add_le_add (Finset.mem_range_succ_iff.1 (Finset.mem_product.1 u).2)
      ((le_totalDegree (Finset.mem_product.1 u).1).trans h.1)).trans l
  rw [map_sum, Finset.sum_product]
  refine ((congrArg _ G.as_sum).trans Finset.smul_sum).trans (Finset.sum_congr rfl fun m _ => ?_)
  rw [smul_monomial, ← eva_104 m, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (bracket_quadratic_form_le m)), Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [aeval_monomial, prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), prod_single_index (by exact pow_zero _),
    prod_mapDomain_index_inj Sum.inr_injective, eq_intCast, ← map_intCast (C : ℂ →+* MvPolynomial σ ℂ), twm_100, monomial_eq,
    smul_eq_mul, Rat.smul_def, ← mul_assoc, C_mul, C_pow, mul_assoc]
  rfl
theorem multivariate_polynomial_identity_17 : uniform_complex_parameter_and_scaling := fun R B => by
  obtain ⟨-, -, ζ, z, -, -, q, -⟩ := box_parametrization_principle.exists_bounded_conjugate_fields R {z | is_dependent_over_set R z} B fun _ h => h
  have k := fun r (P : MvPolynomial (Fin r) ℂ) => polynomial_relation_of_bounded_coefficients (G := P) q (NumberFieldPolynomials_5.ad B le_rfl (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl)) (R := A 2 R) (by
    obtain ⟨c, e⟩ := Nat.exists_eq_add_of_le' (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations (j := 1) B (by decide : 2 ≤ 65536))
    refine le_trans ?_ (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B le_rfl le_rfl)
    rw [e, pow_succ]
    refine Nat.mul_le_mul_right _ ?_
    clear e
    induction c with
    | zero => decide
    | succ c h => rw [Nat.factorial_succ, pow_succ']; exact Nat.mul_le_mul_left _ (h.trans (Nat.pow_le_pow_left (by omega) _)))
  refine ⟨ζ, _, z, Nat.factorial_pos _, NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero B le_rfl, k, fun r S d p m p' e => d () p () p' (fun P Q u v => ?_) m⟩
  have f := fun {P} => PadicComplexRealization.zero_free_polydisc_rename_2 (K := ℂ) (P := P) (f := (Prod.fst : Fin r × Unit → _)) (le_trans (by decide) B) Prod.fst_injective
  have := e _ (integral_lattice_functional_subadditive (complex_polynomial_condition_sub (k r _ (f u)) (k r _ (f v))) (NumberFieldPolynomials_5.ad B le_rfl le_rfl))
  simp only [map_sub, smul_eval, eval_rename, sub_eq_zero, mul_right_inj' (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _) : (_ : ℂ) ≠ 0)] at this
  exact this

theorem val_of_cross_mul (F S) : prime_field_principle_of_valuation F S := fun g nm D M R sd l b lb y ⟨cm, ay⟩ => by
  replace sd := multivariate_polynomial_condition_29.height_growth_bounds_mono_1 sd lb
  replace l : Ari_100 M b := ⟨l.1, l.2.1, l.2.2.trans lb⟩
  have z : exists_positive_trace_ratio (0 : transform_compatible D.n ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
  have d := nm.transfer_invariant_valuation_predicate D D 0 y M M b sd sd l l (fun _ _ => PadicComplexRealization.complexity_bound_of_small_int (n := 0) (l.1.trans_le l.2.2) zero_le_one Int.cast_zero.symm) ay
    ⟨fun x => by simp, ⟨by rw [z, Matrix.mul_zero], cm.2⟩, fun x _ => by rw [z, zero_mulVec, zero_add]; exact cm.1⟩
  simp only [z, zero_mulVec, zero_add] at d
  have r := (nm.nm D M b sd l).r
  have B : ContainsSpecialLinear_1 (F b) := sd.1.trans (J.id_le_prime_power_window g b)
  have n := ((S.C D).base M l.1 l.2.1).1.model.ne y cm.1
  obtain ⟨i, i0⟩ := Function.ne_iff.1 n
  generalize (S.C D).θ M = θ at *
  have := box_parametrization_principle.number_field_valuation_condition_holds_6.coordinate_row_pairing B
  have : ScaleDominates (coordinate_row_pairing B) ((S.C D).r M) 0 := ⟨r⟩
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := coordinate_row_pairing B) d).comp
  have e : bounded_automorphy_condition (A 9 (F b)) fun x : V _ => x i = 1 ∧ ∃ a, joint_value_condition D.X θ (fun _ => θ y) (a, x) := quotient_mem_of_not_exceptional (coordinate_row_pairing B) 9
  refine ⟨n, _, inv_ne_zero i0, fun j => AckermannBounds_1.is_dependent_over_set_mono_1 (((multivariate_polynomial_condition_29.exists_parameter_and_card_bound (NumberFieldPolynomials_5.exi_138 B) (o097893 (coordinate_row_pairing B) _ 9) e (x := (θ y i)⁻¹ • θ y)
    ⟨inv_mul_cancel₀ i0, _, y, cm.1, 1, _, one_ne_zero, inv_ne_zero i0, rfl⟩).2 ((Set.countable_singleton ((θ y i)⁻¹ • θ y)).mono ?_)).1 (j, ()))
    (NumberFieldPolynomials_5.iterate_bound_add.trans_le (NumberFieldPolynomials_5.auxiliary_value_le_iteration_bound g (by decide)))⟩
  rintro _ ⟨u, _, _, -, _, t, -, -, ⟨⟩⟩
  exact congrArg (· • θ y) (eq_inv_of_mul_eq_one_left u)

variable {D : IsHypersurfacePresentation} {M k r : ℕ} {θ : complex_coordinate_condition D.n ℝ → V r}
theorem differential_height_of_parametrization (lv : finite_scale_index.F.CanonicalHeights_1) (h : analytic_matrix_data.AnalyticParametrization M k θ) : RationalBoxApproximation.DifferentialHeightData D M θ k := ⟨h.2.1, fun j f => ⟨h.2.2.2.2 j f, fun ⟨P, p, e⟩ =>
  ⟨((h.1.choose_spec.1.full.choose_spec.2 j f).2 ⟨P, p, e⟩).1, fun γ a y u => by
    rw [e _ ((((lv D M).1 γ).1 a).1.2.le ⟨y, u, rfl⟩), e y u, pow_mul, ← is_admissible_matrix.homogeneous_ideal_vanishes_smul p]
    exact congrArg (eval · P) (_root_.funext fun i => (h.2.2.1 i).2 γ a y u)⟩⟩⟩
theorem derivative_chart_column (c : holds_after_finite_extension.HomogeneousConePresentation D) {f y} (m : D.DifferentiablePointGerm f) (u : y ∈ D.X) (p) :
    W.deriv_eval_eq_sum_linear_coeff_mul_deriv D (c.B.col p) f y = fderiv ℂ (fun v => f (c.pt v)) (c.cd y) (Pi.single p 1) := by
  obtain ⟨a, -, e⟩ := c.bij.2 y u
  have i : Set.InjOn (D.co D.y₀) D.X := fun x v x' v' q => (c.bij.2 x v).2.1.symm.trans ((congrArg c.pt (c.op.2.2.2.1
    ((c.bij.2 x v).2.2.trans (q.trans (c.bij.2 x' v').2.2.symm)))).trans (c.bij.2 x' v').2.1)
  rw [← (((analytic_on_complex_ball.P.pull_differentiable_germ_iff c).1 m).differentiableAt (c.op.1.mem_nhds a)).lineDeriv_eq_fderiv]
  refine EventuallyEq.deriv_eq (((show Tendsto (fun s : ℂ => c.cd y + s • (Pi.single p 1 : Fin c.N → ℂ)) (𝓝 0) (𝓝 (c.cd y)) from
    Continuous.tendsto' (by fun_prop) _ _ (by simp)).eventually (c.op.1.mem_nhds a)).mono fun s v => congrArg f ?_)
  obtain ⟨x, w⟩ := c.bij.1 _ v
  rw [← i.leftInvOn_invFunOn x, ← (c.bij.2 _ x).2.2, w, mulVec_add, mulVec_smul, mulVec_single_one, e]
theorem polynomial_bound_of_canonical_heights_1 (lv : finite_scale_index.F.CanonicalHeights_1) (wz : fib_100.analytic_mv_polynomial_condition) (F S) : polynomial_specialization_condition_97 F S := fun g nm wo exists_ring_realization_of_stabilizer va D M R sd l c k shifted_commutator_sandwich_eq_zero bs => by
  have b := ((S.C D).base M l.1 l.2.1).1
  have e : c.N = W.differential_anticommutes_with_action D := (wz D M _ _ _ l.1 l.2.1 b c _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients).1.trans finite_scale_index.is_adjoint_weight_basis.PolynomialRelations_8.differential_at_base_point
  have r := J.id_le_prime_power_window g
  have h := fun β => wo D R (exists_ring_realization_of_stabilizer D R sd).1 (exists_ring_realization_of_stabilizer D R sd).2 (F (F R)) ((r _).trans (r _)) M k _ _ β ⟨l.1, l.2.1, l.2.2.trans ((r _).trans (r _))⟩
    ((NumberFieldPolynomials_5.ad (j := 8) (sd.1.trans (r R)) (NumberFieldPolynomials_5.polynomial_sum_range_bound (shifted_commutator_sandwich_eq_zero.trans (r R))) (NumberFieldPolynomials_5.polynomial_sum_range_bound (nm.nm D M R sd l).r)).trans (g.le _)) ⟨bs.2.2.2.1, differential_height_of_parametrization lv bs⟩
    fun x u => va D M R sd l x (((r _).trans (r _)).trans u)
  have p := fun i y u => derivative_chart_column c (y := y) (b.integral_of_derivation_valuation_bounds i).1 u
  obtain ⟨N, B, Ω, pt, cd, op, h1, h2, h3, h4⟩ := c
  obtain rfl : N = W.differential_anticommutes_with_action D := e
  obtain ⟨t, P, t0, q⟩ := h B.col ⟨mulVec_injective_iff.1 op.2.2.2.1, fun i => congrArg (·.col i) op.2.2.2.2⟩
  refine ⟨t, P, t0, fun I => ⟨(q I).1, fun m => AckermannBounds_1.is_dependent_over_set_mono_1 ((q I).2.1 m) ?_, fun y u => Eq.trans (congrArg (fun A => det A ^ k)
    (congrArg of (_root_.funext fun j => congrArg _ (_root_.funext fun i => (p (I j) y u i).symm)))) ((q I).2.2 y u)⟩⟩
  exact ((J.graded_generators_iterate g).mono (J.iterate_le_succ_level g (a := 2) (b := 99) (by decide) R)).trans (J.iterate_le_succ_level (J.graded_generators_iterate g) (a := 2) (b := 99) (by decide) R)

end PolynomialMethods.AnalyticCoordinates

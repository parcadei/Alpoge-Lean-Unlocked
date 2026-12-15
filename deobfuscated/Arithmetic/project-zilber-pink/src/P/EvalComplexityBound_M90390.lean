import P.NaturalScalarFamilyCondition_M44486
import P.IsIntegralOfPrimeLocalTests_M85110
import P.NormKroneckerEqMul_M77653
set_option autoImplicit false
noncomputable section

namespace finite_scale_index.idempotent_component_hom.Q
open Matrix Complex Filter Topology Asymptotics Metric
open multivariate_polynomial_analytic_hypothesis (valuation_neighborhood_condition)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
open finite_scale_index.fib_100 (exists_auxiliary_polynomial_degree_bound conjugate_period_lattice_trans is_symm_congr conjugate_period_lattice_refl conjugate_period_lattice_mul)
open finite_scale_index.fib_100.ContinuousAnalyticMaps_1 (tendsto_diagonal_of_uniform)
open weight_submonoid.P (differential_matrix_relation det_scaled_derivations tripotent_decomposition_auxiliary coordinate_decomposition coordinate_factor_identity)
open SiegelGeometry (HomogeneousEliminationData)
variable {N m : ℕ} {φ ψ : (Fin N → ℂ) → ℂ} {v : Fin N → ℂ}

theorem is_big_o_finset_sum {A E ι : Type} [Fintype ι] [SeminormedAddCommGroup E] {l : Filter A} {f : ι → A → E} {g : A → ℝ}
    (h : ∀ i, f i =O[l] g) : (fun w => ∑ i, f i w) =O[l] g :=
  (IsBigO.sum fun i _ => h i).congr_left fun _ => Finset.sum_apply _ _ _
def algebraic_valuation_subring (φ : (Fin N → ℂ) → ℂ) (v : Fin N → ℂ) (m : ℕ) : Prop := φ =O[𝓝 v] fun w => ‖w - v‖ ^ m
theorem algebraic_valuation_subring.mul (h : algebraic_valuation_subring φ v m) (c : ContinuousAt ψ v) : algebraic_valuation_subring (fun w => ψ w * φ w) v m :=
  ((c.tendsto.isBigO_one ℝ).mul h).congr_right fun _ => one_mul _
theorem algebraic_valuation_subring.hol_100 (h : algebraic_valuation_subring (fun w => ψ w * φ w) v m) (c : ContinuousAt ψ v) (n : ψ v ≠ 0) : algebraic_valuation_subring φ v m :=
  (h.mul (c.inv₀ n)).congr' ((c.eventually_ne n).mono fun _ z => inv_mul_cancel_left₀ z _) .rfl
theorem algebraic_valuation_subring.derivation_place_of_computable_pred (h : algebraic_valuation_subring φ v (m + 1)) : algebraic_valuation_subring φ v m := h.trans (((isBigO_refl (fun w => ‖w - v‖ ^ m) _).mul
  ((by fun_prop : ContinuousAt (fun w => ‖w - v‖) v).tendsto.isBigO_one ℝ)).congr (fun _ => (pow_succ _ _).symm) fun _ => mul_one _)
theorem exists_local_power_bound (a : AnalyticAt ℂ φ v) {E : Type} [NormedAddCommGroup E] {g : (Fin N → ℂ) → E}
    (h : g =O[𝓝 v] fun w => ‖w - v‖ ^ m) : ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ w ∈ ball v r, DifferentiableAt ℂ φ w ∧
      ∀ ρ, ‖w - v‖ ≤ ρ → ‖g w‖ ≤ C * ρ ^ m := by
  obtain ⟨C, C0, h⟩ := h.exists_pos
  obtain ⟨r, tendsto_inv_pow_at_top_zero, b⟩ := Metric.eventually_nhds_iff_ball.1 (h.bound.and a.eventually_analyticAt)
  exact ⟨r, C, tendsto_inv_pow_at_top_zero, C0, fun w q => ⟨(b w q).2.differentiableAt, fun ρ l => (b w q).1.trans (mul_le_mul_of_nonneg_left
    ((norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) ((norm_norm _).trans_le l) m)) C0.le)⟩⟩
theorem vanishing_and_partial_derivatives (a : AnalyticAt ℂ φ v) :
    algebraic_valuation_subring φ v (m + 1) ↔ φ v = 0 ∧ ∀ i, algebraic_valuation_subring (fun w => fderiv ℂ φ w (Pi.single i 1)) v m := by
  refine ⟨fun h => ⟨h.eq_zero_imp.self_of_nhds (by simp), fun i => ?_⟩, fun ⟨z, h⟩ => ?_⟩
  · obtain ⟨r, C, tendsto_inv_pow_at_top_zero, C0, b⟩ := exists_local_power_bound a h
    refine .of_bound (2 * C * 2 ^ (m + 1)) (mem_of_superset (ball_mem_nhds v (half_pos tendsto_inv_pow_at_top_zero)) fun w q => ?_)
    refine ((fderiv ℂ φ w).le_opNorm _).trans ?_
    rw [Pi.norm_single, norm_one, mul_one, norm_pow, norm_norm]
    refine ge_of_tendsto (((by fun_prop : Continuous fun ρ : ℝ => 2 * C * 2 ^ (m + 1) * ρ ^ m).tendsto ‖w - v‖).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi ‖w - v‖))) (mem_of_superset (Ioo_mem_nhdsGT (mem_ball_iff_norm.1 q)) fun ρ l => ?_)
    have family_projection_1 := (norm_nonneg _).trans_lt l.1
    have s : ∀ u ∈ ball w ρ, ‖u - v‖ ≤ 2 * ρ := fun u e => by
      linarith [norm_sub_le_norm_sub_add_norm_sub u w v, mem_ball_iff_norm.1 e, l.1]
    have t := fun u e => b u (mem_ball_iff_norm.2 ((s u e).trans_lt (by linarith [l.2])))
    refine (norm_fderiv_le_div_of_mapsTo_ball (fun u e => (t u e).1.differentiableWithinAt) (fun u e =>
      mem_closedBall_iff_norm.2 (norm_sub_le_of_le ((t u e).2 _ (s u e)) ((t w (mem_ball_self family_projection_1)).2 _
        (s w (mem_ball_self family_projection_1))))) family_projection_1).trans_eq ?_
    field_simp
    ring
  · have : fderiv ℂ φ =O[𝓝 v] fun w => ‖w - v‖ ^ m := (IsBigO.of_norm_le (g := fun w => ∑ i, ‖fderiv ℂ φ w (Pi.single i 1)‖)
      fun w => ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun u => by
        conv_lhs => rw [pi_eq_sum_univ' u, map_sum]
        rw [Finset.sum_mul]
        exact norm_sum_le_of_le _ fun i _ => by
          rw [map_smul, norm_smul, mul_comm]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (norm_nonneg _)).trans
      (is_big_o_finset_sum fun i => (h i).norm_left)
    obtain ⟨r, C, tendsto_inv_pow_at_top_zero, C0, b⟩ := exists_local_power_bound a this
    refine .of_bound C (mem_of_superset (ball_mem_nhds v tendsto_inv_pow_at_top_zero) fun w q => ?_)
    have s := closedBall_subset_ball (x := v) (mem_ball_iff_norm.1 q)
    have := (convex_closedBall v ‖w - v‖).norm_image_sub_le_of_norm_fderiv_le (fun u e => (b u (s e)).1)
      (fun u e => (b u (s e)).2 _ (mem_closedBall_iff_norm.1 e)) (mem_closedBall_self (norm_nonneg _))
      (mem_closedBall_iff_norm.2 le_rfl)
    rw [z, sub_zero, mul_assoc, ← pow_succ] at this
    exact this.trans_eq (by rw [norm_pow, norm_norm])

variable {D : IsHypersurfacePresentation} (c : HomogeneousConePresentation D) (hc : Lie.bounded_convex_lie_chart_laws) (ce : Lie.matrix_extension_property) {f : complex_coordinate_condition D.n ℝ → ℂ} {v : Fin c.N → ℂ}
include hc ce in
theorem valuation_lt_one_iff_limit_zero (h : v ∈ c.Ω) : valuation_neighborhood_condition D f (c.pt v) m ↔ algebraic_valuation_subring (fun w => f (c.pt w)) v m := by
  obtain ⟨x, e⟩ := c.bij.1 v h
  refine ⟨fun o => (o.comp_tendsto (tendsto_nhdsWithin_iff.2 ⟨(c.ana_103.1 v h).continuousAt, (c.op.1.eventually_mem h).mono
    fun w q => (c.bij.1 w q).1⟩)).trans ((c.ana_103.1 v h).differentiableAt.isBigO_sub.norm_norm.pow m), fun o => ?_⟩
  obtain ⟨F, -, hF⟩ := holds_after_finite_extension.AnalyticMap_3.left c
  have d := ((holds_after_finite_extension.AnalyticDifferentiation_5.polynomial_expression_bound_map_of_monomials (F.restrictScalars ℝ) _).comp (holds_after_finite_extension.AnalyticDifferentiation_5.analytic_at_symmetric_coordinate hc ce (mem_connectedComponentIn D.mem)
    x)).differentiableAt.isBigO_sub.norm_norm.pow m
  have t := (c.ana_103.2 _ x).tendsto
  rw [e] at t
  exact ((o.comp_tendsto t).congr' (eventually_mem_nhdsWithin.mono fun y q => congrArg f (c.bij.2 y q).2.1)
    (eventually_mem_nhdsWithin.mono fun y q => congrArg₂ (‖· - ·‖ ^ m) (hF y q).symm ((hF _ x).trans e).symm)).trans
      (d.mono nhdsWithin_le_nhds)
theorem analytic_condition_of_matrix_extension (hc : Lie.bounded_convex_lie_chart_laws) (ce : Lie.matrix_extension_property) : analytic_prime_condition_6 := ⟨fun _ c _ _ h _ => valuation_lt_one_iff_limit_zero c hc ce h, fun _ _ _ _ => vanishing_and_partial_derivatives⟩

def eval_complexity_bound (f : complex_coordinate_condition D.n ℝ → ℂ) (w : Fin c.N → ℂ) : Fin (c.N + 1) → ℂ :=
  Fin.cons (f (c.pt w)) fun p => fderiv ℂ (fun v => f (c.pt v)) w (Pi.single p 1)
variable {c} {G : Fin (c.N + 1) → complex_coordinate_condition D.n ℝ → ℂ}
theorem continuous_at_coordinate_eval (a : AnalyticAt ℂ (fun v => f (c.pt v)) v) (b : Fin (c.N + 1)) : ContinuousAt (fun w => eval_complexity_bound c f w b) v :=
  Fin.cases a.continuousAt (fun _ => a.fderiv.continuousAt.clm_apply continuousAt_const) b
theorem eval_det_eq_det_eval (h : v ∈ c.Ω) : exists_auxiliary_polynomial_degree_bound c G (c.pt v) = (of fun i => eval_complexity_bound c (G i) v).det := by
  rw [exists_auxiliary_polynomial_degree_bound, (c.bij.1 v h).2]; rfl
theorem eval_cramer_eq_cramer_eval (h : v ∈ c.Ω) (a : Fin (c.N + 1)) :
    exists_auxiliary_polynomial_degree_bound c (Function.update G a f) (c.pt v) = (of fun i => eval_complexity_bound c (G i) v)ᵀ.cramer (eval_complexity_bound c f v) a := by
  rw [eval_det_eq_det_eval h, cramer_transpose_apply]
  exact congrArg det (Function.comp_update (eval_complexity_bound c · v) G a f)
variable (h : v ∈ c.Ω) (a : AnalyticAt ℂ (fun v => f (c.pt v)) v) (b : ∀ i, AnalyticAt ℂ (fun v => G i (c.pt v)) v)
include h a b
theorem updated_polynomial_valuation_bound (o : algebraic_valuation_subring (fun w => f (c.pt w)) v (m + 1)) (i : Fin (c.N + 1)) :
    algebraic_valuation_subring (fun w => exists_auxiliary_polynomial_degree_bound c (Function.update G i f) (c.pt w)) v m := by
  have k : ContinuousAt (fun w => (of fun i => eval_complexity_bound c (G i) w)ᵀ.adjugate) v := (continuous_id.matrix_adjugate).continuousAt.comp
    (continuousAt_pi.2 fun j => continuousAt_pi.2 fun i => continuous_at_coordinate_eval (b i) j)
  exact (is_big_o_finset_sum fun j => algebraic_valuation_subring.mul (φ := fun w => eval_complexity_bound c f w j) (Fin.cases o.derivation_place_of_computable_pred ((vanishing_and_partial_derivatives a).1 o).2 j)
    (continuousAt_pi.1 (continuousAt_pi.1 k i) j)).congr' ((c.op.1.eventually_mem h).mono fun w q =>
      ((eval_cramer_eq_cramer_eval q i).trans (congrFun (cramer_eq_adjugate_mulVec _ _) i)).symm) .rfl
theorem valuation_subring_succ (z : f (c.pt v) = 0) (n : exists_auxiliary_polynomial_degree_bound c G (c.pt v) ≠ 0) (o : ∀ i, algebraic_valuation_subring (fun w => exists_auxiliary_polynomial_degree_bound c (Function.update G i f) (c.pt w)) v m) :
    algebraic_valuation_subring (fun w => f (c.pt w)) v (m + 1) := (vanishing_and_partial_derivatives a).2 ⟨z, fun p => algebraic_valuation_subring.hol_100 (ψ := fun w => (of fun i => eval_complexity_bound c (G i) w)ᵀ.det)
  ((is_big_o_finset_sum fun i => (o i).mul (continuous_at_coordinate_eval (b i) p.succ)).congr' ((c.op.1.eventually_mem h).mono
    fun w q => (Finset.sum_congr rfl fun i _ => congrArg (eval_complexity_bound c (G i) w p.succ * ·) (eval_cramer_eq_cramer_eval q i)).trans
      (congrFun (mulVec_cramer (of fun i => eval_complexity_bound c (G i) w)ᵀ (eval_complexity_bound c f w)) p.succ)) .rfl)
  ((continuous_id.matrix_det).continuousAt.comp (continuousAt_pi.2 fun j => continuousAt_pi.2 fun i => continuous_at_coordinate_eval (b i) j))
  (((det_transpose _).trans (eval_det_eq_det_eval h).symm).trans_ne n)⟩

omit h a b in
theorem submodule_estimate_of_analytic_bounds (hc : Lie.bounded_convex_lie_chart_laws) (ce : Lie.matrix_extension_property) (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (dyadic_quadratic_valuation_bound : holds_after_finite_extension.uniform_valuative_condition) (wo : holds_after_finite_extension.analytic_regularity_3) (wz : fib_100.analytic_mv_polynomial_condition)
    (analytic_comparison_of_trace : fib_100.analytic_condition_on_polynomials) : uniform_projective_property := by
  intro D C σ y y' u N m w ι F F' p d unit_equation_ratio_height_le mk
  obtain ⟨c, -⟩ := matrix_reduction_of_auxiliary_bounds D
  obtain ⟨-, -, -, -, integral_of_derivation_valuation_bounds⟩ := dyadic_quadratic_valuation_bound D c
  have B := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨k, wt⟩ := B.full
  have aeval_mem_span_of_quotient_span : ∀ i, D.OrthogonalTripotentDecomposition N k fun x => C.θ 3 x i := fun i => ⟨B.integral_of_derivation_valuation_bounds i, fun γ g => (coordinate_decomposition wt i).2 γ (fib_100.generated_le_of_subset d g)⟩
  obtain ⟨hy, hy', -⟩ := C.wf _ _ _ _ mk
  obtain ⟨v, h, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = y := ⟨_, (c.bij.2 y hy).1, (c.bij.2 y hy).2.1⟩
  obtain ⟨v', h', rfl⟩ : ∃ v ∈ c.Ω, c.pt v = y' := ⟨_, (c.bij.2 y' hy').1, (c.bij.2 y' hy').2.1⟩
  induction m generalizing w ι with
  | zero => exact fun exists_valuation_comparison_family _ _ i _ => (valuation_lt_one_iff_limit_zero c hc ce h').2 ((((integral_of_derivation_valuation_bounds _).1 (exists_valuation_comparison_family i).2.1.1 _ h').continuousAt.tendsto.isBigO_one
      ℝ).congr_right fun _ => (pow_zero _).symm)
  | succ m ih =>
    intro exists_valuation_comparison_family ne par i o
    let G : (ι → complex_coordinate_condition D.n ℝ → ℂ) → ι × Fin (C.r 3) → complex_coordinate_condition D.n ℝ → ℂ := fun F q x => F q.1 x * C.θ 3 x q.2
    have invariant_eq_prod_one_sub_sq : ∀ q, D.OrthogonalTripotentDecomposition N (w + k) (G F q) ∧ D.OrthogonalTripotentDecomposition N (w + k) (G F' q) := fun q =>
      ⟨Z.Ari_100.tripotent_decomposition_mul (exists_valuation_comparison_family _).1 (aeval_mem_span_of_quotient_span _), Z.Ari_100.tripotent_decomposition_mul (exists_valuation_comparison_family _).2 (aeval_mem_span_of_quotient_span _)⟩
    have nz : ∀ F : ι → complex_coordinate_condition D.n ℝ → ℂ, (∀ i, D.OrthogonalTripotentDecomposition N w (F i)) → ∀ x ∈ D.X, ∀ j, F j x ≠ 0 → ∃ J, exists_auxiliary_polynomial_degree_bound c (G F ∘ J) x ≠ 0 :=
      fun F a x hx j n => let ⟨I, e⟩ := (wz D 3 _ _ _ three_pos dvd_rfl B c x hx).2
        ⟨fun l => (j, I l), (det_scaled_derivations c hc ce cn hx (a j).1.1 fun l => (B.integral_of_derivation_valuation_bounds (I l)).1).trans_ne
          (mul_ne_zero (pow_ne_zero _ n) e)⟩
    have gp : ∀ x x', C.conjugate_orbit_condition σ u N x x' → HomogeneousEliminationData (fun J => σ (exists_auxiliary_polynomial_degree_bound c (G F ∘ J) x)) fun J => exists_auxiliary_polynomial_degree_bound c (G F' ∘ J) x' := by
      rintro x x' ⟨u', q, g⟩
      obtain ⟨hx, hx', -⟩ := C.wf _ _ _ _ q
      obtain ⟨j, n⟩ := ne x hx
      obtain ⟨s, s0, e⟩ := par x x' ⟨u', q, g⟩
      obtain ⟨I, hI⟩ := nz F (fun i => (exists_valuation_comparison_family i).1) x hx j n
      obtain ⟨I', hI'⟩ := nz F' (fun i => (exists_valuation_comparison_family i).2) x' hx' j ((congrFun e j).trans_ne
        (mul_ne_zero s0 ((map_ne_zero σ).2 n)))
      have := coordinate_factor_identity (analytic_comparison_of_trace D C c σ x x' u' N _ _ _ _ p d q invariant_eq_prod_one_sub_sq fun z z' ⟨t, a, b⟩ => by
        obtain ⟨s, s0, e⟩ := par z z' ⟨t, a, conjugate_period_lattice_trans b g⟩
        obtain ⟨-, -, s', s1, e'⟩ := (C.ex 3 σ three_pos dvd_rfl unit_equation_ratio_height_le).2 z z' t a (C.wf _ _ _ _ a).2.2.1
        exact ⟨s * s', mul_ne_zero s0 s1, funext fun l => (congrArg₂ (· * ·) (congrFun e l.1) (congrFun e' l.2)).trans
          ((mul_mul_mul_comm _ _ _ _).trans (congrArg _ (map_mul σ _ _).symm))⟩) hI
        (div_mul_cancel₀ _ ((map_ne_zero σ).2 hI)).symm
      exact ⟨_, left_ne_zero_of_mul ((this I').symm.trans_ne hI'), funext this⟩
    obtain ⟨s, s0, e⟩ := par _ _ ⟨u, mk, conjugate_period_lattice_refl⟩
    obtain ⟨j, n⟩ := ne _ hy
    obtain ⟨J, blo_104⟩ := nz F' (fun i => (exists_valuation_comparison_family i).2) _ hy' j ((congrFun e j).trans_ne (mul_ne_zero s0 ((map_ne_zero σ).2 n)))
    obtain ⟨l, padic_value_prime_zpow⟩ := Function.ne_iff.1 (B.model.ne _ hy')
    have t := fun l => (integral_of_derivation_valuation_bounds _).1 (B.integral_of_derivation_valuation_bounds l).1
    rw [valuation_lt_one_iff_limit_zero c hc ce h] at o
    refine (valuation_lt_one_iff_limit_zero c hc ce h').2 (algebraic_valuation_subring.hol_100 (((valuation_subring_succ (f := G F' (i, l)) (G := G F' ∘ J) h' ((integral_of_derivation_valuation_bounds _).1 (invariant_eq_prod_one_sub_sq _).2.1.1 _ h')
      (fun _ => (integral_of_derivation_valuation_bounds _).1 (invariant_eq_prod_one_sub_sq _).2.1.1 _ h') (mul_eq_zero_of_left ((congrFun e i).trans (mul_eq_zero_of_right s
        ((map_eq_zero σ).2 (o.eq_zero_imp.self_of_nhds (by simp))))) _) blo_104 fun a => ?_).congr_left
          fun _ => mul_comm _ _)) (t l _ h').continuousAt padic_value_prime_zpow)
    rw [← Function.comp_update, ← valuation_lt_one_iff_limit_zero c hc ce h']
    refine ih _ _ (fun J => exists_auxiliary_polynomial_degree_bound c (G F ∘ J)) (fun J => exists_auxiliary_polynomial_degree_bound c (G F' ∘ J)) (fun J => ⟨tripotent_decomposition_auxiliary c wo fun _ => (invariant_eq_prod_one_sub_sq _).1,
      tripotent_decomposition_auxiliary c wo fun _ => (invariant_eq_prod_one_sub_sq _).2⟩) (fun x hx => (ne x hx).elim (nz F (fun i => (exists_valuation_comparison_family i).1) x hx)) gp _ ?_
    beta_reduce
    rw [valuation_lt_one_iff_limit_zero c hc ce h, Function.comp_update]
    exact updated_polynomial_valuation_bound (G := G F ∘ J) h ((integral_of_derivation_valuation_bounds _).1 (invariant_eq_prod_one_sub_sq _).1.1.1 _ h) (fun _ => (integral_of_derivation_valuation_bounds _).1 (invariant_eq_prod_one_sub_sq _).1.1.1 _ h)
      ((o.mul (t l _ h).continuousAt).congr_left fun _ => mul_comm _ _) a

end finite_scale_index.idempotent_component_hom.Q

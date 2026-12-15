import P.IsIntegralOfPrimeLocalTests_M62199
import P.TendstoOfCompletionFixed_M03592

set_option autoImplicit false
noncomputable section
open Filter Topology Metric Complex MeasureTheory Polynomial
open UniformSpace hiding ball
open scoped ContDiff InnerProductSpace
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector
namespace ProjectiveVarieties_1.centralizes_rational_vector
namespace adjoint_mem_and_neg_eigenvalue
section loc
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
theorem differential_operator_sub_1 {f g : E n → V} {y : E n} (p : DifferentiableAt ℝ f y) (q : DifferentiableAt ℝ g y) (k : Fin n) : exists_simple_lie_algebra_realization k (fun z => f z - g z) y = exists_simple_lie_algebra_realization k f y - exists_simple_lie_algebra_realization k g y := by
  rw [exists_simple_lie_algebra_realization, exists_simple_lie_algebra_realization, exists_simple_lie_algebra_realization, fderiv_fun_sub p q, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply]
  module
theorem realization_mem_kernel (B : V →L[ℂ] V) {f : E n → V} {y : E n} (p : DifferentiableAt ℝ f y) (z : ∀ᶠ x in 𝓝 y, B (f x) = 0) (k : Fin n) : B (exists_simple_lie_algebra_realization k f y) = 0 := by
  have e : ∀ v, B (fderiv ℝ f y v) = 0 := linear_map_fderiv_eq_zero_of_eventually B p z
  rw [exists_simple_lie_algebra_realization, map_smul, map_add, map_smul, e, e, smul_zero, add_zero, smul_zero]
variable [FiniteDimensional ℂ V] {G : ExteriorOperatorData n V}
theorem operator_relations_of_anticommutation (lift_compatibility_of_intertwining : adjoint_commutator_identity) (k l : Fin n) (v : V) : G.b l (G.b' k v) + G.b' k (G.b l v) = if l = k then v else 0 := by
  have h := DFunLike.congr_fun ((lift_compatibility_of_intertwining n V G).1 (exists_alg_equiv_of_fixed_values (derivation_eq_on_transcendence_basis l)) (Pi.single k 1)).2.1 v
  have e : (1 / 2 : ℂ) * (exists_alg_equiv_of_fixed_values (derivation_eq_on_transcendence_basis l) (Pi.single k 1 : E n) + I * exists_alg_equiv_of_fixed_values (derivation_eq_on_transcendence_basis l) (I • (Pi.single k 1 : E n))) = if l = k then 1 else 0 := by
    show (1 / 2 : ℂ) * (starRingEnd ℂ ((Pi.single k 1 : E n) l) + I * starRingEnd ℂ (I * (Pi.single k 1 : E n) l)) = _
    rw [Pi.single_apply]
    split_ifs
    · rw [mul_one, map_one, conj_I, mul_neg, I_mul_I]
      norm_num
    · rw [mul_zero, map_zero, mul_zero, add_zero, mul_zero]
  rw [e] at h
  refine h.trans ?_
  show (if l = k then (1 : ℂ) else 0) • v = _
  rw [ite_smul, one_smul, zero_smul]
theorem extension_coordinate_eq_1 (lift_compatibility_of_intertwining : adjoint_commutator_identity) {f : E n → V} {y : E n} (p : DifferentiableAt ℝ f y) (z : ∀ᶠ x in 𝓝 y, ∀ j, G.b' j (f x) = 0) (k : Fin n) : G.b' k (G.extend_finsupp_equiv f y) = exists_simple_lie_algebra_realization k f y := by
  have e : ∀ l, G.b' k (G.b l (exists_simple_lie_algebra_realization l f y)) = if l = k then exists_simple_lie_algebra_realization l f y else 0 := fun l => by
    have := operator_relations_of_anticommutation (G := G) lift_compatibility_of_intertwining k l (exists_simple_lie_algebra_realization l f y)
    rwa [realization_mem_kernel (G.b' k) p (z.mono fun _ h => h k), map_zero, zero_add] at this
  rw [ExteriorOperatorData.extend_finsupp_equiv, map_sum, Finset.sum_congr rfl fun l _ => e l, Finset.sum_ite_eq', if_pos (Finset.mem_univ k)]
variable {Z : CompactChartedSpace n} (K : ProjectiveImageCriterion G Z)
def reindex_sum_matrix (x : Z.M) : K.S →ₗ[ℂ] V := LinearMap.proj (R := ℂ) (φ := fun _ => V) x ∘ₗ K.ι
def transformed_chart_value (c : AnalyticLocalSection n Z.M) (y : E n) : K.S →ₗ[ℂ] V := (G.Γ (toP c y) : V →ₗ[ℂ] V) ∘ₗ reindex_sum_matrix K (c.symm y)
variable (H : ExtendedDifferentialHypotheses)
include H
theorem arithmeticAction_1 (s : K.S) : K.ι (K.P.N s) = (fun x => G.N (K.ι s x)) ∧ K.ι (K.P.h s) = fun x => G.h (K.ι s x) :=
  ⟨funext ((H.ContinuousDifferentiation n V G Z K).1 (fun _ => G.N) ((H.number_field_extension_property n V G Z).2.2.2.1 _ List.mem_cons_self) s),
    funext ((H.ContinuousDifferentiation n V G Z K).1 (fun _ => G.h) ((H.number_field_extension_property n V G Z).2.2.2.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)) s)⟩
theorem cont_diff_at_smul_fderiv_apply (s : K.S) {c : AnalyticLocalSection n Z.M} (h : differentiable_chart_transitions c) {y : E n} (m : y ∈ c.target) : ContDiffAt ℝ ∞ (G.rep (K.ι s) c) y :=
  (((H.D2 n V G Z).2.2.1 _ ((K.range _).1 ⟨s, rfl⟩)).2 c ((H.D1 n Z).1 c h).1 y m).1
theorem prime_power_move_estimate (s : K.S) {c : AnalyticLocalSection n Z.M} (h : differentiable_chart_transitions c) {y : E n} (m : y ∈ c.target) (j : Fin n) : G.b' j (G.rep (K.ι (thi_100 n 0 (K.P.N - K.P.h) s)) c y) = 0 := by
  obtain ⟨d1, -, d2, -⟩ := (H.number_field_extension_property n V G Z).2.1 c ((H.D1 n Z).1 c h).1 y m
  have d3 := ((H.number_field_extension_property n V G Z).2.2.1 c h y m).2.2.1
  have e : G.rep (K.ι (thi_100 n 0 (K.P.N - K.P.h) s)) c y = thi_100 n 0 (G.N - G.h) (G.rep (K.ι s) c y) := (matrix_intertwines_actions (transformed_chart_value K c y) (X := K.P.N - K.P.h) (Y := G.N - G.h) (fun s => by
    have a1 : G.rep (K.ι (K.P.N s)) c y = G.N (G.rep (K.ι s) c y) := by rw [(arithmeticAction_1 K H s).1, (d1 fun _ => G.N).2.1 (K.ι s), d3]
    have a2 : G.rep (K.ι (K.P.h s)) c y = G.h (G.rep (K.ι s) c y) := by rw [(arithmeticAction_1 K H s).2, (d1 fun _ => G.h).2.1 (K.ι s), d2]
    exact (map_sub (transformed_chart_value K c y) (K.P.N s) (K.P.h s)).trans (congrArg₂ (· - ·) a1 a2 :)) (Lagrange.basis (Finset.range (n + 1)) (prime_ideal_extension_step n) 0) s :)
  rw [e]
  refine ((H.coordinate_algebra_intermediate_integrality n V G).2.2.1 _).1 ?_ j
  have := ((H.A1 _ n (G.N - G.h)).2.2.1 (H.coordinate_algebra_intermediate_integrality n V G).1).1 0 0
  rw [if_pos rfl] at this
  exact (DFunLike.congr_fun this (G.rep (K.ι s) c y) :)
theorem shift (s : K.S) : K.P.disjoint_average_norm_dist_bounds (thi_100 n 0 (K.P.N - K.P.h) s) = thi_100 n 1 (K.P.N - K.P.h) (K.P.disjoint_average_norm_dist_bounds s) := by
  obtain ⟨-, -, -, -, -, -, -, -, tez_100, -, twm_100, -⟩ := H.vector_submodule_of_matrix K.S K.P ((H.finite_witnesses_for_derivation_defect_drop n V G Z).2 K).1.1
  have g : analytic_order_condition n (zpow_mul_mem_padic_int_iff (K.P.N - K.P.h)) := (aeval_to_linear_map _ _).trans (LinearMap.ext fun s => K.inj (funext fun x => by
    have := matrix_intertwines_actions (reindex_sum_matrix K x) (X := K.P.N - K.P.h) (Y := G.N - G.h) (fun s => (map_sub (reindex_sum_matrix K x) (K.P.N s) (K.P.h s)).trans
      (congrArg₂ (· - ·) (congrFun (arithmeticAction_1 K H s).1 x) (congrFun (arithmeticAction_1 K H s).2 x) :)) (Lagrange.nodal (Finset.range (n + 1)) (prime_ideal_extension_step n)) s
    rw [show aeval (G.N - G.h) (Lagrange.nodal (Finset.range (n + 1)) (prime_ideal_extension_step n)) = 0 from (H.coordinate_algebra_intermediate_integrality n V G).1] at this
    exact this.trans (congrFun (map_zero K.ι) x).symm))
  have w : DifferentialHeightData (zpow_mul_mem_padic_int_iff (K.P.N - K.P.h)) K.P.disjoint_average_norm_dist_bounds (-2) := by
    show (zpow_mul_mem_padic_int_iff K.P.N - zpow_mul_mem_padic_int_iff K.P.h) * K.P.disjoint_average_norm_dist_bounds - K.P.disjoint_average_norm_dist_bounds * (zpow_mul_mem_padic_int_iff K.P.N - zpow_mul_mem_padic_int_iff K.P.h) = _
    rw [sub_mul, mul_sub, sub_sub_sub_comm, show zpow_mul_mem_padic_int_iff K.P.N * K.P.disjoint_average_norm_dist_bounds - K.P.disjoint_average_norm_dist_bounds * zpow_mul_mem_padic_int_iff K.P.N = _ from tez_100, show zpow_mul_mem_padic_int_iff K.P.h * K.P.disjoint_average_norm_dist_bounds - K.P.disjoint_average_norm_dist_bounds * zpow_mul_mem_padic_int_iff K.P.h = _ from twm_100, ← sub_smul]
    exact congrArg (· • K.P.disjoint_average_norm_dist_bounds) (by norm_num : (-1 - 1 : ℂ) = -2)
  have := ((((H.A1 _ n _).2.2.1 g).2.2.2.2.2.2.1 _ w).2.1 0).symm
  rw [thi_100, thi_100, aeval_to_linear_map, aeval_to_linear_map] at this
  exact (DFunLike.congr_fun this s :)
theorem mab_100 {t : ℕ → K.S} {a : K.S} (h1 : Tendsto (fun p : ℕ × ℕ => t p.1 - t p.2) atTop (𝓝 0)) (h2 : Tendsto (fun j => K.P.disjoint_average_norm_dist_bounds (t j) - a) atTop (𝓝 0))
    {c : AnalyticLocalSection n Z.M} (h : differentiable_chart_transitions c) (ty : ∀ j, ∀ y ∈ c.target, ∀ k, G.b' k (G.rep (K.ι (t j)) c y) = 0) {y₀ : E n} (m : y₀ ∈ c.target) {f : E n → V}
    (hf : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ f y ∧ (∀ j, G.b' j (f y) = 0) ∧ G.extend_finsupp_equiv f y = G.rep (K.ι a) c y) :
    ∃ (U : Set (E n)) (F : E n → V), IsOpen U ∧ y₀ ∈ U ∧ U ⊆ c.target ∧ ContDiffOn ℝ ∞ F U ∧ (∀ j, IntegrableOn (fun y => ‖G.rep (K.ι (t j)) c y - F y‖ ^ 2) U) ∧
      Tendsto (fun j => ∫ y in U, ‖G.rep (K.ι (t j)) c y - F y‖ ^ 2) atTop (𝓝 0) := by
  have ht : ∀ᶠ y in 𝓝 y₀, y ∈ c.target := c.open_target.mem_nhds m
  obtain ⟨r, tendsto_inv_pow_at_top_zero, hr⟩ := Metric.eventually_nhds_iff_ball.1 (hf.and ht)
  obtain ⟨R, rfl⟩ : ∃ R, r = 3 * R := ⟨r / 3, by ring⟩
  have local_pair_relation : 0 < R := by linarith
  have s2 : closedBall y₀ (2 * R) ⊆ ball y₀ (3 * R) := closedBall_subset_ball (by linarith)
  have s1 : ball y₀ R ⊆ closedBall y₀ (2 * R) := ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  obtain ⟨C, -, hC⟩ := (H.MeasureContinuity_1 n V G Z K).2.2.1 c _ ((H.D1 n Z).1 c h).1 (isCompact_closedBall y₀ (2 * R)) fun y u => (hr _ (s2 u)).2
  have norm_sq_mul_pow_le_sum_of_squares : ∀ (s : K.S) (g : E n → V) (M : ℝ), (∀ y ∈ ball y₀ (2 * R), ‖g y‖ ≤ M * ‖G.rep (K.ι s) c y‖) → ∫ y in ball y₀ (2 * R), ‖g y‖ ^ 2 ≤ M ^ 2 * C * ‖s‖ ^ 2 := fun s g M l => by
    have co : ContinuousOn (fun y => ‖G.rep (K.ι s) c y‖ ^ 2) (closedBall y₀ (2 * R)) := fun y u => ((cont_diff_at_smul_fderiv_apply K H s h (hr _ (s2 u)).2).continuousAt.norm.pow 2).continuousWithinAt
    have i : IntegrableOn (fun y => ‖G.rep (K.ι s) c y‖ ^ 2) (closedBall y₀ (2 * R)) := co.integrableOn_compact (isCompact_closedBall _ _)
    rw [mul_assoc]
    exact (mono measurableSet_ball (i.mono_set ball_subset_closedBall) l).trans (mul_le_mul_of_nonneg_left
      ((setIntegral_mono_set i (.of_forall fun _ => sq_nonneg _) ball_subset_closedBall.eventuallyLE).trans (hC s).1) (sq_nonneg M))
  have cd : ∀ j, ∀ y ∈ ball y₀ (3 * R), ContDiffAt ℝ ∞ (fun y => G.rep (K.ι (t j)) c y - f y) y := fun j y u => (cont_diff_at_smul_fderiv_apply K H _ h (hr _ u).2).sub (hr _ u).1.1
  obtain ⟨w, tez_100, twm_100, M, analytic_tensor_entry⟩ := H.E7 n V y₀ R (fun j y => G.rep (K.ι (t j)) c y - f y) local_pair_relation (fun j y u => (cd j y u).contDiffWithinAt)
    (fun ε e => ((sq_le_sum_coeff_mul_sum_norm h1 (1 ^ 2 * C)).eventually (eventually_le_nhds e)).mono fun p l => (norm_sq_mul_pow_le_sum_of_squares (t p.1 - t p.2) _ 1 fun y _ => by
      rw [one_mul, sub_sub_sub_cancel_right]
      exact (congrArg norm (map_sub (transformed_chart_value K c y) (t p.1) (t p.2))).ge).trans l)
    fun k => squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun j => norm_sq_mul_pow_le_sum_of_squares (K.P.disjoint_average_norm_dist_bounds (t j) - a) _ ‖G.b' k‖ fun y u => by
      have u' := s2 (ball_subset_closedBall u)
      have p := (cont_diff_at_smul_fderiv_apply K H (t j) h (hr _ u').2).differentiableAt (by simp)
      have q := (hr _ u').1.1.differentiableAt (by simp)
      have nb : ∀ᶠ x in 𝓝 y, x ∈ ball y₀ (3 * R) := isOpen_ball.mem_nhds u'
      rw [differential_operator_sub_1 p q, ← extension_coordinate_eq_1 H.assemble_complex_blocks p (nb.mono fun x v => ty j x (hr _ v).2), ← extension_coordinate_eq_1 H.assemble_complex_blocks q (nb.mono fun x v => (hr _ v).1.2.1), (hr _ u').1.2.2,
        ← ((H.ContinuousDifferentiation n V G Z K).2.2.2.2.2.2.2.2 c (t j) h y (hr _ u').2).1, ← map_sub]
      exact ((G.b' k).le_opNorm _).trans_eq (congrArg (‖G.b' k‖ * ‖·‖) (map_sub (transformed_chart_value K c y) (K.P.disjoint_average_norm_dist_bounds (t j)) a).symm)) (sq_le_sum_coeff_mul_sum_norm h2 _)
  have : CompleteSpace V := FiniteDimensional.complete ℂ V
  have invariant_period_coefficient : ContDiffOn ℝ ∞ w (ball y₀ R) := (H.exists_preimage_of_mem_degree_zero (E n) V w _ isOpen_ball tez_100).restrict_scalars ℝ
  refine ⟨ball y₀ R, fun y => f y + w y, isOpen_ball, mem_ball_self local_pair_relation, fun y u => (hr _ (s2 (s1 u))).2,
    ContDiffOn.add (fun y u => (hr _ (s2 (s1 u))).1.1.contDiffWithinAt) invariant_period_coefficient, fun j => ?_, by simpa only [sub_sub] using twm_100⟩
  have co : ContinuousOn (fun y => G.rep (K.ι (t j)) c y - f y) (closedBall y₀ (2 * R)) := fun y u => (cd j y (s2 u)).continuousAt.continuousWithinAt
  simp only [← sub_sub]
  exact integrable_on_norm_sub_sq (isCompact_closedBall _ _) isOpen_ball s1 co invariant_period_coefficient.continuousOn analytic_tensor_entry
theorem local_sq_error_cutoff_estimate {t : ℕ → K.S} {c : AnalyticLocalSection n Z.M} (h : differentiable_chart_transitions c) {U A : Set (E n)} {F : E n → V} {χ : E n → ℝ} (o : IsOpen U) (s1 : A ⊆ U) (s2 : U ⊆ c.target) (residue_approximation_of_discrete_norm : supported_on A χ)
    (d : ContDiffOn ℝ ∞ F U) (i : ∀ j, IntegrableOn (fun y => ‖G.rep (K.ι (t j)) c y - F y‖ ^ 2) U)
    (l : Tendsto (fun j => ∫ y in U, ‖G.rep (K.ι (t j)) c y - F y‖ ^ 2) atTop (𝓝 0)) : ∃ (τ : ℕ → K.S) (s : K.S), Tendsto τ atTop (𝓝 s) ∧
      ∀ j x, K.ι (τ j) x = c.source.indicator (fun x => χ (c x)) x • K.ι (t j) x := by
  have sc := ((H.D1 n Z).1 c h).1
  have cartan_sum_bracket_generators : ∀ g : E n → V, ContDiffOn ℝ ∞ g U → supported_on A fun y => χ y • g y := fun g u =>
    (H.intermediate_field_property_2.2 n V A U g residue_approximation_of_discrete_norm.1 o s1 u).2 ℝ V (ContinuousLinearMap.lsmul ℝ ℝ) χ residue_approximation_of_discrete_norm
  have ex : ∀ g : E n → V, ContDiffOn ℝ ∞ g U → ∃ s, K.ι s = G.ext c fun y => χ y • g y := fun g u =>
    (K.range _).2 ((H.D2 n V G Z).2.2.2 c A _ sc (s1.trans s2) (cartan_sum_bracket_generators g u)).1
  have analytic_comparison_of_trace : ∀ j, ContDiffOn ℝ ∞ (fun y => G.rep (K.ι (t j)) c y - F y) U := fun j => ContDiffOn.sub (fun y u => (cont_diff_at_smul_fderiv_apply K H _ h (s2 u)).contDiffWithinAt) d
  obtain ⟨s, hs⟩ := ex F d
  choose τ hτ using fun j => ex _ (analytic_comparison_of_trace j)
  obtain ⟨C, -, hC⟩ := (H.MeasureContinuity_1 n V G Z K).2.2.1 c A sc residue_approximation_of_discrete_norm.1 (s1.trans s2)
  have z : Tendsto τ atTop (𝓝 0) := squeeze_zero_norm (fun j => (hC (τ j)).2 _ (cartan_sum_bracket_generators _ (analytic_comparison_of_trace j)) (hτ j)) (mat_100 residue_approximation_of_discrete_norm.1 o s1 residue_approximation_of_discrete_norm.2.1.continuous residue_approximation_of_discrete_norm.2.2 i l C)
  refine ⟨fun j => τ j + s, s, by simpa only [zero_add] using z.add_const s, fun j x => ?_⟩
  show K.ι (τ j + s) x = _
  rw [map_add, Pi.add_apply, hτ, hs, ExteriorOperatorData.ext, ExteriorOperatorData.ext]
  by_cases u : x ∈ c.source
  · rw [Set.indicator_of_mem u, Set.indicator_of_mem u, Set.indicator_of_mem u, ← map_add, ← smul_add, sub_add_cancel, ContinuousLinearMap.map_smul_of_tower,
      ← (((H.D2 n V G Z).1 (K.ι (t j)) x).2 c sc u).1]
  · rw [Set.indicator_of_notMem u, Set.indicator_of_notMem u, Set.indicator_of_notMem u, add_zero, zero_smul]
end loc
end adjoint_mem_and_neg_eigenvalue
open adjoint_mem_and_neg_eigenvalue

theorem weighted_reindex_of_closed : ExtendedDifferentialHypotheses → Regular_1 := fun H n V _ _ _ G Z K u a ⟨s, l1, exists_square_decomposition_of_quartic⟩ e1 e2 hl => by
  have t1 : Tendsto (fun j => ((thi_100 n 0 (K.P.N - K.P.h) (s j) : K.S) : Completion K.S)) atTop (𝓝 u) := tendsto_of_completion_fixed _ l1 e1
  have t2 : Tendsto (fun j => K.P.disjoint_average_norm_dist_bounds (thi_100 n 0 (K.P.N - K.P.h) (s j))) atTop (𝓝 a) := by
    have := ((thi_100 n 1 (K.P.N - K.P.h)).continuous.tendsto a).comp (tendsto_div_zero_of_mul_lt_denominator exists_square_decomposition_of_quartic)
    rw [e2] at this
    exact this.congr fun j => (shift K H (s j)).symm
  choose c f h m hf using hl
  choose U F o m' exists_subst_hom_preserving_constant d i l using fun x => mab_100 K H (tendsto_pair_sub_zero t1) (tendsto_sub_nhds_zero_iff.2 t2) (h x) (fun j y v k => prime_power_move_estimate K H (s j) (h x) v k) ((c x).map_source (m x)) (hf x)
  obtain ⟨r, x, A, χ, p, q⟩ := H.intermediate_field_property_2.1 n Z c U fun x => ⟨h x, m x, (o x).mem_nhds (m' x)⟩
  choose τ w z e using fun k => local_sq_error_cutoff_estimate K H (h (x k)) (χ := fun y => χ k y ^ 2) (o _) (q k) (exists_subst_hom_preserving_constant _)
    ⟨(p.test k).1, (p.test k).2.1.pow 2, fun y v => (congrArg (· ^ 2) ((p.test k).2.2 y v)).trans (zero_pow two_ne_zero)⟩ (d _) (i _) (l _)
  have matrix_submodule_bound_combined : Tendsto (fun j => thi_100 n 0 (K.P.N - K.P.h) (s j)) atTop (𝓝 (∑ k, w k)) := (tendsto_finite_sum z).congr fun j => K.inj (funext fun y => by
    rw [map_sum, Finset.sum_apply, Finset.sum_congr rfl fun k _ => e k j y, ← Finset.sum_smul, p.sum y, one_smul])
  exact ⟨_, tendsto_nhds_unique (((Completion.continuous_coe K.S).tendsto _).comp matrix_submodule_bound_combined) t1, preserves_product_and_polynomial_of_approx (H.vector_submodule_of_matrix K.S K.P ((H.finite_witnesses_for_derivation_defect_drop n V G Z).2 K).1.1).1.adj matrix_submodule_bound_combined t2⟩
end ProjectiveVarieties_1.centralizes_rational_vector

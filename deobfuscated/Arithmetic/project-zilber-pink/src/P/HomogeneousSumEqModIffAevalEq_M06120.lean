import P.AevalPreservesCongruence_M98066
import P.ExistsUniformValuationBoundOfIsAlgebra_M77903
import P.ExistsUniformTraceBound_M45529

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.adjoint_mem_and_neg_eigenvalue.OrthogonalTripotentDecomposition
open finite_scale_index finite_scale_index.L Matrix Complex Filter Topology Metric
open finite_scale_index.holds_after_finite_extension (exists_section_derivative_matrix)
open finite_scale_index.holds_after_finite_extension.AnalyticContinuation_1 (mem_of_eq_on_domain)
variable {D : IsHypersurfacePresentation} (K : analytic_matrix_data.ScaledLaurentMonomialData D) {M b r : ℕ} (k : ℕ) (θ : complex_coordinate_condition D.n ℝ → V r) (J : Fin (K.N + 1) → Fin r)

def CompatibleLieCongruences : complex_coordinate_condition D.n ℝ → ℂ := fib_100.exists_auxiliary_polynomial_degree_bound K.toHomogeneousConePresentation fun i x => θ x (J i)
def zero_free_polydisc_iff_ring_bifiltration (y : complex_coordinate_condition D.n ℝ) : V (r + 1) := Fin.cons (θ y (J 0) ^ (k * (K.N + 1) + 1) / CompatibleLieCongruences K θ J y ^ k) fun i => θ y i / θ y (J 0)
def weighted_product_bound (y : complex_coordinate_condition D.n ℝ) : ℂ := θ y (J 0) * CompatibleLieCongruences K θ J y ^ k
def hom_200 (i : Fin K.N) (v : Fin K.N → ℂ) : ℂ := θ (K.pt v) (J i.succ) / θ (K.pt v) (J 0)
def indexed_univariate_polynomial (b : ℕ) (y : complex_coordinate_condition D.n ℝ) : ℝ := b * (1 + (‖y‖ + ‖zero_free_polydisc_iff_ring_bifiltration K k θ J y‖))
theorem SubspaceDivisorData.pow {N m e : ℕ} {s : RationalBoxApproximation N} {F : (Fin N → ℂ) → ℂ} (a : SubspaceDivisorData s m e F) (j : ℕ) : SubspaceDivisorData s m (e + j) fun v => F v ^ j := by
  simpa using SubspaceDivisorData.witt_filtration_finset_prod (Finset.range j) a.1 fun _ => a
theorem quadratic_forms_eq_sum_embeddings {k N b : ℕ} (h : 1 ≤ b) (analytic_growth_bound_of_local_estimates : k ≤ b) (n : N ≤ b) : k * (N + 1) + 3 ≤ 2 ^ (3 * b) ∧ N + N + N * N + b ≤ 2 ^ (3 * b) ∧
    (b + 2) * b ≤ 2 ^ (3 * b) := by
  have a : (b + 1) ^ 3 ≤ 2 ^ (3 * b) := by rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self 3
  have c := Nat.mul_le_mul analytic_growth_bound_of_local_estimates (Nat.add_le_add_right n 1)
  have d := Nat.mul_le_mul n n
  have e : (b + 1) ^ 3 = b * b * b + 3 * (b * b) + 3 * b + 1 := by ring
  rw [mul_add b] at c
  rw [add_mul]
  omega
theorem period_index_le_exp : K.N ≤ D.n := by
  have := rank_mul_le_left K.A K.B
  rw [K.norm_bound_operator_action.1, rank_one, Fintype.card_fin] at this
  exact this.trans (rank_le_width _)
variable {k θ}
theorem exists_normal_closure_valuations (dyadic_quadratic_valuation_bound : holds_after_finite_extension.uniform_valuative_condition) (hb : 16 ≤ b) (n : D.n ≤ b) (bounded_analytic_chart_of_prime : BoundedAnalyticChart D K b) (analytic_growth_bound_of_local_estimates : k + 1 ≤ b) (exists_valuation_comparison_family : ∀ i, (θ · i) ∈ D.affine_pullback_mem)
    (transport_cartan_weight : CompatibleLieCongruences K θ J ∈ D.affine_pullback_mem) (nu : ∀ y ∈ D.X, ‖θ y‖ ≤ exists_uniform_valuation_bound_of_is_algebraic b ‖y‖ ∧ 1 ≤ exists_uniform_valuation_bound_of_is_algebraic b ‖y‖ * ‖θ y‖) : ∃ s : RationalBoxApproximation K.N, s.b = b + 1 ∧
      (∀ F, F ∈ s.𝓗 ↔ (fun y => F (K.cd y)) ∈ D.affine_pullback_mem) ∧ s.U = {v ∈ K.Ω | weighted_product_bound K (k + 1) θ J (K.pt v) ≠ 0} ∧ s.Z = s.U ∧
      (∀ v, s.h v = weighted_product_bound K (k + 1) θ J (K.pt v) ∧ s.X v = (indexed_univariate_polynomial K (k + 1) θ J b (K.pt v) ^ (b + 1)) ^ 2 ^ (3 * b + 3)) ∧
      (∀ p, SubspaceDivisorData s 3 0 (· p)) ∧ (∀ i, SubspaceDivisorData s 3 2 (hom_200 K θ J i)) ∧ (∀ v ∈ s.U, (exists_section_derivative_matrix (hom_200 K θ J) v).det ≠ 0) ∧
        SubspaceDivisorData s 3 (4 * s.b) fun v => (exists_section_derivative_matrix (hom_200 K θ J) v).det⁻¹ := by
  obtain ⟨𝓗, h1, h2, h3, h4⟩ := dyadic_quadratic_valuation_bound D K.toHomogeneousConePresentation
  have N := (period_index_le_exp K).trans n
  have mem : ∀ f ∈ D.affine_pullback_mem, (fun v => f (K.pt v)) ∈ 𝓗 := fun f m => (h1 _).2 (mem_of_eq_on_domain m fun y hy => by rw [(K.bij.2 y hy).2.1])
  have ana_103 : ∀ F ∈ 𝓗, AnalyticOnNhd ℂ F K.Ω := fun F m => ((h4 _).1 ((h1 F).1 m).1).congr K.op.1 fun v wed_100 => by
    show F _ = F _; rw [(K.bij.1 v wed_100).2]
  have h_le_3457 : (16 : ℝ) ≤ b := by exact_mod_cast hb
  have x1 : ∀ y, (b : ℝ) ≤ indexed_univariate_polynomial K (k + 1) θ J b y ∧ b * (1 + ‖y‖) ≤ indexed_univariate_polynomial K (k + 1) θ J b y ∧ ‖zero_free_polydisc_iff_ring_bifiltration K (k + 1) θ J y‖ ≤ indexed_univariate_polynomial K (k + 1) θ J b y :=
    fun y => by
      have := norm_nonneg y; have := norm_nonneg (zero_free_polydisc_iff_ring_bifiltration K (k + 1) θ J y)
      exact ⟨by rw [indexed_univariate_polynomial]; nlinarith, by rw [indexed_univariate_polynomial]; nlinarith, by rw [indexed_univariate_polynomial]; nlinarith⟩
  have deformed_anticommutator : ∀ y, exists_uniform_valuation_bound_of_is_algebraic b ‖y‖ * indexed_univariate_polynomial K (k + 1) θ J b y ≤ indexed_univariate_polynomial K (k + 1) θ J b y ^ (b + 1) ∧ (b : ℝ) ≤ exists_uniform_valuation_bound_of_is_algebraic b ‖y‖ := fun y => by
    have := norm_nonneg y
    exact ⟨by rw [pow_succ]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (x1 y).2.1 _) (by linarith [(x1 y).1]),
      le_trans (by nlinarith) (le_self_pow₀ (by nlinarith) (by omega))⟩
  have cubic_parameter_bound : ∀ y, 3 * exists_uniform_valuation_bound_of_is_algebraic b ‖y‖ ≤ indexed_univariate_polynomial K (k + 1) θ J b y ^ (b + 1) := fun y => by nlinarith [(x1 y).1, (deformed_anticommutator y).1, (deformed_anticommutator y).2]
  have block_diagonal_adjoint : ∀ p ∈ K.Ω, ∀ v ∈ closedBall p (3 / indexed_univariate_polynomial K (k + 1) θ J b (K.pt p) ^ (b + 1)),
      v ∈ K.Ω ∧ ‖K.pt v - K.pt p‖ ≤ 1 ∧ ‖v‖ ≤ b + 1 := fun p z v wed_100 => by
    obtain ⟨g1, g2⟩ := bounded_analytic_chart_of_prime.block_diagonal_adjoint _ (K.bij.1 p z).1
    rw [(K.bij.1 p z).2] at g1 g2
    have := (deformed_anticommutator (K.pt p)).2
    have d : dist v p ≤ (exists_uniform_valuation_bound_of_is_algebraic b ‖K.pt p‖)⁻¹ := le_trans wed_100 (by
      rw [inv_eq_one_div, div_le_div_iff₀ (by linarith [cubic_parameter_bound (K.pt p)]) (by linarith), one_mul]; exact cubic_parameter_bound _)
    exact ⟨(g2 v d).1, (g2 v d).2, norm_le_of_mem_closedBall (d.trans (inv_le_one_of_one_le₀ (by linarith))) |>.trans (by linarith)⟩
  let s : RationalBoxApproximation K.N := ⟨𝓗, K.Ω, {v ∈ K.Ω | weighted_product_bound K (k + 1) θ J (K.pt v) ≠ 0}, 1, fun v => indexed_univariate_polynomial K (k + 1) θ J b (K.pt v) ^ (b + 1), b + 1,
    K.op.1, ana_103, h2, ⟨one_mem _, fun _ _ => one_ne_zero⟩, by omega, fun p z => ⟨by
      push_cast; linarith [cubic_parameter_bound (K.pt p), (deformed_anticommutator (K.pt p)).2], fun v wed_100 => (block_diagonal_adjoint p z.1 v wed_100).1⟩⟩
  have T : ∀ i, SubspaceDivisorData s 3 1 fun v => θ (K.pt v) i := fun i => .reindex_bounded_family (mem _ (exists_valuation_comparison_family i)) fun p z v wed_100 => by
    obtain ⟨a1, a2, -⟩ := block_diagonal_adjoint p z.1 v wed_100
    obtain ⟨c1, c2, -⟩ := x1 (K.pt p)
    have := norm_le_insert' (K.pt v) (K.pt p)
    refine (norm_le_pi_norm _ i).trans ((nu _ (K.bij.1 v a1).1).1.trans ((pow_le_pow_left₀ (by positivity)
      (show _ ≤ indexed_univariate_polynomial K (k + 1) θ J b (K.pt p) ^ 2 by nlinarith) b).trans ?_))
    rw [← pow_mul]
    exact (pow_le_pow_right₀ (by linarith) (by omega)).trans_eq (pow_mul _ (b + 1) 2)
  have co : ∀ q, SubspaceDivisorData s 3 0 (· q) := fun q => .reindex_bounded_family (h3 q) fun p z v wed_100 => by
    rw [pow_zero, pow_one]
    exact (norm_le_pi_norm _ q).trans ((block_diagonal_adjoint p z.1 v wed_100).2.2.trans (by exact_mod_cast (s.block_diagonal_adjoint p z).1))
  have theta_valuation_criterion : ∀ v ∈ K.Ω, CompatibleLieCongruences K θ J (K.pt v) = (of fun i => Fin.cons (θ (K.pt v) (J i)) fun p =>
      fderiv ℂ (fun w => θ (K.pt w) (J i)) v (Pi.single p 1) : Matrix (Fin (K.N + 1)) (Fin (K.N + 1)) ℂ).det := fun v wed_100 => by
    rw [CompatibleLieCongruences, fib_100.exists_auxiliary_polynomial_degree_bound, (K.bij.1 v wed_100).2]
  have W : SubspaceDivisorData s 1 (b + 5) fun v => CompatibleLieCongruences K θ J (K.pt v) := ((complex_matrix_function_condition.det (m := 2) (e := 2) (fun i => Fin.cases ((T (J i)).mono (by omega)
    one_le_two) fun p => (T (J i)).aev_100 p) (by omega) ((Fintype.card_fin _).trans_le (Nat.succ_le_succ N))).congr theta_valuation_criterion).mono one_le_two
      (by show 2 + (b + 1) + 2 ≤ _; omega)
  have T1 := fun i => (T i).mono (m' := 1) (e' := 3 * b) (by omega) (by omega)
  have a : SubspaceDivisorData s 1 (3 * b) fun v => weighted_product_bound K (k + 1) θ J (K.pt v) :=
    (((T (J 0)).mono (by omega) le_rfl).mul (W.pow (k + 1))).mono le_rfl (by omega)
  have hF : (fun v => weighted_product_bound K (k + 1) θ J (K.pt v)) ∈ 𝓗 := mul_mem (mem _ (exists_valuation_comparison_family (J 0))) (pow_mem (mem _ transport_cartan_weight) (k + 1))
  have lo : ∀ p ∈ s.Z, 1 ≤ s.X p ^ 2 ^ (3 * b) * ‖weighted_product_bound K (k + 1) θ J (K.pt p)‖ := fun p z => by
    have X := log_product_ratio_le_matrix_bound z
    have n0 := left_ne_zero_of_mul z.2
    have n1 := right_ne_zero_of_mul z.2
    obtain ⟨c1, -, curve_point_vanishing_of_fiber_hypotheses⟩ := x1 (K.pt p)
    obtain ⟨d1, d2⟩ := deformed_anticommutator (K.pt p)
    have t : ‖θ (K.pt p)‖ ≤ indexed_univariate_polynomial K (k + 1) θ J b (K.pt p) * ‖θ (K.pt p) (J 0)‖ := (pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith)
      (norm_nonneg _))).2 fun i => by
        rw [← div_le_iff₀ (norm_pos_iff.2 n0), ← norm_div]; exact (norm_le_pi_norm (zero_free_polydisc_iff_ring_bifiltration K (k + 1) θ J (K.pt p)) i.succ).trans curve_point_vanishing_of_fiber_hypotheses
    have t1 : 1 ≤ s.X p * ‖θ (K.pt p) (J 0)‖ := (nu _ (K.bij.1 p z.1).1).2.trans ((mul_le_mul_of_nonneg_left t (by linarith)).trans
      ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right d1 (norm_nonneg _))))
    have w : ‖zero_free_polydisc_iff_ring_bifiltration K (k + 1) θ J (K.pt p) 0‖ ≤ s.X p := (norm_le_pi_norm _ 0).trans (curve_point_vanishing_of_fiber_hypotheses.trans (le_trans (by nlinarith) d1))
    have e : θ (K.pt p) (J 0) ^ ((k + 1) * (K.N + 1) + 1 + 1) = zero_free_polydisc_iff_ring_bifiltration K (k + 1) θ J (K.pt p) 0 * weighted_product_bound K (k + 1) θ J (K.pt p) := by
      rw [zero_free_polydisc_iff_ring_bifiltration, Fin.cons_zero, weighted_product_bound, mul_left_comm, div_mul_cancel₀ _ n1, pow_succ']
    have u := one_le_pow₀ (n := (k + 1) * (K.N + 1) + 1 + 1) t1
    rw [mul_pow, ← norm_pow, e, norm_mul, ← mul_assoc] at u
    refine u.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left w (by positivity)).trans ?_) (norm_nonneg _))
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by linarith) (quadratic_forms_eq_sum_embeddings (by omega) analytic_growth_bound_of_local_estimates N).1
  have adjoint_translation_formula := fun i => derivation_order_estimate hF a lo (mem _ (exists_valuation_comparison_family i)) (T1 i)
  have polynomial_differentiation_condition_1 := derivation_order_estimate hF a lo (mem _ transport_cartan_weight) (W.mono le_rfl (by omega))
  have is_adjoint_weight_basis := derivation_order_estimate hF a lo (pow_mem (mem _ transport_cartan_weight) (k + 1)) ((W.pow (k + 1)).mono le_rfl (by omega))
  have hi := exists_local_coordinate_inverse hF a lo
  have analytic_comparison_of_trace : ∀ v ∈ (exists_column_choice_for_det_product hF a lo).U, CompatibleLieCongruences K θ J (K.pt v) = θ (K.pt v) (J 0) ^ (K.N + 1) * (exists_section_derivative_matrix (hom_200 K θ J) v).det := fun v wed_100 =>
    (theta_valuation_criterion v wed_100.1).trans (holds_after_finite_extension.auxiliary_polynomial_cons (ana_103 _ (mem _ (exists_valuation_comparison_family (J 0))) v wed_100.1) (fun i => ana_103 _ (mem _ (exists_valuation_comparison_family (J i.succ))) v wed_100.1)
      (left_ne_zero_of_mul wed_100.2) rfl fun _ => rfl)
  have nz : ∀ v ∈ (exists_column_choice_for_det_product hF a lo).U, θ (K.pt v) (J 0) ≠ 0 ∧ CompatibleLieCongruences K θ J (K.pt v) ≠ 0 := fun v wed_100 =>
    ⟨left_ne_zero_of_mul wed_100.2, ne_zero_pow k.succ_ne_zero (right_ne_zero_of_mul wed_100.2)⟩
  refine ⟨exists_column_choice_for_det_product hF a lo, rfl, h1, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun q => derivation_order_estimate hF a lo (h3 q) ((co q).mono (by omega) (by omega)),
    fun i => (((adjoint_translation_formula (J i.succ)).mul is_adjoint_weight_basis).mul hi).congr fun v wed_100 => ?_, fun v wed_100 => right_ne_zero_of_mul (analytic_comparison_of_trace v wed_100 ▸ (nz v wed_100).2),
    (((((adjoint_translation_formula (J 0)).pow (K.N + 2)).mul (polynomial_differentiation_condition_1.pow k)).mul hi).mono le_rfl (by show _ ≤ 4 * (b + 1); omega)).congr fun v wed_100 => ?_⟩
  · obtain ⟨n0, n1⟩ := nz v wed_100
    simp only [hom_200, weighted_product_bound, Pi.pow_apply]; field_simp
  · obtain ⟨n0, n1⟩ := nz v wed_100
    have := analytic_comparison_of_trace v wed_100
    refine inv_eq_of_mul_eq_one_right ?_
    simp only [weighted_product_bound]; field_simp
    rw [pow_succ (CompatibleLieCongruences K θ J _), this]; ring

end PolynomialMethods.adjoint_mem_and_neg_eigenvalue.OrthogonalTripotentDecomposition

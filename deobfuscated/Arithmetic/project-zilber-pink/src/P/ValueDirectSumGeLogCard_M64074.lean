import P.ExistsExponentialCountingParameters_M44594
import P.AevalPderivPolynomialAeval_M19077

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.adjoint_mem_and_neg_eigenvalue.OrthogonalTripotentDecomposition
open finite_scale_index Matrix Complex Filter Topology MvPolynomial

theorem total_degree_aeval_le_sq {r r' b : ℕ} {P : MvPolynomial (Fin r) ℂ} {Q : Fin r → MvPolynomial (Fin r') ℂ} (p : P.totalDegree ≤ b)
    (h : ∀ l, (Q l).totalDegree ≤ b) : (aeval Q P).totalDegree ≤ b * b := by
  rw [aeval_def, eval₂_eq']
  refine totalDegree_finsetSum_le fun m hm => (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun l _ => (totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ (h l))).trans ?_)
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ (((Finsupp.sum_fintype m (fun _ e => e) fun _ => rfl).symm.trans_le (le_totalDegree hm)).trans p)
theorem ev {r r' : ℕ} (P : MvPolynomial (Fin r) ℂ) (Q : Fin r → MvPolynomial (Fin r') ℂ) (x : V r') :
    eval x (aeval Q P) = eval (fun l => eval x (Q l)) P := by
  induction P using MvPolynomial.induction_on <;> simp_all
theorem value_direct_sum_ge_log_card {r : ℕ} {f : ℂ → V r} {f' : V r} (h : ∀ i, HasDerivAt (f · i) (f' i) 0) (P : MvPolynomial (Fin r) ℂ) :
    HasDerivAt (fun u => eval (f u) P) (∑ i, f' i * eval (f 0) (pderiv i P)) 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (0 : ℂ) a
  | add p q hp hq => simpa only [map_add, mul_add, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    refine (hp.fun_mul (h i)).congr_deriv ?_
    simp [Derivation.leibniz, pderiv_X, Pi.single_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum, apply_ite, add_comm,
      mul_comm, mul_left_comm]

theorem exists_analytic_chart (c2 : analytic_matrix_data.monic_division_continuity_condition) : parabolic_automorphism_condition := by
  intro D M M' b r r' q O O' ψ ψ' G G' S₀ S₁ Q hb exists_monic_division_degree_bound subgroup_image_eq_orbit f dq h b' l
  obtain ⟨K⟩ := c2 D
  obtain ⟨Ω, def_101, ist_100⟩ := f.aev_100
  obtain ⟨Γ, g1, g2⟩ := f.exists_congruent_lift_of_small_coordinates
  have evr_100 : 65536 ≤ b := hb
  have nb : (b + 2) * b ≤ b' := (quadratic_forms_eq_sum_embeddings (by omega) le_rfl le_rfl).2.2.trans ((Nat.pow_le_pow_right two_pos (by omega)).trans ((exists_exponential_counting_parameters hb).trans l))
  have e : ∀ y ∈ O', ∀ P, eval (ψ' y) (aeval Q P) = eval (ψ y) P := fun y hy P => by
    rw [ev, ← funext (h y hy).2.2.1]
  have g : ∀ y ∈ O', exists_uniform_valuation_bound_of_is_algebraic b (‖y‖ + ‖ψ y‖) ≤ exists_uniform_valuation_bound_of_is_algebraic b' (‖y‖ + ‖ψ' y‖) := fun y hy => by
    have a := (h y hy).2.2.2
    have := norm_nonneg y
    have := norm_nonneg (ψ' y)
    have blm_100 : (65536 : ℝ) ≤ b := by exact_mod_cast evr_100
    refine le_trans ?_ (mul_one_add_pow_le (b := b) (by omega) (by nlinarith) nb (by positivity))
    rw [exists_uniform_valuation_bound_of_is_algebraic] at a
    rw [exists_uniform_valuation_bound_of_is_algebraic, pow_mul, pow_add]
    have map_zeta_ratio_inv_action : (b : ℝ) ≤ b * (1 + (‖y‖ + ‖ψ' y‖)) := by nlinarith
    have determinant_product_equations_of_fintype : 1 + ‖y‖ ≤ b * (1 + (‖y‖ + ‖ψ' y‖)) := by nlinarith
    generalize (b : ℝ) * (1 + (‖y‖ + ‖ψ' y‖)) = Z at a map_zeta_ratio_inv_action determinant_product_equations_of_fintype
    have unit_equation_ratio_height_le : Z ≤ Z ^ b := le_self_pow₀ (by linarith) (by omega)
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [sq, ← mul_assoc, mul_comm]
    exact mul_le_mul (by nlinarith) map_zeta_ratio_inv_action (by linarith) (by nlinarith)
  refine ⟨⟨f.integral_of_derivation_valuation_bounds.1.trans (by nlinarith), fun y hy => f.integral_of_derivation_valuation_bounds.2 y (subgroup_image_eq_orbit hy)⟩, fun γ m u y hy => f.inv γ ((show D.norm_kronecker_eq_mul M' ≤ D.norm_kronecker_eq_mul M from
    Subgroup.closure_mono fun _ a => ⟨a.1, fun i j => (Int.natCast_dvd_natCast.2 exists_monic_division_degree_bound).trans (a.2 i j)⟩) m) u y (subgroup_image_eq_orbit hy), fun y hy => f.fl y (subgroup_image_eq_orbit hy),
    ⟨fun j => of fun i k => ∑ l, pderiv j (Q l) * aeval Q (Ω l i k), fun j i k => totalDegree_finsetSum_le
      (s := Finset.univ) (f := fun l => pderiv j (Q l) * aeval Q (Ω l i k)) fun l _ =>
      (totalDegree_mul _ _).trans ((add_le_add ((partial_derivative_total_degree_lt _ _).trans (dq l)) (total_degree_aeval_le_sq (def_101 l i k) dq)).trans (by nlinarith)),
      fun β e1 e2 i k => ?_⟩, ⟨Γ.map (aeval Q), fun i k => (total_degree_aeval_le_sq (g1 i k) dq).trans (by nlinarith), fun y hy =>
      (g2 y (subgroup_image_eq_orbit hy)).trans (Matrix.ext fun i k => (e y hy _).symm)⟩,
    fun y hy i k => ⟨(f.transfer_invariant_valuation_predicate y (subgroup_image_eq_orbit hy) i k).1.trans (g y hy), (f.transfer_invariant_valuation_predicate y (subgroup_image_eq_orbit hy) i k).2.trans (g y hy)⟩⟩
  have h0 := e1.self_of_nhds
  have d : ∀ j, DifferentiableAt ℂ (fun u => ψ' (β u) j) 0 := fun j =>
    (((analytic_matrix_data.AnalyticContinuity_5.analytic_at_iff_chart K (h _ h0).1).1 ((h _ h0).2.1 j)).differentiableAt.comp 0
      (has_100 K (e1.mono fun u hu => (h _ hu).1) e2)).congr_of_eventuallyEq (e1.mono fun u hu => by
        show _ = ψ' (K.pt (K.cd (β u))) j; rw [(K.bij.2 _ (h _ hu).1).2.1])
  have c : ∀ l, deriv (fun u => ψ (β u) l) 0 = ∑ j, deriv (fun u => ψ' (β u) j) 0 * eval (ψ' (β 0)) (pderiv j (Q l)) := fun l =>
    (EventuallyEq.deriv_eq (e1.mono fun u hu => (h _ hu).2.2.1 l)).trans
      (value_direct_sum_ge_log_card (f := fun u => ψ' (β u)) (fun j => (d j).hasDerivAt) (Q l)).deriv
  rw [ist_100 β (e1.mono fun u hu => subgroup_image_eq_orbit hu) e2]
  refine congrArg (fun X : InvolutionPreservingRepresentation q => (G (β 0) * X : analytic_polynomial_indices D.n q) i k) (Matrix.ext fun i k => ?_)
  simp only [Matrix.sum_apply, Matrix.smul_apply, map_apply, of_apply, map_sum, map_mul, e _ h0, c, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end PolynomialMethods.adjoint_mem_and_neg_eigenvalue.OrthogonalTripotentDecomposition

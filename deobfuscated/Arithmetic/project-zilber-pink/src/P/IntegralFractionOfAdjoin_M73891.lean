import P.WeightedIrreducibilityBounds_M35247
import P.IsTranscendenceBasisSumElim_M91571
import P.FinrankAdjoinLeCardOfGaloisLabels_M71608

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.AdjointGeneratingTriple.PolynomialCharts
open finite_scale_index Matrix MvPolynomial Filter Topology polynomial_differential_condition_15.K
open W (differential_anticommutes_with_action aeval_eq_zero_iff_of_prime_relation deriv_eval_eq_sum_linear_coeff_mul_deriv)
open analytic_matrix_data (analytic_at_point)
variable {D : IsHypersurfacePresentation} {σ κ : Type} {M w r j k d : ℕ} {β : Fin (differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ} {cd : complex_coordinate_condition D.n ℝ → Fin (differential_anticommutes_with_action D) → ℂ} {y : complex_coordinate_condition D.n ℝ}
  {u : complex_coordinate_condition D.n ℝ → σ → ℂ} {η : complex_coordinate_condition D.n ℝ → Fin r → ℂ} {P : MvPolynomial σ ℂ} {f g : complex_coordinate_condition D.n ℝ → ℂ}
theorem homogeneous_eval_weight (h : ∀ o, D.OrthogonalTripotentDecomposition M w (u · o)) (p : P.IsHomogeneous j) : D.OrthogonalTripotentDecomposition M (w * j) fun y => eval (u y) P :=
  homogeneous_eval_tripotent_decomposition (wt := 1) (fun o => (mul_one w).symm ▸ h o) p
theorem tripotent_decomposition_sub (h : D.OrthogonalTripotentDecomposition M k f) (h' : D.OrthogonalTripotentDecomposition M k g) : D.OrthogonalTripotentDecomposition M k fun y => f y - g y :=
  tripotent_decomposition_congr (tripotent_decomposition_sum Finset.univ (F := ![f, fun y => -1 * g y]) fun i _ => (Fin.forall_fin_two
    (p := fun i => D.OrthogonalTripotentDecomposition M k (![f, fun y => -1 * g y] i))).2 ⟨h, tripotent_decomposition_const_mul_1 _ h'⟩ i) fun y _ => by simp [sub_eq_add_neg]
theorem differential_height_coordinate (h : RationalBoxApproximation.DifferentialHeightData D M η w) (i) : D.OrthogonalTripotentDecomposition M w (η · i) := mul_one w ▸ (h.2 1 (η · i)).2 ⟨X i, isHomogeneous_X _ i, by simp⟩
theorem auxiliary_minor_pow [Fintype κ] {v : complex_coordinate_condition D.n ℝ → κ → ℂ} (h : auxiliary_matrix_minor D w v) (p : 0 < k) : auxiliary_matrix_minor D (w * k) fun y i => v y i ^ k :=
  ⟨mul_pos h.1 p, fun j f a => let ⟨C, c⟩ := h.2 (k * j) f (mul_assoc w k j ▸ a); ⟨|C|, fun y m => (c y m).trans (by
    rw [pow_mul]; exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (complexity_and_degree_pow_le _ p) j) (by positivity) (abs_nonneg C))⟩⟩
variable (β) in
def row (f : complex_coordinate_condition D.n ℝ → ℂ) (y : complex_coordinate_condition D.n ℝ) : Fin (differential_anticommutes_with_action D + 1) → ℂ := Fin.cons (f y) fun i => deriv_eval_eq_sum_linear_coeff_mul_deriv D (β i) f y
variable (c : ConvexCoordinateChart D β cd)
include c
theorem integral_fraction_of_adjoin [Fintype σ] (h : ∀ o, D.DifferentiablePointGerm (u · o)) (p : P.IsHomogeneous d) (m : y ∈ D.X) :
    ∑ o, eval (u y) (pderiv o P) • row β (u · o) y = Fin.cons (d * eval (u y) P) fun i => deriv_eval_eq_sum_linear_coeff_mul_deriv D (β i) (fun x => eval (u x) P) y :=
  funext (Fin.cases ((Finset.sum_apply _ _ _).trans (by simpa [row, mul_comm] using congrArg (eval (u y)) p.sum_X_mul_pderiv))
    fun i => (Finset.sum_apply _ _ _).trans (c.directional_derivative_eval_eq_sum h P m i).symm)
theorem derivation_comparison_of_transcendence_basis [Fintype σ] (h : ∀ o, D.DifferentiablePointGerm (u · o)) (p : P.IsHomogeneous d) (z : ∀ x ∈ D.X, eval (u x) P = 0) (m : y ∈ D.X) :
    ∑ o, eval (u y) (pderiv o P) • row β (u · o) y = 0 := (integral_fraction_of_adjoin c h p m).trans (funext (Fin.cases (mul_eq_zero_of_right _ (z y m))
      fun i => (c.directional_derivative_congr (g := fun _ => 0) z m i).trans (by simp [deriv_eval_eq_sum_linear_coeff_mul_deriv])))
theorem minimal_homogeneous_relation {u : complex_coordinate_condition D.n ℝ → Option (Fin (differential_anticommutes_with_action D + 1)) → ℂ} {P} (h : ∀ o, D.DifferentiablePointGerm (u · o)) (p : P.IsHomogeneous d) (n : P ≠ 0)
    (z : ∀ x ∈ D.X, eval (u x) P = 0) (l : ∀ j < d, ∀ Q, Q.IsHomogeneous j → (∀ x ∈ D.X, eval (u x) Q = 0) → Q = 0) (m : y ∈ D.X)
    (wei_121 : W.exists_auxiliary_polynomial_degree_bound D β (fun x i => u x (some i)) y ≠ 0) : ∃ x ∈ D.X, eval (u x) (pderiv none P) ≠ 0 := by
  by_contra! b
  refine n (exists_binomial_sum_coefficients p (z y m) fun d0 o => l _ (Nat.sub_one_lt d0.ne') _ p.pderiv (o.rec b fun i => ?_))
  refine (c.det_pow_mul_prod_det_eq (differentiable_germ_eval (RingHom.id ℂ) h _) (c.differentiable_germ_auxiliary_polynomial fun i => h (some i)) fun x q => mul_det_eq_zero_of_linear_relation (ρ := fun i => row β (u · (some i)) x)
    (a := fun i => eval (u x) (pderiv (some i) P)) ?_ i).resolve_right fun t => wei_121 (t y m)
  simpa only [Fintype.sum_option, b x q, zero_smul, zero_add] using derivation_comparison_of_transcendence_basis c h p z q
end PolynomialMethods.AdjointGeneratingTriple.PolynomialCharts

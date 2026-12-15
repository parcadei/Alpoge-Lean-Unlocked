import P.ExistsNsmulMemLatticeSpan_M14452

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.T
open MvPolynomial finite_scale_index finite_scale_index.fib_100 finite_scale_index.fib_100.BoundedMatrixComparison
open Finsupp (mapDomain)
open SiegelGeometry (WittCoordinateLift HomogeneousEliminationData)
open SiegelGeometry.F (Closed_1 exists_valuation_comparison_family)
open is_admissible_matrix.C (local_congruence_of_intertwining eval_monomial_eq_coeff_mul)
variable {A κ κ' ι : Type} {X W : Set A} {φ : A → κ → ℂ} {φ' : A → κ' → ℂ} {ψ : A → ι → ℂ}

theorem lift (c : Closed_1 X (exists_valuation_comparison_family φ) W) (h : ∀ p ∈ X, ∃ (m : ℕ) (μ : A → ℂ), μ p ≠ 0 ∧ ∀ i, ∃ Q : MvPolynomial κ' ℂ,
    Q.IsHomogeneous m ∧ ∀ q ∈ X, eval (φ' q) Q = μ q * φ q i) : Closed_1 X (exists_valuation_comparison_family φ') W := saturation_of_divisor_data.2 ⟨(saturation_of_divisor_data.1 c).1, fun p a b => by
  obtain ⟨n, P, hP, z, z0⟩ := (saturation_of_divisor_data.1 c).2 p a b
  obtain ⟨m, μ, m0, k⟩ := h p a
  choose Q hQ complex_auxiliary_function_1 using k
  have e : ∀ q ∈ X, eval (φ' q) (bind₁ Q P) = μ q ^ n * eval (φ q) P := fun q u => by
    rw [is_admissible_matrix.eval_bind_2, ← BoundedIntegralSolution.homogeneous_ideal_vanishes_smul hP]
    exact congrArg (eval · P) (funext fun i => complex_auxiliary_function_1 i q u)
  exact ⟨_, bind₁ Q P, hP.aeval _ hQ, fun q w => by rw [e q ((saturation_of_divisor_data.1 c).1 w), z q w, mul_zero],
    (e p a).trans_ne (mul_ne_zero (pow_ne_zero _ m0) z0)⟩⟩
theorem closed_of_homogeneous_reparametrization (c : Closed_1 X (exists_valuation_comparison_family fun p => sum_vanishes_iff_on_uniqueness_sets (φ p) (ψ p)) W) (h : ∀ p ∈ X, φ' p ≠ 0 ∧ ψ p ≠ 0 ∧ ∃ (m : ℕ) (μ : A → ℂ), μ p ≠ 0 ∧
    ∀ i, ∃ Q : MvPolynomial κ' ℂ, Q.IsHomogeneous m ∧ ∀ q ∈ X, eval (φ' q) Q = μ q * φ q i) :
    Closed_1 X (exists_valuation_comparison_family fun p => sum_vanishes_iff_on_uniqueness_sets (φ' p) (ψ p)) W := lift c fun p a => by
  obtain ⟨u, v, m, μ, m0, k⟩ := h p a
  obtain ⟨i, u⟩ := Function.ne_iff.1 u
  obtain ⟨j, v⟩ := Function.ne_iff.1 v
  refine ⟨m + 1, fun q => ψ q j ^ m * φ' q i ^ 1 * μ q, mul_ne_zero (mul_ne_zero (pow_ne_zero _ v) (pow_ne_zero _ u)) m0, fun t => ?_⟩
  obtain ⟨Q, hQ, complex_auxiliary_function_1⟩ := k t.1
  obtain ⟨G, hG, e⟩ := generic_point_degree_comparison {()} (fun _ => Q) (fun _ => MvPolynomial.X t.2) (fun _ _ => ⟨hQ, isHomogeneous_X _ _⟩) i j
  exact ⟨G, hG, fun q w => by rw [e, Finset.sum_singleton, complex_auxiliary_function_1 q w, eval_X, sum_vanishes_iff_on_uniqueness_sets]; ring⟩
theorem comparison_family_stable_under_pairing (c : Closed_1 X (exists_valuation_comparison_family φ) W) (h : ∀ p ∈ X, ψ p ≠ 0) : Closed_1 X (exists_valuation_comparison_family fun p => sum_vanishes_iff_on_uniqueness_sets (φ p) (ψ p)) W := lift c fun p a =>
  let ⟨j, v⟩ := Function.ne_iff.1 (h p a)
  ⟨1, fun q => ψ q j, v, fun i => ⟨MvPolynomial.X (i, j), isHomogeneous_X _ _, fun _ _ => (eval_X _).trans (mul_comm _ _)⟩⟩
theorem initial_filtration_closed {v : κ → ℂ} (c : Closed_1 X (exists_valuation_comparison_family fun p => sum_vanishes_iff_on_uniqueness_sets v (ψ p)) W) : Closed_1 X (exists_valuation_comparison_family ψ) W := lift c fun _ _ =>
  ⟨1, 1, one_ne_zero, fun i => ⟨C (v i.1) * MvPolynomial.X i.2, isHomogeneous_C_mul_X _ _, fun _ _ => by simp⟩⟩
theorem exists_multiple_of_eigenvalue_mem {v : κ → ℂ} (v0 : v ≠ 0) (h : ∀ p ∈ X, φ p ≠ 0) : Closed_1 X (exists_valuation_comparison_family φ) {p ∈ X | HomogeneousEliminationData v (φ p)} :=
  saturation_of_divisor_data.2 ⟨fun _ h => h.1, fun p a b => by_contra fun c => by
    obtain ⟨i, u⟩ := Function.ne_iff.1 v0
    have e : φ p = (φ p i / v i) • v := _root_.funext fun j => by_contra fun n => c ⟨1, C (v i) * MvPolynomial.X j - C (v j) * MvPolynomial.X i,
      (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _), fun q ⟨_, s, _, w⟩ => by
        simp only [w, map_sub, map_mul, eval_C, eval_X, Pi.smul_apply, smul_eq_mul]; ring, fun z => n (by
        simp only [map_sub, map_mul, eval_C, eval_X] at z
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff u]
        linear_combination z)⟩
    exact b ⟨a, _, fun z => h p a (by rw [e, z, zero_smul]), e⟩⟩
theorem mem_closed_of_equivalent (c : Closed_1 X (exists_valuation_comparison_family φ) W) {p q : A} (m : p ∈ W) (a : q ∈ X) (h : HomogeneousEliminationData (φ p) (φ q)) : q ∈ W := by
  obtain ⟨T, s, rfl⟩ := c
  exact ⟨a, fun f u => (is_admissible_matrix.vanishes_iff_of_homogeneous_elimination (s u) h).2 (m.2 f u)⟩
theorem associated_of_dvd_of_support_subset {g r M : ℕ} {𝔲 : is_admissible_matrix.Sub r} (D : is_admissible_matrix.dist_le_of_observable_family_close g r M 𝔲) (t : A → WittCoordinateLift (g + r)) (h : ∀ p ∈ X, is_admissible_matrix.co M (t p) ≠ 0 ∧ ψ p ≠ 0)
    (c : Closed_1 X (exists_valuation_comparison_family fun p => sum_vanishes_iff_on_uniqueness_sets (D.θ (t p)) (ψ p)) W) : Closed_1 X (exists_valuation_comparison_family fun p => sum_vanishes_iff_on_uniqueness_sets (is_admissible_matrix.co M (t p)) (ψ p)) W :=
  let ⟨N, hN⟩ := is_admissible_matrix.C.exists_common_degree D
  closed_of_homogeneous_reparametrization c fun p a => ⟨(h p a).1, (h p a).2, N, 1, one_ne_zero, fun i =>
    ⟨monomial (D.α i) 1, isHomogeneous_monomial _ (hN i), fun _ _ => eval_monomial_eq_coeff_mul _ _ _⟩⟩
variable (x : LieHeightHypotheses) {D E : IsHypersurfacePresentation} {e : Fin D.n ⊕ Fin D.n ≃ Fin E.n} (h : analytic_polynomial_principle e) {M : ℕ} (ad_cube_apply_eq_ad_apply : 3 ∣ M)
include x h ad_cube_apply_eq_ad_apply
theorem orthogonal_decomposition_mul {w : ℕ} {f f' : complex_coordinate_condition D.n ℝ → ℂ} (u : D.OrthogonalTripotentDecomposition M w f) (u' : D.OrthogonalTripotentDecomposition M w f') :
    E.OrthogonalTripotentDecomposition M w fun z => f (fun i => z (e (.inl i))) * f' fun i => z (e (.inr i)) :=
  ⟨analytic_on_complex_ball.P.mem_of_eq_on_domain ((analytic_on_complex_ball.P.intertwining_condition E).mul_mem (x := fun z => f fun i => z (e (.inl i))) (y := fun z => f' fun i => z (e (.inr i)))
    (left_coordinate_pullback_mem h x.ch u.1) (right_coordinate_pullback_mem h x.ch u'.1)) fun _ _ => rfl, fun γ g z b => by
    obtain ⟨α, a, β, a', rfl⟩ := (mem_block_group_iff h x.lv ad_cube_apply_eq_ad_apply γ).1 g
    obtain ⟨y, y', rfl⟩ := exists_split_fin_vector e z
    obtain ⟨c, c'⟩ := (mem_product_domain_iff h y y').1 b
    dsimp only
    rw [arithmetic_action_block_sum, transfer_inl, transfer_inr, transfer_inl, transfer_inr, integral_matrix_pair_condition_2, automorphy_factor_prod_eq_mul h x.ch c c', u.2 α a y c, u'.2 β a' y' c']
    ring⟩
theorem closed_coordinate_relation [Fintype κ] [Fintype κ'] {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {Θ : complex_coordinate_condition E.n ℝ → κ' → ℂ} {𝒯 𝒮} (B : D.Base M θ 𝒯) (B₂ : E.Base M Θ 𝒮)
    (y y' : A → complex_coordinate_condition D.n ℝ) (hy : ∀ p ∈ X, y p ∈ D.X ∧ y' p ∈ D.X ∧ ψ p ≠ 0)
    (c : Closed_1 X (exists_valuation_comparison_family fun p => sum_vanishes_iff_on_uniqueness_sets (sum_vanishes_iff_on_uniqueness_sets (θ (y p)) (θ (y' p))) (ψ p)) W) : Closed_1 X (exists_valuation_comparison_family fun p => sum_vanishes_iff_on_uniqueness_sets (Θ (bound_succ_of_transfer e (y p) (y' p))) (ψ p)) W := by
  obtain ⟨s, c⟩ := saturation_of_divisor_data.1 c
  obtain ⟨k, -, transform_polynomial_pair⟩ := B.full
  obtain ⟨l, analytic_at_of_local_condition, even_coordinate_form⟩ := B₂.full
  have m := fun p a => (mem_product_domain_iff h _ _).2 ⟨(hy p a).1, (hy p a).2.1⟩
  refine fg_adjoin_and_is_transcendence_basis (fun p => sum_vanishes_iff_on_uniqueness_sets (θ (y p)) (θ (y' p))) s fun p a b => ?_
  obtain ⟨j, P, hP, z, z0⟩ := c p a b
  refine ⟨B₂.model.ne _ (m p a), (hy p a).2.2, (P ^ l).support, fun d => (P ^ l).coeff d, j * l, k * j, 1, one_ne_zero,
    fun d w => ⟨sum_exponents_le_of_mem_support (hP.pow _) w, ?_⟩, fun q w => by rw [← eval_eq_sum_coeff_mul_monomial_1, map_pow, z q w, zero_pow analytic_at_of_local_condition.ne'],
    by rw [← eval_eq_sum_coeff_mul_monomial_1, map_pow]; exact pow_ne_zero _ z0⟩
  have f : ∀ π : κ × κ → κ, D.OrthogonalTripotentDecomposition M (k * (j * l)) fun u => local_congruence_of_intertwining (θ u) (mapDomain π (mapDomain Prod.fst d)) := fun π => (transform_polynomial_pair _ _).2
    ⟨_, isHomogeneous_monomial 1 ((total_degree_map_le_2 _ _).trans ((total_degree_map_le_2 _ d).trans (sum_exponents_le_of_mem_support (hP.pow _) w))), fun _ _ => by rw [eval_monomial_eq_coeff_mul, one_mul]⟩
  have f := orthogonal_decomposition_mul x h ad_cube_apply_eq_ad_apply (f Prod.fst) (f Prod.snd)
  rw [show k * (j * l) = l * (k * j) by ring] at f
  obtain ⟨Q, hQ, complex_auxiliary_function_1⟩ := (even_coordinate_form _ _).1 f
  exact ⟨Q, hQ, fun q w => by rw [← complex_auxiliary_function_1 _ (m q w), transfer_inl, transfer_inr, product_monomial_factor, Pi.one_apply, one_mul]⟩
end ArithmeticMatrix.T

import P.ExistsFactorialUnitThresholdOfStd_M38972
import P.BoundedArithmeticThetaMonoCongr_M22109
set_option autoImplicit false
noncomputable section

namespace finite_scale_index.idempotent_component_hom.Q
open Matrix Complex finite_scale_index.Z.Ari_100
open MvPolynomial hiding funext
open W (BoundedArithmeticTheta BoundedAlgebraicInteger bounded_complex_family Le)
open W.PolynomialDifferentials_4 (polynomial_differentiation_property)
open finite_scale_index.analytic_on_complex_ball.P (intertwining_condition)
open SiegelGeometry.F (Alg_100)
variable {D : IsHypersurfacePresentation} {κ : Type} {M k w : ℕ} {f : complex_coordinate_condition D.n ℝ → ℂ}

theorem tripotent_decomposition_const_mul (h : D.OrthogonalTripotentDecomposition M k f) (c : ℂ) : D.OrthogonalTripotentDecomposition M k fun x => c * f x :=
  ⟨(intertwining_condition D).smul_mem h.1 c, fun γ g x q => (congrArg (c * ·) (h.2 γ g x q)).trans (mul_left_comm _ _ _)⟩
def compare_compatible_matrix_images (k : ℕ) (z : κ → ℂ) (I : κ × κ) : ℂ := z I.1 * z I.2 ^ k
theorem homogeneous_coordinate_smul (b : ℂ) (σ : ℂ ≃+* ℂ) (z : κ → ℂ) (I : κ × κ) : compare_compatible_matrix_images k (b • σ ∘ z) I = b ^ (k + 1) * σ (compare_compatible_matrix_images k z I) := by
  simp only [compare_compatible_matrix_images, Pi.smul_apply, smul_eq_mul, Function.comp, map_mul, map_pow]; ring
theorem valuation_embedding_separation [Fintype κ] (σ : ℂ ≃+* ℂ) {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous k) (c : ∀ μ, σ (P.coeff μ) = P.coeff μ)
    (a : ℂ) (u : κ → ℂ) : eval (a • fun i => σ (u i)) P = a ^ k * σ (eval u P) := by
  rw [ev_algebra_map_mul h, fib_100.ContinuousAnalyticMaps_1.eval_frobenius_scaling, show map (σ : ℂ →+* ℂ) P = P from MvPolynomial.ext _ _ fun μ => (coeff_map _ _ _).trans (c μ)]
theorem coordinate_bound_of_nonvanishing (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (C : D.LevelIndexedCoordinateFamily) (wt : RationalBoxApproximation.DifferentialHeightData D 3 (C.θ 3) (k + 1)) {z : complex_coordinate_condition D.n ℝ → κ → ℂ}
    (exists_valuation_comparison_family : ∀ i, D.OrthogonalTripotentDecomposition 3 w (z · i)) (nz : ∀ x ∈ D.X, ∃ i, z x i ≠ 0) (valuation_bound_of_matrix_estimates : ∀ k f g φ, D.OrthogonalTripotentDecomposition 3 k f → D.OrthogonalTripotentDecomposition 3 k g → D.DifferentiablePointGerm φ →
      (∀ y ∈ D.X, f y = φ y * g y) → (∀ y ∈ D.X, g y = 0) ∨ ∀ y ∈ D.X, φ y = φ D.y₀) {e : ℕ}
    {P : κ → MvPolynomial (Fin (C.r 3)) ℂ} (hP : ∀ i, (P i).IsHomogeneous e ∧ ∀ μ, IsAlgebraic ℚ ((P i).coeff μ))
    (P0 : ∃ y ∈ D.X, ∃ i, eval (C.θ 3 y) (P i) ≠ 0) (par : ∀ y ∈ D.X, ∃ s : ℂ, (fun i => eval (C.θ 3 y) (P i)) = s • z y)
    {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) {s : ℂ} (s0 : s ≠ 0) (hs : ∀ i, s * C.θ 3 y i ∈ Alg_100) {i₀ : κ} (n : s ^ w * compare_compatible_matrix_images k (z y) (i₀, i₀) = 1)
    {σ : ℂ ≃+* ℂ} (hσ : ∀ a ∈ Alg_100, σ a = a) : ∀ x ∈ D.X, ∃ x' ∈ D.X, ∃ a : ℂ, a ≠ 0 ∧ C.θ 3 x' = a • σ ∘ C.θ 3 x ∧
      ∀ I, compare_compatible_matrix_images k (z x') I = a ^ w * σ (compare_compatible_matrix_images k (z x) I) := by
  obtain ⟨c, -⟩ := matrix_reduction_of_auxiliary_bounds D
  have unit_equation_ratio_height_le := hσ _ (zeta_mem_algebraic_numbers C three_pos dvd_rfl)
  have ex := C.ex 3 σ three_pos dvd_rfl unit_equation_ratio_height_le
  have matrix_coordinate_polynomial_of_nondegenerate : ∀ I, D.OrthogonalTripotentDecomposition 3 ((k + 1) * w) fun x => compare_compatible_matrix_images k (z x) I := fun I => by
    rw [add_one_mul, add_comm, mul_comm]; exact tripotent_decomposition_mul (exists_valuation_comparison_family _) (orthogonal_decomposition_pow (exists_valuation_comparison_family _) k)
  obtain ⟨G, invariant_eq_prod_one_sub_sq, g1⟩ : ∃ G : κ × κ → complex_coordinate_condition D.n ℝ → ℂ, (∀ I, D.OrthogonalTripotentDecomposition 3 ((k + 1) * w) (G I)) ∧ ∀ x ∈ D.X, ∀ x' (a : ℂ),
      C.θ 3 x' = a • σ ∘ C.θ 3 x → ∀ I, G I x' = a ^ w * σ (compare_compatible_matrix_images k (z x) I) := by
    choose Q bracket_quadratic_form_le definable_formula_exists_arrays using fun I => (wt.2 _ _).1 (matrix_coordinate_polynomial_of_nondegenerate I)
    choose Q' eva_104 definable_exists_finite_coefficient_data using fun I => cont_diff_and_polynomial_of_linear_generators 1 σ (bracket_quadratic_form_le I)
    exact ⟨fun I x => eval (C.θ 3 x) (Q' I), fun I => (wt.2 _ _).2 ⟨_, eva_104 I, fun _ _ => rfl⟩, fun x q x' a b I =>
      (definable_exists_finite_coefficient_data I (C.θ 3 x) (C.θ 3 x') a ((one_mulVec _).trans b)).trans (by rw [definable_formula_exists_arrays I x q])⟩
  have cr : ∀ I J, ∀ x ∈ D.X, G I x * compare_compatible_matrix_images k (z x) J - G J x * compare_compatible_matrix_images k (z x) I = 0 := fun I J => by
    obtain ⟨y, hy, i, n⟩ := P0
    refine (weight_submonoid.P.minimal_relation_of_independent_eval count_le_succ_height_mul_pi (fun x => eval (C.θ 3 x) (P i)) ((wt.2 _ _).2 ⟨_, (hP i).1, fun _ _ => rfl⟩).1
      (fun x => G I x * compare_compatible_matrix_images k (z x) J - G J x * compare_compatible_matrix_images k (z x) I) ((intertwining_condition D).sub_mem (tripotent_decomposition_mul (invariant_eq_prod_one_sub_sq I) (matrix_coordinate_polynomial_of_nondegenerate J)).1 (tripotent_decomposition_mul (invariant_eq_prod_one_sub_sq J) (matrix_coordinate_polynomial_of_nondegenerate I)).1)
      fun x' q => mul_eq_zero.2 (or_iff_not_imp_left.2 fun n => ?_)).resolve_left fun h => n (h y hy)
    obtain ⟨x, u, m, b⟩ := weight_submonoid.P.adjoin_generator_comparison C three_pos dvd_rfl unit_equation_ratio_height_le x' q
    obtain ⟨hx, -, a, -, complex_linear_part_basis⟩ := ex.2 x x' u m b
    obtain ⟨t, ht⟩ := par x hx
    obtain ⟨t', ht'⟩ := par x' q
    replace ht : ∀ j, eval (C.θ 3 x) (P j) = t * z x j := congrFun ht
    replace ht' : ∀ j, eval (C.θ 3 x') (P j) = t' * z x' j := congrFun ht'
    have t0 := left_ne_zero_of_mul ((ht' i).symm.trans_ne n)
    have : z x' = (t'⁻¹ * (a ^ e * σ t)) • σ ∘ z x := funext fun j => by
      have := ht' j
      rw [complex_linear_part_basis, valuation_embedding_separation σ (hP j).1 fun μ => hσ _ (weight_submonoid.P.mem_algebraic_numbers_iff_1.2 ((hP j).2 μ)), ht, map_mul, ← mul_assoc] at this
      exact ((eq_inv_mul_iff_mul_eq₀ t0).2 this.symm).trans (mul_assoc _ _ _).symm
    rw [g1 x hx x' a complex_linear_part_basis, g1 x hx x' a complex_linear_part_basis, this, homogeneous_coordinate_smul, homogeneous_coordinate_smul]
    ring
  haveI : Nonempty κ := ⟨i₀⟩
  choose! j hj using nz
  have m0 : ∀ x ∈ D.X, compare_compatible_matrix_images k (z x) (j x, j x) ≠ 0 := fun x q => mul_ne_zero (hj x q) (pow_ne_zero _ (hj x q))
  have g2 : ∀ x ∈ D.X, ∀ I, G (j x, j x) x / compare_compatible_matrix_images k (z x) (j x, j x) * compare_compatible_matrix_images k (z x) I = G I x :=
    fun x q I => by rw [div_mul_eq_mul_div, sub_eq_zero.1 (cr _ I x q), mul_div_cancel_right₀ _ (m0 x q)]
  have frame_residual := right_ne_zero_of_mul_eq_one n
  have lift_compatibility_of_intertwining := (valuation_bound_of_matrix_estimates _ _ _ (fun x => G (j x, j x) x / compare_compatible_matrix_images k (z x) (j x, j x)) (invariant_eq_prod_one_sub_sq (i₀, i₀)) (matrix_coordinate_polynomial_of_nondegenerate (i₀, i₀)) (exists_differentiable_local_chart c (fun I => (invariant_eq_prod_one_sub_sq I).1.1) (fun I => (matrix_coordinate_polynomial_of_nondegenerate I).1.1)
    (fun x q => ⟨_, m0 x q⟩) g2) fun x q => (g2 x q _).symm).resolve_left fun h => frame_residual (h y hy)
  have level_subgroup_of_matrix_and_polynomial := (g2 y hy (i₀, i₀)).trans (g1 y hy y (s⁻¹ * σ s) (funext fun i => ((eq_inv_mul_iff_mul_eq₀ s0).2
    ((hσ _ (hs i)).symm.trans (map_mul σ _ _))).trans (mul_assoc _ _ _).symm) _)
  rw [mul_pow, mul_assoc, ← map_pow, ← map_mul, n, map_one, mul_one, inv_pow, ← eq_inv_of_mul_eq_one_right n,
    mul_eq_right₀ frame_residual] at level_subgroup_of_matrix_and_polynomial
  intro x hx
  obtain ⟨x', u, m, b⟩ := ex.1 x hx
  obtain ⟨-, q, a, a0, e⟩ := ex.2 x x' u m b
  exact ⟨x', q, a, a0, e, fun I => by rw [← g1 x hx x' a e, ← g2 x' q I, (lift_compatibility_of_intertwining x' q).trans ((lift_compatibility_of_intertwining y hy).symm.trans level_subgroup_of_matrix_and_polynomial), one_mul]⟩
theorem bounded_arithmetic_theta_mul {A : Type} [Fintype κ] {X : Set A} {B B' : ℝ} {d : ℕ} {a : A → ℂ} {b : A → κ → ℂ}
    (h : BoundedArithmeticTheta X B k (fun x => d * a x) b) (e : ℕ) (l : B + e ≤ B') : BoundedArithmeticTheta X B' k (fun x => (d * e : ℕ) * a x) b :=
  bounded_arithmetic_theta_mono_congr_1 ((polynomial_differentiation_property _ _ κ _ _ e _ 1 _ _ 0 one_pos h).2.2.2.1 e ⟨isIntegral_natCast e, fun σ => by
    rw [map_natCast, norm_natCast]; exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)⟩) l
      fun _ _ => by push_cast; ring
theorem eventually_norm_sub_fderiv_le_second_variable {ι : Type} [Fintype ι] {p : ι → ℕ → ℝ → Prop} (m : ∀ i d B, p i d B → ∀ (e : ℕ) B', B + e ≤ B' → p i (d * e) B')
    (h : ∀ i, ∃ d B, 0 < d ∧ p i d B) : ∃ d B, 0 < d ∧ ∀ i, p i d B := by
  choose d B d0 h using h
  choose e he using fun i => Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  obtain ⟨A, hA⟩ := Finite.bddAbove_range fun i => B i + e i
  exact ⟨_, A, Finset.prod_pos fun i _ => d0 i, fun i => he i ▸ m i _ _ (h i) _ _ (hA ⟨i, rfl⟩)⟩

theorem dou_100 (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (iq : bounded_arithmetic_theta_after_scaling) : arithmetic_field_condition_2 := by
  rintro D C r w z Δ ⟨y, hy, η, -, s, s0, hs⟩ em ⟨wei_121, -, e, P, hP, P0, par⟩
  obtain ⟨k, wt⟩ := (def_100 C).full
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 wt.1
  have nz : ∀ x ∈ D.X, ∃ i, z x i ≠ 0 := fun x q => (em.exists_nilpotent_stabilizer x q).elim fun a h =>
    Function.ne_iff.1 fun e => h.1 ((congrArg _ e).trans (dotProduct_zero a))
  obtain ⟨i₀, n⟩ := nz y hy
  have n := mul_ne_zero (pow_ne_zero w s0) (mul_ne_zero n (pow_ne_zero k n))
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (s ^ w * compare_compatible_matrix_images k (z y) (i₀, i₀))⁻¹ wt.1
  have family_projection_1 := ne_zero_pow k.succ_ne_zero (hρ.trans_ne (inv_ne_zero n))
  have exists_valuation_comparison_family := fun i => tripotent_decomposition_const_mul (em.exists_valuation_comparison_family i) ρ
  replace nz := fun x q => (nz x q).imp fun i => mul_ne_zero family_projection_1
  have key := @coordinate_bound_of_nonvanishing D _ k w matrix_reduction_of_auxiliary_bounds count_le_succ_height_mul_pi C wt (fun x => ρ • z x) exists_valuation_comparison_family nz em.valuation_bound_of_matrix_estimates e P hP P0 (fun x q => (par x q).elim fun t h =>
    ⟨t / ρ, by rw [smul_smul, div_mul_cancel₀ _ family_projection_1, h]⟩) y hy s s0 (fun i => weight_submonoid.P.mem_algebraic_numbers_iff_1.2 (hs i).1.tower_top.isAlgebraic) i₀ (by
      rw [show compare_compatible_matrix_images k (ρ • z y) _ = _ from homogeneous_coordinate_smul ρ (.refl ℂ) _ _, hρ, mul_left_comm]; exact inv_mul_cancel₀ n)
  have it : ∀ i, W.Int D.X Set.univ (k + 1) (fun x => C.θ 3 x i ^ w) fun x => ρ • z x := fun i =>
    (em.int 3 (k + 1) _ three_pos (tripotent_decomposition_const_mul (weight_submonoid.P.tripotent_decomposition_pow (weight_submonoid.P.coordinate_decomposition wt i) w) (ρ ^ (k + 1))⁻¹)).imp fun _ q => ⟨q.1, q.2.1, fun x m => by
      have := (W.ValuedFieldIntegration.eval_weighted_homogeneous_smul_1 (RingHom.id ℂ) (fun n => (q.2.1 n).1) ρ _ _).trans (mul_eq_zero_of_right _ (q.2.2 x m))
      rwa [mul_inv_cancel_left₀ (pow_ne_zero _ family_projection_1)] at this⟩
  change ∀ i, D.OrthogonalTripotentDecomposition 3 w fun x => (ρ • z x) i at exists_valuation_comparison_family
  change ∀ x ∈ D.X, ∃ i, (ρ • z x) i ≠ 0 at nz
  obtain ⟨d, B, d0, h⟩ := eventually_norm_sub_fderiv_le_second_variable (p := Sum.elim (fun i d B => BoundedArithmeticTheta D.X B w (fun x => d * (ρ • z x) i ^ (k + 1)) (C.θ 3))
    fun i d B => BoundedArithmeticTheta D.X B (k + 1) (fun x => d * C.θ 3 x i ^ w) fun x => ρ • z x)
    (by rintro (i | i) d B h e B' l <;> exact bounded_arithmetic_theta_mul h e l) (by
      rintro (i | i)
      · obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := (wt.2 _ _).1 (weight_submonoid.P.tripotent_decomposition_pow (exists_valuation_comparison_family i) (k + 1))
        refine iq _ _ _ _ _ _ ⟨Polynomial.X - Polynomial.C Q, Polynomial.monic_X_sub_C Q, fun m => ⟨?_, fun _ => trivial⟩,
          fun x q => by rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]; exact sub_eq_zero.2 (definable_formula_exists_arrays x q)⟩ fun σ c x q => ?_
        · rw [Polynomial.natDegree_X_sub_C]
          rcases m with _ | _ | m
          exacts [by simpa using bracket_quadratic_form_le.neg, by simpa using isHomogeneous_one _ _, by
            simpa [Polynomial.coeff_X] using isHomogeneous_zero _ _ _]
        · obtain ⟨x', q', a, a0, e1, e2⟩ := key c x q
          exact ⟨x', q', a⁻¹, by rw [e1, inv_smul_smul₀ a0], by
            rw [pow_succ', pow_succ', inv_pow]; exact (eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ a0)).2 (e2 (i, i)).symm⟩
      refine iq _ _ _ _ _ _ (it i) fun σ c x q => ?_
      obtain ⟨x', q', a, a0, e1, e2⟩ := key c x q
      obtain ⟨j, n⟩ := nz x' q'
      generalize ρ • z x = u at e2 ⊢
      refine ⟨x', q', σ (u j) / (ρ • z x') j, ?_⟩
      generalize ρ • z x' = u' at e2 n ⊢
      simp only [compare_compatible_matrix_images, map_mul, map_pow] at e2
      have n' := (e2 (j, j)).symm.trans_ne (mul_ne_zero n (pow_ne_zero k n))
      refine ⟨funext fun l => ?_, ?_⟩
      · show σ (u l) = _ * u' l
        rw [div_mul_eq_mul_div, eq_div_iff n]
        exact mul_right_cancel₀ (pow_ne_zero k n) (by linear_combination σ (u l) * e2 (j, j) - σ (u j) * e2 (l, j))
      · rw [e1, div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ n), pow_succ' (u' j), e2 (j, j), map_pow]
        show _ = _ * (a * σ (C.θ 3 x i)) ^ w
        ring)
  exact ⟨ρ, d, k + 1, B, family_projection_1, d0, wt.1, fun i => h (.inl i), fun i => h (.inr i)⟩

end finite_scale_index.idempotent_component_hom.Q

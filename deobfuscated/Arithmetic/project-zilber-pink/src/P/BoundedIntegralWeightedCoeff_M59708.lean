import P.InvariantSiegelFamily_M39453
import P.ExistsExponentialCountingParameters_M66790

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.field_predicate.H
export finite_scale_index.smooth_action_condition_1 (BoundedAlgebraicInteger bounded_complex_family galois_label_integrality_condition BoundedArithmeticTheta WeightedIrreducibilityBounds siegel_family_number_field_valuation_condition polynomial_group_condition polynomial_system_condition_28 square_corner_polynomial_hypothesis analytic_polynomial_condition_4 differential_growth_estimate EmbeddingParameters GaloisRigidEquations analytic_growth_hypothesis_1 kronecker_local_valuation_condition iterate_growth_polynomial_condition galois_rigid_equations_of_embedding_parameters Inv_100 number_field_absolute_value_comparison integral_differential_condition_2 differential_integrality_condition_2 even_theta_independence)
open MvPolynomial Matrix W W.IntegralPolynomials_2 polynomial_differential_condition_15.A Filter Topology
variable {A κ : Type} [Fintype κ] {Y : Set A} {z : A → κ → ℂ} {σ τ : Type} {d : ℕ}

theorem bounded_integral_weighted_coeff [Fintype τ] [DecidableEq τ] (M : Option τ × κ → ℕ) (D : ℕ) (hM : ∀ i, M i ≤ D) (w : FiniteEvaluationScheme (Option τ) d → ℂ) {B : ℝ}
    (hw : ∀ μ, BoundedAlgebraicInteger B (w μ)) (ν : κ →₀ ℕ) : BoundedAlgebraicInteger (Fintype.card (FiniteEvaluationScheme (Option τ) d) + (d + d * (Fintype.card κ * D)) + B)
      ((aeval (L (M ·)) (pderiv none (G w))).coeff ν) := by
  choose c c1 c2 using fun μ : FiniteEvaluationScheme _ d => coeff_substituted_partial_derivative M D hM μ ν
  obtain ⟨φ, hφ⟩ : ∃ φ : MvPolynomial (Option τ) ℂ →ₗ[ℂ] ℂ, ∀ F, φ F = (aeval (L (M ·)) (pderiv none F)).coeff ν :=
    ⟨lcoeff ℂ ν ∘ₗ (aeval (L (M ·))).toLinearMap ∘ₗ (pderiv none).toLinearMap, fun _ => rfl⟩
  have ex : ∀ x : ℝ, x ≤ Real.exp x := fun x => by linarith [Real.add_one_le_exp x]
  have := smooth_action_condition_1.P.polynomial_expression_bound_map_of_monomials (B' := Fintype.card (FiniteEvaluationScheme (Option τ) d) + (d + d * (Fintype.card κ * D))) Finset.univ (fun μ => c μ) w
    (fun μ _ => hw μ) ((Finset.sum_le_card_nsmul _ _ (d * (Fintype.card κ * D + 1) ^ d : ℝ) fun μ _ => by
      rw [Int.cast_natCast, Nat.abs_cast]; exact_mod_cast c1 μ).trans (by
      rw [Finset.card_univ, nsmul_eq_mul, Real.exp_add, Real.exp_add, Real.exp_nat_mul]
      gcongr
      exacts [ex _, ex _, Real.add_one_le_exp _]))
  rw [← hφ, linear_map_expansion_dot_product]
  simpa only [hφ, c2, Int.cast_natCast, dotProduct] using this
theorem analytic_bound_of_arithmetic_data [Fintype τ] [DecidableEq τ] {e Δ Q N : ℕ} {B : ℝ} (h : WeightedIrreducibilityBounds Y 1 z e Δ Q B) (hB : 0 ≤ B) (hQ : d ≤ Q) (M : Option τ × κ → ℕ)
    (D : ℕ) (hM : ∀ i, M i ≤ D) (hN : Fintype.card (FiniteEvaluationScheme (Option τ) d) = N) (v : FiniteEvaluationScheme _ d → ℂ) (wed_100 : CanonicalAnticommutationRelations Y z (M ·) (G v))
    (φ : _ →ₗ[ℂ] ℂ) (h0 : φ (G v) ≠ 0) : ∃ v : FiniteEvaluationScheme _ d → ℂ, CanonicalAnticommutationRelations Y z (M ·) (G v) ∧ φ (G v) ≠ 0 ∧ ∀ ν,
      BoundedAlgebraicInteger (N + (d + d * (Fintype.card κ * D)) + N * (d * (Fintype.card κ * D + B) + N)) ((aeval (L (M ·)) (pderiv none (G v))).coeff ν) := by
  obtain ⟨S, sY, s1, s2⟩ := h.homogeneous_system_of_integral_extension
  choose! l analytic_at_of_local_condition l1 using s1
  have ex : ∀ x : ℝ, x ≤ Real.exp x := fun x => by linarith [Real.add_one_le_exp x]
  have zc : ∀ y ∈ S, l y • z y ∈ hypersurface_coefficient_family Y 1 z := fun y hy P hP => hP _ ⟨y, sY hy, l y, by simp [_root_.funext_iff]⟩
  have sp := smooth_action_condition_1.P.integral_linear_independence S _ (fun y (μ : FiniteEvaluationScheme _ d) => eval (weighted_derivative_sequence (M ·) (l y • z y)) (local_congruence_of_intertwining μ)) (d * (Fintype.card κ * D + B)) N
    (by positivity) (fun y μ => by
      rw [local_congruence_of_intertwining, eval_monomial, one_mul, Finsupp.prod_pow]
      refine smooth_action_condition_1.P.mono (smooth_action_condition_1.P.witt_filtration_finset_prod _ _ (fun o => μ.1 o * (Fintype.card κ * D + B)) fun o _ => smooth_action_condition_1.P.pow ?_ _) ?_
      · simpa [weighted_derivative_sequence] using smooth_action_condition_1.P.polynomial_expression_bound_map_of_monomials Finset.univ (fun i => M (o, i)) _ (fun i _ => l1 y y.2 i) (le_trans (by
          simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => (M (o, i) : ℝ)) D fun i _ => Nat.cast_le.2 (hM _))
          (ex (Fintype.card κ * D)))
      · rw [← Finset.sum_mul, ← Nat.cast_sum, monomial_sum_eq_prod])
    ((Submodule.finrank_le _).trans (by simpa using hN.le)) v fun y => (eval_expansion_dot_product _ v).symm.trans (wed_100 _ (zc y y.2))
  rw [linear_map_expansion_dot_product] at h0
  obtain ⟨w, ⟨tez_100, twm_100⟩, wei_121⟩ := exists_independent_subfamily_span_eq sp h0
  rw [← linear_map_expansion_dot_product] at wei_121
  refine ⟨w, exists_annihilating_coefficient_matrix.1 ((weighted_matrix_eq_zero_iff (homogeneous_linear_substitution _ (homogeneous_of_coefficients w))).2 (s2 d hQ _ (homogeneous_linear_substitution _ (homogeneous_of_coefficients w)) fun y hy => ?_)), wei_121, fun ν => ?_⟩
  · have := (eval_expansion_dot_product _ w).trans (tez_100 ⟨y, hy⟩)
    rw [weighted_derivative_sequence_smul_1, ev_algebra_map_mul (homogeneous_of_coefficients w)] at this
    rw [eval_aeval_eq_eval_weighted_derivative_sequence]
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (analytic_at_of_local_condition y hy))
  · have := bounded_integral_weighted_coeff M D hM w twm_100 ν
    rwa [hN] at this
theorem exists_places_discriminant_bound : kronecker_local_valuation_condition := by
  classical
  refine fun e => ⟨((e + 1) ^ (e + 1) + 1) * (e + 2) * 9, fun A κ _ Y z Δ B hB h hs => ?_⟩
  generalize hE : (e + 1) ^ (e + 1) = E at h ⊢
  obtain ⟨d, hδ⟩ : ∃ d, (e + 1) * (Δ * (e + 1) ^ e) = d := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card (FiniteEvaluationScheme (Option (Fin (e + 1))) d) = N := ⟨_, rfl⟩
  have d1 : d + 1 ≤ (Δ + 2) ^ (E + 1) := by
    have : E < (Δ + 2) ^ E := Nat.lt_pow_self (by omega)
    rw [← hδ, mul_left_comm, ← pow_succ', hE, pow_succ]
    nlinarith
  have d2 : ∀ j ≤ e + 2, (d + 1) ^ j ≤ (Δ + 2) ^ ((E + 1) * (e + 2)) := fun j hj =>
    (Nat.pow_le_pow_right (by omega) hj).trans (by rw [pow_mul]; exact Nat.pow_le_pow_left d1 _)
  have d3 := (hN ▸ card_evaluation_scheme_le _ d).trans (d2 _ (by simp))
  have analytic_complexity_bound := d2 1 (by omega)
  have valuation_bound_of_zero_free_polydisc := (Nat.pow_le_pow_left (by omega : d - 1 + 1 ≤ d + 1) e).trans (d2 e (by omega))
  have derivation_six_eq_zero : Δ + 2 ≤ (Δ + 2) ^ ((E + 1) * (e + 2)) := Nat.le_self_pow (by positivity) _
  have c0 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have padic_field_derivation : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have tez_100 : (Δ + Fintype.card κ + B + 2 : ℝ) ≤ (Δ + Fintype.card κ + B + 2) ^ ((E + 1) * (e + 2)) :=
    le_self_pow₀ (by linarith) (by positivity)
  have twm_100 : (((Δ + 2) ^ ((E + 1) * (e + 2)) : ℕ) : ℝ) ≤ (Δ + Fintype.card κ + B + 2) ^ ((E + 1) * (e + 2)) := by
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [pow_mul] at h
  rw [pow_mul, pow_mul (_ : ℝ)]
  generalize (Δ + 2) ^ ((E + 1) * (e + 2)) = U at *
  generalize (Δ + Fintype.card κ + B + 2 : ℝ) ^ ((E + 1) * (e + 2)) = W at *
  have triple_sub_one_mul_eq_zero : U + U * U ≤ U ^ 9 := le_trans (by nlinarith [Nat.mul_le_mul_right (U * U) (show 2 ≤ U by omega)])
    (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ 9))
  rw [pow_one] at analytic_complexity_bound
  have hW := exists_exponential_counting_parameters N d _ B W (Nat.cast_nonneg _) (Nat.cast_nonneg _) c0 hB (le_trans (Nat.cast_le.2 d3) twm_100)
    (le_trans (Nat.cast_le.2 (by omega : d ≤ U)) twm_100) (by linarith) (by linarith) (by linarith)
  choose 𝒟 e1 e2 using fun y : Y => show ∃ 𝒟 : MvPolynomial κ ℂ, eval (z y) 𝒟 ≠ 0 ∧ 𝒟.IsHomogeneous (d - 1) ∧
      (∀ μ, BoundedAlgebraicInteger (W ^ 9) (𝒟.coeff μ)) ∧ ∀ k f i (P Q : MvPolynomial κ ℂ), Int Y Set.univ k f z → P.IsHomogeneous (i + k) →
      Q.IsHomogeneous i → (∃ y ∈ Y, eval (z y) Q ≠ 0) → (∀ y ∈ Y, f y * eval (z y) Q = eval (z y) P) → ∃ R : MvPolynomial κ ℂ,
      R.IsHomogeneous (d - 1 + k) ∧ ∀ y ∈ Y, eval (z y) Q ≠ 0 → f y * eval (z y) 𝒟 = eval (z y) R by
    obtain ⟨Φ, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound⟩ := hs y y.2
    have : IsDomain (BoundedProductRing Y 1 z) := bounded_product_ring_is_domain h.minimal_relation_of_independent_eval ⟨y, y.2⟩
    rw [← homogeneous_vanishing_locus_description, ← p2] at closed_pair_orbit_bound
    obtain ⟨M, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2, v, core_condition_22, linear_independence_eq⟩ := exists_quartic_duplication_matrix h.deg p1 transpose_mul_form_eq_form_mul closed_pair_orbit_bound (p2 ▸ projection_eq_of_bracket_eq_zero) (fun P hP => hP _ ⟨y, y.2, 1, by simp [p2]⟩) hδ hN
    obtain ⟨w, t1, t2, matrix_submodule_bound_combined⟩ := analytic_bound_of_arithmetic_data h hB (by omega) M _ m1 hN v core_condition_22 _ linear_independence_eq
    exact ⟨_, by rw [eval_aeval_eq_eval_weighted_derivative_sequence, ← p2, ← valuation_witness_eq_eval_pderiv]; exact t2, homogeneous_linear_substitution _ (homogeneous_of_coefficients w).pderiv, fun μ => smooth_action_condition_1.P.mono (matrix_submodule_bound_combined μ) (by push_cast; exact hW),
      homogeneous_relation_on_product_ring dot_product_singleton_words ad_cube_apply_eq_ad_apply number_field_polynomial_data_2 (homogeneous_of_coefficients w) t1⟩
  obtain ⟨m, m1, I, ⟨J, derivation_coordinate_eq_sum⟩, deriv_eq_sub_base_value⟩ := exists_nonzero_balancing_minor (fun y q : Y => eval (z y) (𝒟 q)) (Δ * (d - 1 + 1) ^ e) fun r J blo_104 =>
    h.deg (d - 1) r (fun i => 𝒟 (J i)) (fun i => (e2 (J i)).1) blo_104
  refine ⟨d - 1, m, 𝒟 ∘ J, le_trans (add_le_add (by omega) (m1.trans (Nat.mul_le_mul (by omega) valuation_bound_of_zero_free_polydisc))) triple_sub_one_mul_eq_zero, fun y hy => ?_,
    fun j => e2 (J j)⟩
  obtain ⟨c, hc⟩ := deriv_eq_sub_base_value J derivation_coordinate_eq_sum ⟨y, hy⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((hc ⟨y, hy⟩).symm.trans_ne (e1 ⟨y, hy⟩))
  exact ⟨j, right_ne_zero_of_mul hj⟩

end finite_scale_index.polynomial_differentiation_condition_1.field_predicate.H

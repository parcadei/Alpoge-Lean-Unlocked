import P.BoundedIntegralWeightedCoeff_M59708
import P.ExistsPositiveTraceRatio_M89270
import P.PadicComplexValuationPartialDeriv_M03807
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.field_predicate.H
open MvPolynomial Matrix W W.IntegralPolynomials_2 polynomial_differential_condition_15.A Filter Topology
variable {A κ : Type} [Fintype κ] {Y : Set A} {z : A → κ → ℂ} {σ τ : Type} {d : ℕ}
theorem smooth_action_polynomial_condition : finite_scale_index.smooth_action_condition_1.polynomial_iteration_condition_1 := by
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

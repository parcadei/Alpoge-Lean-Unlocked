import P.LiftWittPolynomials_M08444
import P.ExistsUpperTriangularFactor_M34259

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial ConstantTuple_1 ConstantTuple_1.submodule_growth_condition w_arith.E.finsupp_integer_weight_compatibility.PolynomialRelations_3
open w_arith.E.finsupp_integer_weight_compatibility (augmented_variable_index aeval_sum_eq_zero_iff packing_parameter_bound_1 exists_integral_lift_of_integer trace_projected_ad_mul_ad augmented_weights weighted_polynomial_atlas_transform augmented_variable_hom weighted_polynomial_submodule augmented_weight_submodule exists_nonzero_integer_specialization polynomial_relation_existence_condition mv_polynomial_presentation_condition integer_specialization_conversion_condition matrix_transform_condition_1 triple_packing_mul_cube augmented_witt_coordinate augmented_witt_coordinates)

theorem weighted_polynomial_reduction_holds : weighted_polynomial_reduction_2 := by
  classical
  intro hH hΦ hB _ hP hR ι κ _ _ n s k hn integer_ring_criterion_of_saturation τ u p _ ρ E hτ hρ
  rintro _ ⟨B, weight_le, rfl⟩ A hA
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have law := hH ι Unit (m + 1) s k hn τ p (PrimeLocalAnalysis.padic_matrix_set_transform p)
  have h_loc_18230 := fun l => w_arith.E.finsupp_integer_weight_compatibility.polynomial_product_bound.lift_le_mul_sq (m + 1) k τ l (hτ l).2
  have hw : ∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (exists_integral_lift_of_integer (m + 1) k τ) a ≤ E i := fun i => (hρ i).2.1
  obtain ⟨dA, h_loc_7880⟩ := (hΦ ι Unit (m + 1) s k hn τ p (PrimeLocalAnalysis.padic_matrix_set_transform p) A).2.2.1 k (((m + 1 + 1) * k ^ 2 : ℕ) * k) hA
    (mem_iff_support_weight_le.2 fun a ha => (adjoint_bound_mono (ω' := fun _ => (((m + 1 + 1) * k ^ 2 : ℕ) : ℝ))
      (fun l => Nat.cast_le.2 (h_loc_18230 l)) a).trans (by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mem_iff_support_weight_le.1 hA a ha) (Nat.cast_nonneg _))
        simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, nsmul_eq_mul]
        exact Finset.sum_congr rfl fun v _ => by ring))
  have fac := exists_upper_triangular_factor (r := lift_witt_polynomials p (m + 1) (relativeLogHeight_1 (s := s) (m + 1) k τ E ρ u)) (c := k * ((m + 1 + 1) * k ^ 2))
    (fun i => (hρ i).2.2.trans (le_of_eq (by ring)))
    (fun i => hB ι Unit (m + 1) s k τ p (PrimeLocalAnalysis.padic_matrix_set_transform p) (E i)) (hR ι κ (m + 1) s k τ u p ρ E hw)
  have phi := hP ι κ (m + 1) s k hn τ u p ρ E hw
  have log_terms_le_fractional_powers : k * ((m + 1 + 1) * k ^ 2) * (2 * k) + (m + 1 + 1) * k ^ 2 * k + 3 * ((m + 1) * k) ≤ triple_packing_mul_cube (m + 1) k := by
    have exists_uniform_valuation_bound_of_is_algebraic : ∀ a ≤ 5, (m + 2) * k ^ a ≤ (m + 2) * k ^ 5 := fun a ha =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
    have h2 := exists_uniform_valuation_bound_of_is_algebraic 4 (by norm_num)
    have h3 := exists_uniform_valuation_bound_of_is_algebraic 3 (by norm_num)
    have h4 := exists_uniform_valuation_bound_of_is_algebraic 1 (by norm_num)
    rw [triple_packing_mul_cube, packing_parameter_bound_1]
    nlinarith
  have exi_138 : 2 * k ≤ trace_projected_ad_mul_ad k := by
    have := Nat.le_self_pow (show 8 ≠ 0 by norm_num) k
    rw [trace_projected_ad_mul_ad]
    omega
  generalize augmented_variable_hom (s := s) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) k τ = Φ at dA h_loc_7880 phi ⊢
  generalize hz : (Sum.elim (fun i => augmented_witt_coordinate (ι := ι) (φ := Unit) (s := s) p (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) (E i))
    fun i => WittVector.map (exists_nonzero_integer_specialization (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) m.succ_pos).toRingHom
      (lift_witt_polynomials p (m + 1) (relativeLogHeight_1 (s := s) (m + 1) k τ E ρ u) (.inl i))) = z at fac
  have e : Φ (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (lift_witt_polynomials p (m + 1) ρ) B) = ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : κ ⊕ κ => m + 1) z
      (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun i => exists_universal_support_polynomial p (fun _ : κ ⊕ κ => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (.inl i) *
        exists_universal_support_polynomial p (fun _ : κ ⊕ κ => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (.inr i)) B) := by
    rw [map_coordinate_eval, map_coordinate_eval]
    refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun i => ?_) B
    have t := fun y => truncate_eval_universal_witt (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (dep := fun _ : κ ⊕ κ => m + 1) z y
    have t1 := MultivariatePolynomial_2.truncate_eq_iff_coeff_eq.2 fun j hj => (phi i j (Nat.lt_succ_of_le hj)).1
    have t2 : WittVector.truncate (m + 1) (z (.inr i)) = WittVector.truncate (m + 1)
        (eval₂ (WittVector.map C) (augmented_witt_coordinates p (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1))
          (weighted_homogenization (s := s) (exists_integral_lift_of_integer (m + 1) k τ) (E i) (ρ i))) :=
      MultivariatePolynomial_2.truncate_eq_iff_coeff_eq.2 fun j hj => by rw [← hz]; exact (phi i j (Nat.lt_succ_of_le hj)).2
    refine t1.trans ?_
    simp only [WittCoordinateLift.map] at t ⊢
    rw [map_mul, map_mul, map_mul, t, t, t2, ← hz]
    rfl
  obtain ⟨Z, int_109⟩ : ∃ Z : Submodule (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : augmented_variable_index ι Unit s => m + 1), ∀ X, X ∈ Z ↔
      X * Φ A ∈ weight_filtration_1 p _ _ (augmented_weights (m + 1) k τ) (triple_packing_mul_cube (m + 1) k) ∧ weighted_polynomial_atlas_transform p _ (m + 1) k hn τ (triple_packing_mul_cube (m + 1) k) (X * Φ A) ∈
        associated_submodule_2 p _ (m + 1) (trace_projected_ad_mul_ad k) (lift_witt_polynomials p (m + 1) (relativeLogHeight_1 (s := s) (m + 1) k τ E ρ u)) *
          weight_filtration_1 p _ _ 1 (2 * (triple_packing_mul_cube (m + 1) k : ℝ)) :=
    ⟨(weight_filtration_1 p _ _ (augmented_weights (m + 1) k τ) (triple_packing_mul_cube (m + 1) k) ⊓
      (associated_submodule_2 p _ (m + 1) (trace_projected_ad_mul_ad k) (lift_witt_polynomials p (m + 1) (relativeLogHeight_1 (s := s) (m + 1) k τ E ρ u)) *
        weight_filtration_1 p _ _ 1 (2 * (triple_packing_mul_cube (m + 1) k : ℝ))).comap ({
          toFun := weighted_polynomial_atlas_transform p _ (m + 1) k hn τ (triple_packing_mul_cube (m + 1) k)
          map_add' := fun F G => (law _ 0 F G).2.2.1
          map_smul' := fun c F => (law _ 0 F F).2.2.2.1 c } : _ →ₗ[PrimeLocalAnalysis.padic_matrix_set_transform p] _)).comap
      (LinearMap.mulRight _ (Φ A)), fun _ => Iff.rfl⟩
  rw [AlgHom.toLinearMap_apply, map_mul, ← int_109, e]
  refine submodule_growth_condition.tensor_map_of_pure_tensor_formula _ fun a ha => ?_
  have lo := mem_filtration_iff_support.1 (right_variable_mem_weighted_submodule weight_le).1 a ha
  have hi := mem_iff_support_weight_le.1 (right_variable_mem_weighted_submodule weight_le).2 a ha
  obtain ⟨N, β, a', e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions, eval_zero_combination_eq_sq⟩ := fac a
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have com_109 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have n1 : (N : ℝ) / (p : ℝ) ^ m ≤ (k * ((m + 1 + 1) * k ^ 2) : ℕ) * ((2 : ℕ) * (k : ℝ)) :=
    ((div_le_iff₀ hp).2 finite_prime_condition_of_max_valuation_diff).trans (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _))
  have n0 : 0 ≤ (N : ℝ) / (p : ℝ) ^ m := by positivity
  have power_growth_estimate_of_le_pow := mul_le_mul_of_nonneg_left hi m0
  have galois_measure_condition_3 := (Nat.cast_le (α := ℝ)).2 log_terms_le_fractional_powers
  have bracket_quadratic_form_le : (0 : ℝ) ≤ (m + 1 + 1) * k ^ 2 * k := by positivity
  have definable_formula_exists_arrays : (0 : ℝ) ≤ m * k := by positivity
  push_cast at n1 power_growth_estimate_of_le_pow galois_measure_condition_3 dA h_loc_7880 hi
  obtain ⟨N', hN'⟩ : ∃ N', p ^ m * triple_packing_mul_cube (m + 1) k = N + N' := Nat.exists_eq_add_of_le (by
    have : (N : ℝ) ≤ triple_packing_mul_cube (m + 1) k * (p : ℝ) ^ m := (div_le_iff₀ hp).1 (by linarith)
    rw [mul_comm]
    exact_mod_cast this)
  have polynomial_bound_by_sixth_power : (N' : ℝ) / (p : ℝ) ^ m = triple_packing_mul_cube (m + 1) k - N / (p : ℝ) ^ m := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hp.ne', add_comm, mul_comm]
    exact_mod_cast hN'.symm
  have tez_100 := specialization_mem_augmented_weight e2
  have twm_100 : β * Φ A ∈ weight_filtration_1 p _ _ (augmented_weights (m + 1) k τ) (N' / (p : ℝ) ^ m) := wef_100 (by linarith) (mul_mem_weight_filtration_add_2 integral_polynomial_hypothesis_of_aux_conditions dA)
  rw [int_109, e1, mul_assoc]
  refine ⟨wef_100 (by linarith) (mul_mem_weight_filtration_add_2 (mem_weighted_submodule_iff_filtration.1 tez_100) twm_100), ?_⟩
  rw [weighted_polynomial_atlas_transform, Nat.add_sub_cancel, hN', (law N N' _ _).1 tez_100 (mem_weighted_submodule_iff_filtration.2 twm_100), (law N 0 0 _).2.2.2.2.2.2.2.2 e2]
  refine Submodule.mul_mem_mul ⟨monomial a' 1, ⟨mem_filtration_iff_support.2 fun x hx => ?_, mem_iff_support_weight_le.2 fun x hx => ?_⟩, rfl⟩
    (wef_100 ?_ ((law N' 0 _ 0).2.2.2.2.2.1 _ (mul_mem_weight_filtration_add_2 eval_zero_combination_eq_sq h_loc_7880)))
  · rwa [Finset.mem_singleton.1 (support_monomial_subset hx), spe_100]
  · rw [Finset.mem_singleton.1 (support_monomial_subset hx), spe_100]
    refine ((adjoint_bound_mono (fun l => ?_) a).trans hi).trans (by exact_mod_cast exi_138)
    unfold coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero
    split_ifs <;> simp
  · rw [Nat.add_sub_cancel]
    linarith

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility

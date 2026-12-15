import P.NormBoundOfValuationCondition_M99972
import P.LinearFactorPowDvdOfWeightGap_M17358
import P.VanishingOfHomogeneousSaturation_M02492
import P.EtaleSolutionProductRatio_M93964
import P.ContDiffClmApplyOfContDiff_M83947

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.polynomial_differential_condition_15.H.F
open MvPolynomial W W.IntegralPolynomials_2 A V K
open PolynomialDifferentials_4 (AnalyticActionHypotheses)
open SiegelGeometry.F (Alg_100)
theorem quartic_duplication_bound (e c : ℕ) (rel : PolynomialMethods.polynomial_differential_condition_11.norm_sq_mul_pow_le_sum_of_squares (fun h : siegel_family_number_field_valuation_condition => h e) c) : PolynomialMethods.polynomial_differential_condition_11.norm_sq_mul_pow_le_sum_of_squares (fun _ : True => exists_quartic_duplication_matrix e) c := by
  intro κ Λ _ _ ω j Y k k' a p h b l com_109 kY hi hr hd uniform_bound_self_adjoint_integral_matrix exists_subst_hom_preserving_constant exi_122 p0 hx H
  obtain ⟨M, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := integer_specialization_nonvanishing (Δ := det_linear_evaluations_eq_det_mul_det e (Fintype.card κ) Y) hi hd (by
    simpa only [eval_local_parameter, det_linear_evaluations_eq_det_mul_det, Nat.cast_id] using coefficient_bound_of_algebraic_independence _ ω hr (wt := 1) (p := fun o => local_parameter (b o)) fun o => local_parameter_total_degree_le ((exists_subst_hom_preserving_constant o).1.trans (mul_one Y).ge)) exi_122 p0 hx H
  have hM : ∀ t, ∑ i, |(M t i : ℝ)| ≤ Real.exp (evr_100 e (Fintype.card κ) Y : ℕ) := fun t => by
    have := m1 t
    rw [evr_100]
    simp only [Nat.cast_id]
    generalize (e + 1) * (det_linear_evaluations_eq_det_mul_det e (Fintype.card κ) Y * (e + 1) ^ e * 1) = δ at this ⊢
    rw [Nat.cast_mul, Real.exp_nat_mul]
    refine (show _ ≤ ((2 * (δ + 1) : ℕ) : ℝ) ^ Fintype.card (Option Λ) by exact_mod_cast this).trans ((pow_le_pow_right₀ (by
      exact_mod_cast (by omega : 1 ≤ 2 * (δ + 1))) l).trans ?_)
    gcongr
    linarith [Real.add_one_le_exp (2 * (δ + 1) : ℕ)]
  let q : Option (Fin (e + 1)) → MvPolynomial κ ℂ := fun o => o.elim (local_parameter a) (affine_lie_morphism_of_torsion_fixed M fun i => local_parameter (b i))
  have hq : (fun v o => eval v (q o)) = fun v (o : Option _) => o.elim (specialize_integer_variables v a) (affine_lie_morphism_of_torsion_fixed M fun i => specialize_integer_variables v (b i)) := by
    funext v o; cases o <;> simp only [q, Option.elim, map_polynomial_lift, eval_local_parameter]
  have total_degree_aeval_le_sq : ∀ o, (q o).totalDegree ≤ Y * exists_nonarchimedean_approximation k o := fun o => by
    cases o
    exacts [local_parameter_total_degree_le (uniform_bound_self_adjoint_integral_matrix.1.trans (Nat.le_mul_of_pos_right Y com_109)), polynomial_lift_total_degree_le M (fun i => local_parameter_total_degree_le ((exists_subst_hom_preserving_constant i).1.trans (mul_one Y).ge)) _]
  have ist_101 := minimal_relation_of_independent_eval ω (exists_nonarchimedean_approximation k) q
  have ite_101 := coefficient_bound_of_algebraic_independence _ ω hr total_degree_aeval_le_sq
  rw [hq] at ist_101 ite_101
  obtain ⟨d, d0, d1, analytic_complexity_bound⟩ := rel _ _ (CompatibleTorsionAction ω) (specialize_integer_variables · a) (fun v => affine_lie_morphism_of_torsion_fixed M fun i => specialize_integer_variables v (b i)) k (det_linear_evaluations_eq_det_mul_det e (Fintype.card κ) Y)
    ((evr_100 e (Fintype.card κ) Y : ℕ) + (Y + Y * (Y + Y * (transfer_invariant_valuation_predicate e (Fintype.card κ) c Y : ℕ) + 1))) (by positivity)
    ⟨ist_101, ite_101, {v ∈ CompatibleTorsionAction ω | ∃ n : Fin e → ℕ, (∀ i, n i ≤ transfer_invariant_valuation_predicate e (Fintype.card κ) c Y) ∧ v ∘ j = fun i => (n i : ℂ)},
      fun _ m => m.1, fun v ⟨m, n, n1, power_growth_estimate_of_le_pow⟩ => ⟨1, one_ne_zero, fun o => by
        rw [one_pow, one_mul]
        cases o
        exacts [IntegralLinearIndependence.mono (bounded_specialize_integer_variables hd Y.cast_nonneg m n1 power_growth_estimate_of_le_pow uniform_bound_self_adjoint_integral_matrix) (le_add_of_nonneg_left (Nat.cast_nonneg _)),
          IntegralLinearIndependence.polynomial_expression_bound_map_of_monomials _ _ _ (fun i _ => bounded_specialize_integer_variables hd Y.cast_nonneg m n1 power_growth_estimate_of_le_pow (exists_subst_hom_preserving_constant i)) (hM _)]⟩, fun J h_le_3982 P hP z => by
        simp only [← congrFun hq, ← ev_aeval] at z ⊢
        exact torsion_vanishing_of_degree_bound (exists_theta_mem_mul_with_smul_identity hi hd) (com_109.trans_le kY) hr (total_degree_aeval_weighted_le total_degree_aeval_le_sq hP) fun v m n n1 power_growth_estimate_of_le_pow => z v ⟨m, n, fun i => (n1 i).trans
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (h_le_3982.trans (by gcongr)))), power_growth_estimate_of_le_pow⟩⟩ ⟨id, dot_product_singleton_words⟩ ad_cube_apply_eq_ad_apply
  obtain ⟨d2, d3⟩ := theta_bound_apply analytic_complexity_bound (mem_residue_set_of_plane_le ω)
  clear analytic_complexity_bound rel ite_101 m1
  rw [norm_sq_mul_pow_le_sum_of_squares]
  generalize evr_100 e (Fintype.card κ) Y = vector_submodule_of_matrix at *
  generalize transfer_invariant_valuation_predicate e (Fintype.card κ) c Y = G at *
  generalize det_linear_evaluations_eq_det_mul_det e (Fintype.card κ) Y = Δ at *
  rw [Fintype.card_fin] at d1 d3
  push_cast at d1 d3 ⊢
  refine ⟨d, d0, IntegralLinearIndependence.mono d1 (le_add_of_le_of_nonneg (by gcongr) (by positivity)), fun O ρ r => d2 O ρ fun t => ?_, fun φ => (d3 φ).trans ?_⟩
  · rw [affine_lie_morphism_of_torsion_fixed, Finset.mul_sum]
    exact sum_mem fun i _ => mul_left_comm ρ _ _ ▸ mul_mem (intCast_mem O _) (r i)
  have : ‖φ ∘ affine_lie_morphism_of_torsion_fixed M fun i => specialize_integer_variables ω (b i)‖ ≤ Real.exp vector_submodule_of_matrix * ‖φ ∘ fun i => specialize_integer_variables ω (b i)‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun t => by
    rw [Function.comp_apply, map_polynomial_lift]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans ((Finset.sum_mul _ _ _).ge.trans
      (mul_le_mul_of_nonneg_right (hM t) (norm_nonneg _))))
    rw [norm_mul, Complex.norm_intCast]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (φ ∘ fun i => specialize_integer_variables ω (b i)) i) (abs_nonneg _)
  rw [Real.exp_add, mul_assoc, Real.exp_nat_mul]
  refine mul_le_mul (by gcongr) ((pow_le_pow_left₀ (norm_nonneg _) this k).trans ?_) (by positivity) (by positivity)
  rw [mul_pow]
  gcongr
  exact Real.one_le_exp vector_submodule_of_matrix.cast_nonneg
theorem valuation_bound_of_duplication {e n c c' : ℕ} (core : PolynomialMethods.polynomial_differential_condition_11.norm_sq_mul_pow_le_sum_of_squares (fun _ : True => exists_quartic_duplication_matrix e) c) (hc : ∀ r ≤ n, PolynomialMethods.polynomial_differential_condition_11.Int_100 c' fun x => x * norm_sq_mul_pow_le_sum_of_squares e r c (x * (x * x + x * x))) :
    PolynomialMethods.polynomial_differential_condition_11.norm_sq_mul_pow_le_sum_of_squares (fun h : valuation_extension_neighborhood_hypothesis => h e n) (2 * c') := by
  classical
  intro κ Λ _ _ ω j Q k k' B a a' p h b b' ln h_loc_2072 h_loc_16070 _ constantZero_1 hi hr uniform_bound_self_adjoint_integral_matrix sa' a0 p0 exists_subst_hom_preserving_constant hx H
  obtain ⟨Y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ : ∃ Y : ℕ, Q + 1 ≤ Y ∧ B ≤ Y ∧ (Y : ℝ) + 2 ≤ (Q + B + 2) ^ 2 := ⟨Q + 1 + ⌊B⌋₊, by omega, by
    push_cast; linarith [Nat.lt_floor_add_one B, Q.cast_nonneg (α := ℝ)], by
    push_cast; nlinarith [Nat.floor_le constantZero_1, Q.cast_nonneg (α := ℝ)]⟩
  have prime_exponent : Fintype.card (Option Λ) ≤ Y := by rw [Fintype.card_option]; omega
  let m : Option Λ → MvPolynomial κ AnalyticActionHypotheses := fun o => o.elim a' b'
  let E (f : MvPolynomial κ AnalyticActionHypotheses) (o : Option Λ) := ∏ i, Function.update m o f i
  let ν : Option Λ → MvPolynomial κ AnalyticActionHypotheses := fun o => o.elim a' b
  let β (v : κ → ℂ) (o : Option Λ) := o.elim 1 fun l => specialize_integer_variables v (b l) / specialize_integer_variables v (b' l)
  have affine_product_remainder_le : ∀ f o, PolynomialExpressionBound B Q f → PolynomialExpressionBound (Y * Y : ℕ) (Y * Y) (E f o) := fun f o s => PolynomialExpressionBound.mono (PolynomialExpressionBound.witt_filtration_finset_prod (B := B) (Q := Q) fun i => by
    rcases eq_or_ne i o with rfl | q
    · rwa [Function.update_self]
    · rw [Function.update_of_ne q]; cases i; exacts [sa', (exists_subst_hom_preserving_constant _).2.1]) (by push_cast; gcongr; exact prime_exponent) (by gcongr; exacts [prime_exponent, by omega])
  have h_loc_9762 : ∀ o, PolynomialExpressionBound B Q (ν o) := fun o => by cases o; exacts [sa', (exists_subst_hom_preserving_constant _).1]
  have e0 : E a' none = ∏ i, m i := congrArg Finset.univ.prod (Function.update_eq_self none m)
  have odd_box_size_mul_square : ∀ v f o, specialize_integer_variables v (m o) ≠ 0 → specialize_integer_variables v (E f o) = specialize_integer_variables v (E a' none) * (specialize_integer_variables v f / specialize_integer_variables v (m o)) := fun v f o q => by
    rw [e0, ← Finset.mul_prod_erase _ m (Finset.mem_univ o), show E f o = _ from Finset.prod_update_of_mem (Finset.mem_univ o) m f,
      Finset.sdiff_singleton_eq_erase, map_mul, map_mul]
    field_simp
  have nz : ∀ v, specialize_integer_variables v (E a' none * E a' none) ≠ 0 ↔ ∀ o, specialize_integer_variables v (m o) ≠ 0 := fun v => by
    rw [map_mul, mul_self_ne_zero, e0, map_prod, Finset.prod_ne_zero_iff]; simp only [Finset.mem_univ, true_imp_iff]
  have antilinear_part_eq : ∀ v, (∀ o, specialize_integer_variables v (m o) ≠ 0) → ∀ o, specialize_integer_variables v (E (ν o) o * E a' none) = specialize_integer_variables v (E a' none * E a' none) * β v o ∧
      specialize_integer_variables v (E a none * E (ν o) o * (E a' none * E a' none) ^ k) = specialize_integer_variables v (E a' none * E a' none) ^ (k + 1) * (specialize_integer_variables v a / specialize_integer_variables v a' * β v o) :=
    fun v q o => by
      have : specialize_integer_variables v (ν o) / specialize_integer_variables v (m o) = β v o := by cases o; exacts [div_self (q none), rfl]
      simp only [map_mul, map_pow, odd_box_size_mul_square v (ν o) o (q o), odd_box_size_mul_square v a none (q none), this]
      exact ⟨by ring, by simp only [m, Option.elim]; ring⟩
  have mω : ∀ o, specialize_integer_variables ω (m o) ≠ 0 := fun o => by cases o; exacts [a0, (exists_subst_hom_preserving_constant _).2.2]
  have le : Y * Y + Y * Y ≤ Y * (Y * Y + Y * Y) := Nat.le_mul_of_pos_left _ (by omega)
  have analytic_at_of_local_condition : Y ≤ Y * (Y * Y + Y * Y) := ((Nat.le_mul_self Y).trans (Nat.le_add_left _ _)).trans le
  have l1 : Y * Y + Y * Y + k * (Y * Y + Y * Y) ≤ Y * (Y * Y + Y * Y) := by rw [← one_add_mul]; gcongr; omega
  choose d d0 d1 d2 using fun o => core κ Λ ω j _ (k + 1) k' (E a none * E (ν o) o * (E a' none * E a' none) ^ k) p h
    (fun o => E (ν o) o * E a' none) (prime_exponent.trans analytic_at_of_local_condition) k.succ_pos (by omega) hi
    (fun o => let ⟨R, r1, r2, add_le_mul_add_div, mul_pow_add_sq_le⟩ := (hr o).1; ⟨R, r1, by omega, fun m => ⟨(add_le_mul_add_div m).1.trans (by omega), (add_le_mul_add_div m).2⟩, mul_pow_add_sq_le⟩)
    (fun o => let ⟨P, p1, p2, projection_eq_of_bracket_eq_zero⟩ := (hr o).2; ⟨P, p1, p2, fun σ v t q => (projection_eq_of_bracket_eq_zero σ v t q).trans (by
      gcongr; exacts [y2.trans (Nat.cast_le.2 analytic_at_of_local_condition), le_add_of_nonneg_right (norm_nonneg _), by omega])⟩)
    (PolynomialExpressionBound.mono (PolynomialExpressionBound.mul (PolynomialExpressionBound.mul (affine_product_remainder_le _ _ uniform_bound_self_adjoint_integral_matrix) (affine_product_remainder_le _ _ (h_loc_9762 o))) (by
      simpa only [Finset.prod_const, Finset.card_range] using PolynomialExpressionBound.witt_filtration_finset_prod (s := .range k) fun _ => PolynomialExpressionBound.mul (affine_product_remainder_le _ none sa') (affine_product_remainder_le _ none sa')))
      (by exact_mod_cast l1) l1) (fun o => PolynomialExpressionBound.mono (PolynomialExpressionBound.mul (affine_product_remainder_le _ _ (h_loc_9762 o)) (affine_product_remainder_le _ _ sa')) (by exact_mod_cast le) le)
    ((nz ω).2 mω) p0 (fun i => by
      obtain ⟨l, l', bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := hx i
      refine ⟨some l, some l', ?_⟩
      rw [map_sub, map_mul _ _ (X _), map_sub, eval₂Hom_X', (antilinear_part_eq ω mω _).1, (antilinear_part_eq ω mω _).1]
      exact ⟨mul_ne_zero ((nz ω).2 mω) (div_ne_zero bracket_quadratic_form_le (mω (some l'))), by rw [← mul_sub, mul_assoc, sub_eq_zero]; exact congrArg _ definable_formula_exists_arrays⟩)
    fun N₀ => by
      obtain ⟨N, n, K, K0, H⟩ := H N₀
      refine ⟨N, n, K, K0, fun v mv q q' ρ r => ?_⟩
      replace q : specialize_integer_variables v (E a' none * E a' none) ≠ 0 := q
      have bracket_quadratic_form_le := (nz v).1 q
      replace r : ∀ l, ‖β v l‖ ≤ ρ := fun l => mul_div_cancel_left₀ (β v l) q ▸ (antilinear_part_eq v bracket_quadratic_form_le l).1 ▸ r l
      have := H v mv (bracket_quadratic_form_le none) q' ρ (norm_one.ge.trans (r none)) fun l => ⟨bracket_quadratic_form_le (some l), r (some l)⟩
      simp only [show ν none = a' from rfl]
      rw [(antilinear_part_eq v bracket_quadratic_form_le o).2, mul_div_cancel_left₀ _ (pow_ne_zero _ q), norm_mul, mul_pow, mul_right_comm]
      exact (mul_le_mul this (pow_le_pow_left₀ (norm_nonneg _) (r o) N) (by positivity) ((by positivity : _ ≤ _).trans this)).trans_eq (by ring)
  simp only [(antilinear_part_eq ω mω _).1, (antilinear_part_eq ω mω _).2] at d2
  have : (Fintype.card (Option Λ) : ℝ) * (norm_sq_mul_pow_le_sum_of_squares e (Fintype.card κ) c (Y * (Y * Y + Y * Y)) : ℕ) ≤ (Q + B + 2) ^ (2 * c') := by
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 prime_exponent) (Nat.cast_nonneg _)).trans (Eq.trans_le (by simp [norm_sq_mul_pow_le_sum_of_squares, transfer_invariant_valuation_predicate, evr_100, det_linear_evaluations_eq_det_mul_det])
      ((le_abs_self _).trans ((hc _ ln Y Y.cast_nonneg).trans ?_)))
    rw [pow_mul]; gcongr
  exact ⟨∏ o, d o, Finset.prod_ne_zero_iff.2 fun o _ => d0 o, IntegralLinearIndependence.mono (IntegralLinearIndependence.witt_filtration_finset_prod _ d _ fun o _ => d1 o) (by simpa using this),
    Le.mono (exists_prime_le_of_derivative_det_not_mem ((nz ω).2 mω) rfl d1 d2) this⟩
theorem exists_bounded_valuation_growth {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) {e r c : ℕ} (_ : e ≤ valuation_filtration_piece) (_ : r ≤ valuation_filtration_piece) (_ : c ≤ PolynomialMethods.A 5 valuation_filtration_piece) : PolynomialMethods.polynomial_differential_condition_11.Int_100 (PolynomialMethods.A 40 valuation_filtration_piece) fun x => x * norm_sq_mul_pow_le_sum_of_squares e r c (x * (x * x + x * x)) := by
  simp only [norm_sq_mul_pow_le_sum_of_squares, transfer_invariant_valuation_predicate, evr_100, det_linear_evaluations_eq_det_mul_det]
  repeat' first | (with_reducible first | apply PolynomialMethods.polynomial_differential_condition_11.theta_polynomial_criterion definable_vector_combination | apply PolynomialMethods.polynomial_differential_condition_11.pm definable_vector_combination | apply PolynomialMethods.polynomial_differential_condition_11.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | exact PolynomialMethods.polynomial_differential_condition_11.exists_finite_exceptional_valuation_set definable_vector_combination | exact PolynomialMethods.polynomial_differential_condition_11.analytic_composition_bound definable_vector_combination | exact PolynomialMethods.polynomial_differential_condition_11.ana_101 definable_vector_combination | apply PolynomialMethods.polynomial_differential_condition_11.exists_factorial_unit_bound definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination) | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_›
theorem exists_valuation_extension_bound {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) {e n : ℕ} (a : e ≤ valuation_filtration_piece) (b : n ≤ valuation_filtration_piece) : ∃ c ≤ PolynomialMethods.A 41 valuation_filtration_piece, PolynomialMethods.polynomial_differential_condition_11.norm_sq_mul_pow_le_sum_of_squares (fun h : valuation_extension_neighborhood_hypothesis => h e n) c :=
  let ⟨c, l, h⟩ := norm_bound_of_valuation_condition definable_vector_combination a
  ⟨_, PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination (PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide)) le_rfl, valuation_bound_of_duplication (quartic_duplication_bound e c h) fun _ t => exists_bounded_valuation_growth definable_vector_combination a (t.trans b) l⟩
end finite_scale_index.polynomial_differential_condition_15.H.F
namespace finite_scale_index.polynomial_differential_condition_15.H.F
open MvPolynomial W W.IntegralPolynomials_2 A V K
open SiegelGeometry.F (Alg_100)
theorem exists_integral_growth_bound {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (valuation_criterion_of_auxiliary_hypotheses : unit_valuation_locus_realization) {n : ℕ} (_ : n ≤ valuation_filtration_piece) : ∃ c ≤ PolynomialMethods.A 5 valuation_filtration_piece, PolynomialMethods.polynomial_differential_condition_11.norm_sq_mul_pow_le_sum_of_squares (fun h : valuation_derivative_condition => h n) c := ⟨1 + n ^ 2 + n + n * n + 1, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, fun D r M w z Δ hn hM E A M' k a y group_action_of_lie_data M0 d f v => by
  obtain ⟨β, hβ⟩ := (valuation_criterion_of_auxiliary_hypotheses D).1
  obtain ⟨cd, c⟩ := ex valuation_criterion_of_auxiliary_hypotheses hβ
  have S : OrthogonalMatrixSplitting M' w z (exists_nonarchimedean_approximation k) (fun y (o : Option _) => o.elim (a y) (z y)) some := ⟨fun o => by
    cases o; exacts [f, (mul_one w).symm ▸ orthogonal_decomposition_of_dvd (E.exists_valuation_comparison_family _) d], fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨m, l, H, h1, -, h2, -⟩ := c.exists_map_of_cone_preserving E S (finrank_adjoin_le_card_of_galois_labels E M0 E.pos.2.2.2.1 S.exists_valuation_comparison_family le_rfl) (forall_mem_of_matrix_generators E M0 S group_action_of_lie_data) (k := k) (isWeightedHomogeneous_X ℂ _ none)
  refine weighted_vanishing_transfer h1 (by simpa only [eval_X, Option.elim_none] using h2) v ((Nat.mul_le_mul_right _ l).trans ?_)
  have h1 : differential_anticommutes_with_action D ≤ n := (Nat.div_le_self _ _).trans ((Matrix.rank_le_width _).trans hn)
  have h2 := E.pos.2.2.2.2
  generalize differential_anticommutes_with_action D = e at h1 ⊢
  have p : ∀ {a i j}, a ≤ Δ + M' + k + 2 → i ≤ j → a ^ i ≤ (Δ + M' + k + 2) ^ j := fun a b =>
    (Nat.pow_le_pow_left a _).trans (Nat.pow_le_pow_right (by omega) b)
  simp only [pow_add, pow_one, pow_mul]
  refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (p (by omega) (by gcongr))) (p (by omega) h1))
    ((Nat.pow_le_pow_right (by omega) h1).trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self.trans_le (p (by omega) h1)) _))) (by omega)⟩
end finite_scale_index.polynomial_differential_condition_15.H.F
namespace finite_scale_index.polynomial_differential_condition_15.H
open MvPolynomial W V K Filter
open Sum (inl inr)
open PolynomialDifferentials_4 (AnalyticActionHypotheses)
open SiegelGeometry.F (Alg_100)
variable {e Q : ℕ} {κ : Type} [Fintype κ]
theorem finite_witness_bound_of_valuation (e n c : ℕ) (fr : PolynomialMethods.polynomial_differential_condition_11.norm_sq_mul_pow_le_sum_of_squares (fun h : valuation_extension_neighborhood_hypothesis => h e (n + e)) c) : PolynomialMethods.polynomial_differential_condition_11.norm_sq_mul_pow_le_sum_of_squares (fun h : valuation_extension_neighborhood_hypothesis => weighted_unitary_estimate h e n) c := by
  intro κ _ ω j o o' q Q w B hn h f r Y hX
  obtain ⟨m, m', ana_103⟩ := h.analytic_comp_along_curve
  obtain ⟨entry_condition, h_loc_11832, constantZero_1⟩ := h.num
  let ι : Fin e → κ ⊕ Fin e := fun i => inl (j i)
  let a : MvPolynomial (κ ⊕ Fin e) AnalyticActionHypotheses := X (inl o) * (∏ i, rename ι (q i)) ^ w
  let a' : MvPolynomial (κ ⊕ Fin e) AnalyticActionHypotheses := X (inl o') * (∏ i, X (inr i)) ^ w
  let b := fun l : Fin e × (Fin Q ⊕ Fin 2) => rename ι (l.2.elim (fun i : Fin Q => (valuation_of_directional_difference l.1 (q l.1)).coeff (Q - i) * q l.1 ^ (Q - i - 1))
    fun _ => q l.1)
  let b' := fun l : Fin e × (Fin Q ⊕ Fin 2) => l.2.elim (fun i : Fin Q => (X (inr l.1) : MvPolynomial (κ ⊕ Fin e) AnalyticActionHypotheses) ^ (Q - i))
    fun c : Fin 2 => X (inr l.1) * (X (ι l.1) - ((c : ℕ) : MvPolynomial (κ ⊕ Fin e) AnalyticActionHypotheses))
  have e1 : ∀ v : κ ⊕ Fin e → ℂ, specialize_integer_variables v a / specialize_integer_variables v a' = v (inl o) / v (inl o') * (∏ i, specialize_integer_variables (v ∘ ι) (q i) / v (inr i)) ^ w := fun v => by
    simp only [a, a', map_mul, map_pow, map_prod, eval₂Hom_X', eval₂Hom_rename, Finset.prod_div_distrib, div_pow, mul_div_mul_comm]
  have e2 : ∀ v : κ ⊕ Fin e → ℂ, (∀ i, specialize_integer_variables (v ∘ ι) (q i) ≠ 0) → ∀ l, specialize_integer_variables v (b l) / specialize_integer_variables v (b' l) =
      trace_mul_nilpotent_eq_zero q Q (v ∘ ι) (fun i => specialize_integer_variables (v ∘ ι) (q i) / v (inr i)) l := fun v u ⟨i, l⟩ => by
    obtain l | l := l <;> simp only [b, b', trace_mul_nilpotent_eq_zero, Sum.elim_inl, Sum.elim_inr, eval₂Hom_rename, directional_coeff_zero]
    · rw [Polynomial.coeff_map, map_mul, map_pow, map_pow, eval₂Hom_X', pow_sub₀ _ (u i) (by omega : 1 ≤ Q - l), div_pow]
      ring
    · simp [div_div]
  have pair_eq_code_of_equality : ∀ i, f i ≠ 0 := fun i => ne_zero_of_eval_zero ((directional_coeff_zero (j := i) _ _).trans_ne (h.cont_diff_and_polynomial_of_linear_generators i).2.1) ((eval_directional_shift _ _ _).trans (r i))
  have u0 : ∀ i, specialize_integer_variables (ω ∘ j) (q i) / f i ≠ 0 := fun i => div_ne_zero (h.cont_diff_and_polynomial_of_linear_generators i).2.1 (pair_eq_code_of_equality i)
  have x0 : ∀ i (c : Fin 2), ω (j i) - (c : ℕ) ≠ 0 := fun i c z => (h.cont_diff_and_polynomial_of_linear_generators i).2.1 ((h.cont_diff_and_polynomial_of_linear_generators i).2.2 _ c (sub_eq_zero.1 z))
  have spe_100 : (fun i => specialize_integer_variables (ω ∘ j) (q i) / (specialize_integer_variables (ω ∘ j) (q i) / f i)) = f := funext fun i => div_div_cancel₀ (h.cont_diff_and_polynomial_of_linear_generators i).2.1
  have exi_122 : 0 ≤ B + Q := by positivity
  have s0 : ∀ {g : MvPolynomial (κ ⊕ Fin e) AnalyticActionHypotheses} {B' Q'}, PolynomialExpressionBound B' Q' g → B' ≤ B + Q → Q' ≤ Q → coordinate_pair_subspace (B + Q) Q 1 g := fun u v v' =>
    u.le (by simpa using v) (by simpa using v')
  have s1 : ∀ i : κ ⊕ Fin e, coordinate_pair_subspace (B + Q) Q 1 (X i) := fun i => s0 (by simpa using expression_bound_variable_sub_nat i 0) exi_122 entry_condition
  have s2 : ∀ i, coordinate_pair_subspace (B + Q) Q 1 (rename ι (q i)) := fun i => s0 ((h.cont_diff_and_polynomial_of_linear_generators i).1.exists_polynomial_lift_with_support ι) (by simp) le_rfl
  have n1 : 1 + e * w ≤ (e + 1) * (Q + 2) ∧ Q + 2 ≤ (e + 1) * (Q + 2) := ⟨by nlinarith, by nlinarith⟩
  have power_growth_estimate_of_le_pow : e * (Q + 2) ≤ (e + 1) * (Q + 2) := by nlinarith
  generalize (e + 1) * (Q + 2) = n₀ at n1 power_growth_estimate_of_le_pow hX
  have polynomial_bound_by_sixth_power : n₀ ≤ n₀ * Q ∧ Q * Q ≤ n₀ * Q := ⟨Nat.le_mul_of_pos_right _ entry_condition, Nat.mul_le_mul_right _ (by omega)⟩
  have eight_mul_sq_le_add_three_cube : B + Q + Q ≤ n₀ * (B + Q) := by
    have : (2 : ℝ) ≤ n₀ := by exact_mod_cast le_add_self.trans n1.2
    nlinarith
  have mixed_sum_le_cube := (Nat.le_mul_self Q).trans polynomial_bound_by_sixth_power.2
  have mul_vec_eq_zero_of_det_ne_zero : ∀ l, coordinate_pair_subspace (B + Q) Q n₀ (b l) ∧ coordinate_pair_subspace (B + Q) Q n₀ (b' l) ∧ specialize_integer_variables (Sum.elim ω fun i => specialize_integer_variables (ω ∘ j) (q i) / f i) (b' l) ≠ 0 := by
    rintro ⟨i, l | l⟩ <;> simp only [b, b', Sum.elim_inl, Sum.elim_inr, map_mul, map_pow, map_sub, map_natCast, eval₂Hom_X']
    exacts [⟨((s0 (((h.cont_diff_and_polynomial_of_linear_generators i).1.valuation_of_directional_difference _).exists_polynomial_lift_with_support ι) le_rfl le_rfl).mul ((s2 i).pow _)).le exi_122 (by omega), ((s1 _).pow _).le exi_122 (by omega),
      pow_ne_zero _ (u0 i)⟩, ⟨(s2 i).le exi_122 (by omega), ((s1 _).mul (s0 (expression_bound_variable_sub_nat _ l) exi_122 entry_condition)).le exi_122 (by omega), mul_ne_zero (u0 i) (x0 i l)⟩]
  have finite_prime_condition_of_max_valuation_diff := e2 (Sum.elim ω fun i => specialize_integer_variables (ω ∘ j) (q i) / f i) fun i => (h.cont_diff_and_polynomial_of_linear_generators i).2.1
  have integral_polynomial_hypothesis_of_aux_conditions := e1 (Sum.elim ω fun i => specialize_integer_variables (ω ∘ j) (q i) / f i)
  replace finite_prime_condition_of_max_valuation_diff := fun l => (finite_prime_condition_of_max_valuation_diff l).trans (congrArg (trace_mul_nilpotent_eq_zero q Q (ω ∘ j) · l) spe_100)
  replace integral_polynomial_hypothesis_of_aux_conditions := integral_polynomial_hypothesis_of_aux_conditions.trans (congrArg (fun g : Fin e → ℂ => ω o / ω o' * (∏ i, g i) ^ w) spe_100)
  rw [hX, ← integral_polynomial_hypothesis_of_aux_conditions, ← funext finite_prime_condition_of_max_valuation_diff]
  refine fr _ _ _ ι _ _ (e * m) _ a a' ((∏ i, rename ι (q i)) ^ (m + 1)) (X (inl o') ^ m' * (∏ i, X (inr i)) ^ m * ∏ i, rename ι (q i))
    b b' (by simpa using hn) (by simpa using power_growth_estimate_of_le_pow.trans polynomial_bound_by_sixth_power.1) (by omega) (Nat.succ_pos _) (by positivity) h.ind.1 (Sum.rec (fun o => ⟨coordinate_estimate_bound (h.alg o).1 mixed_sum_le_cube,
      (h.alg o).2.le (by linarith [Q.cast_nonneg (α := ℝ)]) mixed_sum_le_cube⟩) fun i => (exists_polynomial_inv_prod (h.cont_diff_and_polynomial_of_linear_generators i).1 (h.cont_diff_and_polynomial_of_linear_generators i).2.1 (r i)).imp (coordinate_estimate_bound · polynomial_bound_by_sixth_power.2)
        (·.le eight_mul_sq_le_add_three_cube mixed_sum_le_cube)) (((s1 _).mul ((prod_mem_coordinate_pair _ s2).pow w)).le exi_122 (by simpa using n1.1))
    (((s1 _).mul ((prod_mem_coordinate_pair _ fun i => s1 _).pow w)).le exi_122 (by simpa using n1.1)) ?_ ?_ mul_vec_eq_zero_of_det_ne_zero (fun i => ⟨(i, inr 0), (i, inr 1), ?_, ?_⟩)
    fun N₀ => (ana_103 N₀).imp fun N ⟨u, K, K0, ana_103⟩ => ⟨u, K * (Q + 1) ^ (e * w * N + e * m), by positivity, fun v wed_100 v1 v2 ρ r1 r2 => ?_⟩
  · simp only [a', map_mul, map_pow, map_prod, eval₂Hom_X']
    exact mul_ne_zero h.ind.2 (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => u0 i))
  · simp only [map_pow, map_prod, eval₂Hom_rename]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => (h.cont_diff_and_polynomial_of_linear_generators i).2.1)
  · exact (eval₂Hom_rename _ _ _ _).trans_ne (h.cont_diff_and_polynomial_of_linear_generators i).2.1
  · have := x0 i 0
    have := x0 i 1
    simp only [finite_prime_condition_of_max_valuation_diff, trace_mul_nilpotent_eq_zero, ι, Sum.elim_inl, Sum.elim_inr, Function.comp]
    field_simp
    simp
  · rw [e1]
    simp only [a', map_mul, map_pow, map_prod, eval₂Hom_X', eval₂Hom_rename] at v1 v2 ⊢
    have t0 := fun i => Finset.prod_ne_zero_iff.1 (ne_zero_pow m.succ_ne_zero v2) i (Finset.mem_univ i)
    obtain ⟨g, g1, g2⟩ := ana_103 (v ∘ inl) (mem_zero_locus_iff_aeval.2 fun R z => (aeval_rename _ _ R).symm.trans (mem_zero_locus_iff_aeval.1 wed_100 _
      ((aeval_rename _ _ R).trans z))) (left_ne_zero_of_mul v1) t0
    have lift_compatibility_of_intertwining : ‖∏ i, specialize_integer_variables (v ∘ ι) (q i) / v (inr i)‖ ≤ ((Q + 1) * ρ) ^ e * ‖∏ i, g i‖ := by
      rw [norm_prod, norm_prod, ← Fin.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
      have c0 := (directional_coeff_zero (j := i) _ _).trans_ne (t0 i)
      have c1 := (eval_directional_shift _ _ _).trans (g1 i)
      have := IntegralCoordinates_3.coordinate_derivative_of_simple_root _ _ _ Q ρ _ (zero_le_one.trans r1) (fun l _ => l.2) (fun l _ => ((congrArg norm (e2 v t0 (i, inl l))).ge.trans
        (r2 (i, inl l)).2).trans (le_self_pow₀ r1 (Nat.sub_ne_zero_of_lt l.2))) (aeval_map_subring c0 (Polynomial.natDegree_map_le.trans
          (vector_covector_operator_mem.1.trans (h.cont_diff_and_polynomial_of_linear_generators i).1.1)) c1 (specialize_integer_variables (v ∘ ι) (q i) / v (inr i)))
      rwa [norm_div _ (g i), div_le_iff₀ (norm_pos_iff.2 (ne_zero_of_eval_zero c0 c1)), Finset.card_fin] at this
    have level_subgroup_of_matrix_and_polynomial : ∏ i, specialize_integer_variables (v ∘ ι) (q i) = (∏ i, specialize_integer_variables (v ∘ ι) (q i) / v (inr i)) * ∏ i, v (inr i) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => (div_mul_cancel₀ _ (left_ne_zero_of_mul (by simpa [b'] using (r2 (i, inr 0)).1 :
        v (inr i) * v (ι i) ≠ 0))).symm
    exact norm_pow_mul_pow_bound r1 K0 g2 lift_compatibility_of_intertwining level_subgroup_of_matrix_and_polynomial
end finite_scale_index.polynomial_differential_condition_15.H
namespace finite_scale_index.polynomial_differential_condition_15.H.Y
open MvPolynomial W K Filter
open PolynomialDifferentials_4 (AnalyticActionHypotheses)
theorem combine_valuation_bounds {e n c c' : ℕ} (h1 : PolynomialMethods.polynomial_differential_condition_11.norm_sq_mul_pow_le_sum_of_squares (fun h : valuation_extension_neighborhood_hypothesis => weighted_unitary_estimate h e n) c) (h2 : PolynomialMethods.polynomial_differential_condition_11.Int_100 c' fun x => x ^ e * ((e + 1) * (x + 2) * x + (e + 1) * (x + 2) * x + 2) ^ c +
      ((e + 1) * (x + 2) * x + (e + 1) * (x + 2) * x + 2) ^ c + (e * x + 1) * x) :
    PolynomialMethods.polynomial_differential_condition_11.norm_sq_mul_pow_le_sum_of_squares (fun h : number_field_absolute_value_bound_1 => h e n) c' := by
  intro κ _ ω j o o' q Q w B hn h
  obtain ⟨entry_condition, h_loc_11832, constantZero_1⟩ := h.num
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = _ := ⟨_, rfl⟩
  choose! d d0 hd le using fun f r => h1 κ ω j o o' q Q w B hn h f r X hX
  have first_variable_not_mem_ideal : 0 ≤ X := hX ▸ by positivity
  have norm_sq_mul_pow_le_sum_of_squares : (Q ^ e : ℕ) * X + X + (e * w + 1 : ℕ) * (Q : ℝ) ≤ (Q + B + 2) ^ c' := by
    refine le_trans ?_ ((le_abs_self _).trans (h2 _ (by positivity)))
    have a : (Q : ℝ) ≤ Q + B := le_add_of_nonneg_right constantZero_1
    have a' : (w : ℝ) ≤ Q + B := (Nat.cast_le.2 h_loc_11832).trans a
    rw [hX, add_comm B]
    push_cast
    gcongr
  have n0 := fun i => (h.cont_diff_and_polynomial_of_linear_generators i).2.1
  have n1 := fun i => (h.cont_diff_and_polynomial_of_linear_generators i).1.1
  have power_growth_estimate_of_le_pow := fun i => (h.cont_diff_and_polynomial_of_linear_generators i).2.2
  clear h h1 hX
  generalize ω ∘ j = x at *
  have polynomial_bound_by_sixth_power : ∀ i (c : Fin 2), (c : ℕ) - x i ∈ (sum_vanishes_iff_on_uniqueness_sets q x i).roots := fun i c => (pair_mem_span_image (n0 i)).2 (power_growth_estimate_of_le_pow i _ c (by simp))
  let F := Fintype.piFinset fun i => (sum_vanishes_iff_on_uniqueness_sets q x i).roots.toFinset
  have mF : ∀ f, f ∈ F ↔ WeightedUnitaryPair q x f := fun f => Fintype.mem_piFinset.trans (forall_congr' fun i => Multiset.mem_toFinset.trans (pair_mem_span_image (n0 i)))
  have hz : ∀ s ⊆ F, BoundedAlgebraicInteger ((Q ^ e : ℕ) * X) (∏ f ∈ s, d f) := fun s l => (exists_homogenization_prod_le_sum s fun f m => hd f ((mF f).1 (l m))).imp_right fun u σ =>
    (u σ).trans (by
      gcongr
      exact (Finset.card_le_card l).trans ((Fintype.card_piFinset _).trans_le ((Finset.prod_le_pow_card _ _ _ fun i _ =>
        (card_roots_le_total_degree i).trans (n1 i)).trans_eq (by simp))))
  have sp : ∀ f ∈ F, (∏ f ∈ F, d f) * (ω o / ω o') * (∏ i, f i) ^ w = (∏ f ∈ F.erase f, d f) * (d f * (ω o / ω o' * (∏ i, f i) ^ w)) :=
    fun f m => by rw [← F.prod_erase_mul d m]; ring
  have polynomial_family_relation_of_det_bound : ∀ (a : ℂ) i (c : Fin 2), a / (x i - (c : ℕ)) = -(a / ((c : ℕ) - x i)) := fun a i c => by rw [← neg_sub, div_neg]
  refine ⟨∏ f ∈ F, d f, Finset.prod_ne_zero_iff.2 fun f m => d0 f ((mF f).1 m), (hz F le_rfl).imp_right fun u σ => (u σ).trans
    (Real.exp_le_exp.2 (le_trans (by rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)) norm_sq_mul_pow_le_sum_of_squares)), fun O => ?_, fun φ => ?_⟩
  · choose f m k using fun i => (sum_vanishes_iff_on_uniqueness_sets q x i).roots.toFinset.exists_min_image O.valuation ⟨_, Multiset.mem_toFinset.2 (polynomial_bound_by_sixth_power i 0)⟩
    replace m := Fintype.mem_piFinset.2 m
    have k : ∀ i, ∀ r ∈ (sum_vanishes_iff_on_uniqueness_sets q x i).roots, f i / r ∈ O := fun i r u => (O.valuation_le_one_iff _).1 (by
      rw [map_div₀]; exact div_le_one_of_le₀ (k i r (Multiset.mem_toFinset.2 u)) zero_le)
    refine ⟨f, (mF f).1 m, sp f m ▸ mul_mem (bounded_algebraic_integer_mem_valuation_subring (hz _ (F.erase_subset f)) O) ?_⟩
    refine (by simpa only [one_pow, one_mul] using ·) ((le f ((mF f).1 m)).1 O 1 ?_)
    rintro (_ | ⟨i, l | l⟩) <;> rw [one_mul]
    exacts [one_mem O, normalized_coeff_mem_of_roots (O := O.toSubring) (valuation_bound_of_dehomogenization (n0 i)) (k i) _, (congrArg (· ∈ O) (polynomial_family_relation_of_det_bound _ i l)).mpr (neg_mem (k i _ (polynomial_bound_by_sixth_power i l)))]
  · choose f m k using fun i => (sum_vanishes_iff_on_uniqueness_sets q x i).roots.toFinset.exists_min_image (‖φ ·‖) ⟨_, Multiset.mem_toFinset.2 (polynomial_bound_by_sixth_power i 0)⟩
    replace m := Fintype.mem_piFinset.2 m
    have k : ∀ i, ∀ r ∈ (sum_vanishes_iff_on_uniqueness_sets q x i).roots, ‖φ (f i / r)‖ ≤ 1 := fun i r u => by
      rw [map_div₀, norm_div]; exact div_le_one_of_le₀ (k i r (Multiset.mem_toFinset.2 u)) (norm_nonneg _)
    refine ⟨f, (mF f).1 m, le_trans ?_ (Real.exp_le_exp.2 norm_sq_mul_pow_le_sum_of_squares)⟩
    have t : (2 : ℝ) ^ Q ≤ Real.exp Q := by
      rw [← Real.exp_one_pow]; exact pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) Q
    have t' : 1 ≤ Real.exp Q := Real.one_le_exp (by positivity)
    rw [sp f m, map_mul, norm_mul, add_assoc, Real.exp_add, Real.exp_add, Real.exp_nat_mul (Q : ℝ)]
    refine mul_le_mul ((hz _ (F.erase_subset f)).2 φ) (((le f ((mF f).1 m)).2 φ).trans ?_) (norm_nonneg _) (by positivity)
    gcongr
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 ?_
    rintro (_ | ⟨i, l | l⟩)
    exacts [by simpa using t', (logarithmic_parameter_estimate_2 (valuation_bound_of_dehomogenization (n0 i)) ((nat_degree_substitution_le_total_degree i).trans (n1 i)) φ (k i) _).trans t,
      (congrArg (‖φ ·‖) (polynomial_family_relation_of_det_bound _ i l)).trans_le (by rw [map_neg, norm_neg]; exact (k i _ (polynomial_bound_by_sixth_power i l)).trans t')]
theorem exists_power_growth_bound {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) {e c : ℕ} (_ : e ≤ valuation_filtration_piece) (_ : c ≤ PolynomialMethods.A 42 valuation_filtration_piece) : PolynomialMethods.polynomial_differential_condition_11.Int_100 (PolynomialMethods.A 60 valuation_filtration_piece) fun x => x ^ e * ((e + 1) * (x + 2) * x + (e + 1) * (x + 2) * x + 2) ^ c +
      ((e + 1) * (x + 2) * x + (e + 1) * (x + 2) * x + 2) ^ c + (e * x + 1) * x := by
  repeat' first | (with_reducible first | apply PolynomialMethods.polynomial_differential_condition_11.theta_polynomial_criterion definable_vector_combination | apply PolynomialMethods.polynomial_differential_condition_11.pm definable_vector_combination | apply PolynomialMethods.polynomial_differential_condition_11.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | exact PolynomialMethods.polynomial_differential_condition_11.exists_finite_exceptional_valuation_set definable_vector_combination | exact PolynomialMethods.polynomial_differential_condition_11.analytic_composition_bound definable_vector_combination | exact PolynomialMethods.polynomial_differential_condition_11.ana_101 definable_vector_combination | apply PolynomialMethods.polynomial_differential_condition_11.exists_factorial_unit_bound definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination) | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_›
theorem exists_logarithmic_growth_bound {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) {e n : ℕ} (a : e ≤ valuation_filtration_piece) (b : n ≤ valuation_filtration_piece) : ∃ c ≤ PolynomialMethods.A 60 valuation_filtration_piece, PolynomialMethods.polynomial_differential_condition_11.norm_sq_mul_pow_le_sum_of_squares (fun h : number_field_absolute_value_bound_1 => h e n) c :=
  let ⟨c, l, h⟩ := F.exists_valuation_extension_bound (PolynomialMethods.NumberFieldPolynomials_5.exi_138 (j := 1) definable_vector_combination) (PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound a) (PolynomialMethods.NumberFieldPolynomials_5.ad (j := 0) definable_vector_combination b a)
  ⟨_, le_rfl, combine_valuation_bounds (finite_witness_bound_of_valuation e n c h) (exists_power_growth_bound definable_vector_combination a (l.trans_eq PolynomialMethods.NumberFieldPolynomials_5.iterate_bound_add))⟩
end finite_scale_index.polynomial_differential_condition_15.H.Y
namespace finite_scale_index.polynomial_differential_condition_15.H.Y
open MvPolynomial W K MeasureTheory IntermediateField
open PolynomialDifferentials_4 (AnalyticActionHypotheses)
open SiegelGeometry.F (Alg_100)
theorem lie_realization_of_arithmetic_bounds {e c c₁ c₂ : ℕ} (ar : PolynomialMethods.polynomial_differential_condition_11.norm_sq_mul_pow_le_sum_of_squares (fun h : general_position_obstruction => h e) c₁) (rk : PolynomialMethods.polynomial_differential_condition_11.norm_sq_mul_pow_le_sum_of_squares (fun h : arithmetic_projector_data_comp_bound => h e) c₂) (hc : PolynomialMethods.polynomial_differential_condition_11.Int_100 c fun x => e.factorial * (((x + 2) ^ c₂ + 2 * (e * (e * x)) + 2) ^ c₁) ^ e) :
    CentralFixedElement e c := by
  classical
  intro n Q Q₁ w ν B t x δ b F E₀ q g d hF hb fd admissible_polynomial_family_estimate exists_monic_division_degree_bound h₀ eta_100
  obtain ⟨E, _, m, l⟩ := bounded_separating_coordinates d E₀ hF hb fd admissible_polynomial_family_estimate exists_monic_division_degree_bound
  have h := fun j => And.intro (h₀ j).2.2.2.1 (And.intro (h₀ j).2.2.1 (h₀ j).2.2.2.2)
  have z : ∀ j, (valuation_of_directional_difference j (q j)).map (specialize_integer_variables x) ≠ 0 := fun j y => (h j).2.1 ((directional_coeff_zero _ x).symm.trans (by rw [y, Polynomial.coeff_zero]))
  have definable_coordinate_bounds : ∀ j f, ((valuation_of_directional_difference j (q j)).map (specialize_integer_variables x)).eval f = 0 → ArithmeticProjectorData Q x f := fun j f =>
    projector_data_of_specialized_root (z j) (vector_covector_operator_mem.1.trans (h j).1) fun n => (vector_covector_operator_mem.2 n).trans (h j).1
  refine ⟨fun O o => ?_, fun σ => ?_⟩
  · obtain ⟨f, r, a⟩ := eta_100.1 O
    obtain ⟨ε, -, y⟩ := exi_200 (δ := δ) (fun j => (h j).2) r
    have : (((Q.factorial ^ n * ν * Q.factorial : ℕ) : ℂ) • Matrix.of fun i j => δ i (f j) / f j).det ∈ O := by
      rw [Matrix.det_apply']
      exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun j _ => (con_101 d E l (fun j => m _ (h₀ j).1)
        (definable_coordinate_bounds j _ ((eval_directional_shift _ _ _).trans (r j)))).2 O o _ (mem_adjoin_simple_self E _) _)
    rw [Matrix.det_smul, Fintype.card_fin] at this
    convert mul_mem (mul_mem a (pow_mem this w)) (pow_mem (intCast_mem O ε) w) using 1
    rw [y, det_linear_evaluations_eq_det_mul_det]
    push_cast
    ring
  let R := Finset.univ.biUnion fun j => ((valuation_of_directional_difference j (q j)).map (specialize_integer_variables x)).roots.toFinset
  refine (field_condition_of_adjoint_spectrum (Finset.univ ×ˢ R) (a := fun i => δ i.1 i.2 / i.2) (N := e * (e * Q)) (by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ ((Finset.card_biUnion_le_card_mul _ _ Q fun j _ => (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans (vector_covector_operator_mem.1.trans (h j).1)))).trans (by simp)))
    (fun i v => ar t δ _ _ _ _ d (rk _ t x (Q + Q₁) _ (fun j => coordinate_estimate_bound (h₀ j).2.1 le_add_self) ((Finset.mem_biUnion.1 (Finset.mem_product.1 v).2).elim fun j y =>
      coordinate_estimate_bound (definable_coordinate_bounds j _ (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.1 y.2))) le_self_add))) σ).imp fun S s => ⟨s.1, fun φ u v w' => ?_⟩
  obtain ⟨f, r, a⟩ := eta_100.2 φ
  obtain ⟨ε, e1, y⟩ := exi_200 (δ := δ) (fun j => (h j).2) r
  have := Matrix.det_le (A := φ.toRingHom.mapMatrix (Matrix.of fun i j => δ i (f j) / f j)) (abv := NormedField.toAbsoluteValue ℂ)
    fun i j => s.2 φ u v w' (i, f j) (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _,
      Multiset.mem_toFinset.2 ((Polynomial.mem_roots (z j)).2 ((eval_directional_shift _ _ _).trans (r j)))⟩⟩)
  rw [← RingHom.map_det, Fintype.card_fin, nsmul_eq_mul] at this
  rw [y, show g * (ε * ((∏ j, f j) * det_linear_evaluations_eq_det_mul_det δ f)) ^ w = g * (∏ j, f j) ^ w * (ε * det_linear_evaluations_eq_det_mul_det δ f) ^ w by ring, map_mul, norm_mul, map_pow φ (_ * _),
    norm_pow, map_mul φ (ε : ℂ), norm_mul, map_intCast, Complex.norm_intCast, pow_mul]
  refine mul_le_mul a (pow_le_pow_left₀ (by positivity) ((mul_le_of_le_one_left (norm_nonneg _) (by exact_mod_cast e1)).trans
    (this.trans (le_trans ?_ ((le_abs_self _).trans (hc (Q + Q₁) (by positivity)))))) w) (by positivity) (by positivity)
  have bracket_quadratic_form_le : (Q : ℝ) ≤ Q + Q₁ := le_add_of_nonneg_right Q₁.cast_nonneg
  push_cast
  gcongr
theorem exists_bounded_lie_realization {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) {e c₁ c₂ : ℕ} (_ : e ≤ valuation_filtration_piece) (_ : c₁ ≤ PolynomialMethods.A 3 valuation_filtration_piece) (_ : c₂ ≤ PolynomialMethods.A 3 valuation_filtration_piece) : PolynomialMethods.polynomial_differential_condition_11.Int_100 (PolynomialMethods.A 20 valuation_filtration_piece) fun x => e.factorial * (((x + 2) ^ c₂ + 2 * (e * (e * x)) + 2) ^ c₁) ^ e := by
  repeat' first | (with_reducible first | apply PolynomialMethods.polynomial_differential_condition_11.theta_polynomial_criterion definable_vector_combination | apply PolynomialMethods.polynomial_differential_condition_11.pm definable_vector_combination | apply PolynomialMethods.polynomial_differential_condition_11.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | exact PolynomialMethods.polynomial_differential_condition_11.exists_finite_exceptional_valuation_set definable_vector_combination | exact PolynomialMethods.polynomial_differential_condition_11.analytic_composition_bound definable_vector_combination | exact PolynomialMethods.polynomial_differential_condition_11.ana_101 definable_vector_combination | apply PolynomialMethods.polynomial_differential_condition_11.exists_factorial_unit_bound definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination) | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_›
theorem exists_bounded_central_fixed_element {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (tb : valued_field_descent) {e : ℕ} (a : e ≤ valuation_filtration_piece) : ∃ c ≤ PolynomialMethods.A 20 valuation_filtration_piece, CentralFixedElement e c :=
  let ⟨_, l, h⟩ := JacobianMeasure.exists_number_field_growth_bound definable_vector_combination tb a
  let ⟨_, l', h'⟩ := PolynomialDifferentiation_2.polynomial_differential_norm_bound definable_vector_combination a
  ⟨_, le_rfl, lie_realization_of_arithmetic_bounds h h' (exists_bounded_lie_realization definable_vector_combination a l l')⟩
end finite_scale_index.polynomial_differential_condition_15.H.Y

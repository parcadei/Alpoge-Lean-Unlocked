import P.DifferentialBoundOfChartPower_M37562
import P.ExistsPositiveTraceRatio_M89270
import P.ExistsLocalSubgroupBound_M42156
import P.PadicComplexValuationPartialDeriv_M36881
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.U
open Matrix finite_scale_index.L
open W (bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation rational_matrix_bound_2 WronskianValuationBounds ThetaLevelHypotheses SubspaceDivisorData GermExpressionBound valuative_differential_condition)
open N.A (ApproximateQuadraticForm LocalProjectiveCoordinates BoundedLieFiltration Dual OrbitChartFamily PolynomialExpressionBound transfer_invariant_valuation_predicate mem_orbit_chart_family_iff orbit_chart_family_le orbit_chart_family_antitone mem_orbit_chart_family_self approximate_quadratic_form_smul_diag)
open N.monodromy_comparison_condition (valuation_specialization_of_integral_generator coordinate_field_condition_matrix summand_witt_lift matrix_family_regular_at quotient_mk_eq_of_eventually_eq exists_image_pair_of_cartier)
open scoped N.monodromy_comparison_condition
theorem determinant_product_of_finite_family (w : approximation_preserving_short_relations) (ι : Type) [Fintype ι] : PolynomialMethods.FiniteVariableFamily.determinant_product_equations (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds (Fintype.card ι)) (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 9) PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds fun (c₀ : ℕ) => ∀ C : ℕ, PolynomialMethods.FiniteVariableFamily.determinant_product_equations ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds (Fintype.card ι)).eve_100 (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds C)) (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 9) PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds fun (e : Fin c₀ → ℕ) => ∀ (u : ℝ) (χ : Option ι → ℝ), 1 < u →
    χ none = 1 → (∀ i, 0 < χ i) → ∃ (s : Fin c₀) (a : Option ι → ℤ) (ψ : ℤ → ℝ), 0 < e s ∧ a none = 0 ∧ ψ 0 = 0 ∧
      (∀ i, Real.exp (ψ (a i)) ^ 2 * χ i ≤ u ^ (4 * e s)) ∧
      (∀ i j k l, χ k * χ l ≤ u ^ 4 * (χ i * χ j) → a i + a j ≤ a k + a l) ∧
      (∀ i j k, a k = a i + a j → ψ (a k) = ψ (a i) + ψ (a j)) ∧
      ∀ i j, a j < a i → C * (e s * Real.log u) ≤ ψ (a i) - ψ (a j) := by
  classical
  refine (w (Option ι)).projective_point_condition_mono fun c₀ w C => (w (C + 7)).projective_point_condition_mono fun e w u χ u1 h0 p => ?_
  have τ := Real.log_pos u1
  obtain ⟨s, a, φ, e0, n, h⟩ := w _ (fun i => -Real.log (χ i) / 2) τ
  have s1 : ∀ i : Option ι, ∑ x, |(Pi.single i 1 : Option ι → ℤ) x| = 1 := fun i => by
    simp [Pi.single_apply, apply_ite abs]
  have h4 : ∀ i j k l, (a i + a j - a k - a l = 0 → φ i + φ j - φ k - φ l = 0) ∧ (0 < a i + a j - a k - a l →
      (C + 7 : ℕ) * e s * Real.log u ≤ φ i + φ j - φ k - φ l) := fun i j k l => by
    have tr : ∀ p q r s : ℤ, |p + q - r - s| ≤ |p| + |q| + |r| + |s| := fun p q r s =>
      (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    have := h (fun x => (Pi.single i 1 : Option ι → ℤ) x + (Pi.single j 1 : Option ι → ℤ) x -
      (Pi.single k 1 : Option ι → ℤ) x - (Pi.single l 1 : Option ι → ℤ) x) (by
        refine (Finset.sum_le_sum fun x _ => tr _ _ _ _).trans ?_
        simp only [Finset.sum_add_distrib, s1]
        norm_num)
    simpa only [Pi.single_apply, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Int.cast_sub,
      Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] using this
  have e1 : ∀ i, φ (Function.invFun a (a i - a none + a none)) = φ i := fun i => by
    rw [sub_add_cancel]
    have := (h4 (Function.invFun a (a i)) none i none).1 (by rw [Function.invFun_eq (f := a) ⟨i, rfl⟩]; ring)
    linarith
  have e2 : (1 : ℝ) * Real.log u ≤ e s * Real.log u := mul_le_mul_of_nonneg_right (by exact_mod_cast e0) τ.le
  have spe_100 : 0 ≤ C * (e s * Real.log u) := by positivity
  have u0 : 0 < u := by linarith
  simp only [Nat.cast_add, add_mul, mul_assoc, Nat.cast_ofNat] at h4
  replace n := fun i => abs_le.1 (n i)
  refine ⟨s, fun i => a i - a none, fun b => φ (Function.invFun a (b + a none)) - φ none, e0, sub_self _,
    sub_eq_zero.2 (by simpa only [sub_self] using e1 none), fun i => ?_, fun i j k l q => le_of_not_gt fun r => ?_,
    fun i j k q => ?_, fun i j q => ?_⟩
  · have := n none
    simp only [h0, Real.log_one] at this
    simp only [e1]
    rw [← Real.exp_nat_mul, ← Real.exp_log (p i), ← Real.exp_add, ← Real.exp_log (pow_pos u0 _), Real.exp_le_exp, Real.log_pow]
    push_cast
    linarith [n i]
  · have := Real.log_le_log (mul_pos (p k) (p l)) q
    rw [Real.log_mul (pow_pos u0 4).ne' (mul_pos (p i) (p j)).ne', Real.log_mul (p k).ne' (p l).ne',
      Real.log_mul (p i).ne' (p j).ne', Real.log_pow] at this
    push_cast at this
    linarith [n i, n j, n k, n l, (h4 i j k l).2 (by linarith)]
  · simp only [e1]
    linarith [(h4 i j k none).1 (by linarith)]
  · simp only [e1]
    linarith [(h4 i none j none).2 (by linarith)]
theorem finite_set_of_different_bound (pow_100 : PolynomialMethods.FiniteVariableFamily.valuation_reduction_principle) (exists_square_decomposition_of_quartic : SiegelGeometry.nondegenerate_matrix_conditions) (w : approximation_preserving_short_relations) : differential_independence_condition_3 := fun n => by
  choose c eval_eq_zero_of_aeval_eq_zero_of_indep c0 mk using fun m => (R.exists_local_subgroup_bound pow_100 exists_square_decomposition_of_quartic m).ex
  obtain ⟨k, hk, bilinear_operation_bound⟩ : ∃ k : ℕ → ℕ, (∀ m, (c m)⁻¹ < (2 : ℝ) ^ k m) ∧ ∀ m, PolynomialMethods.FiniteVariableFamily.EtaleSolution (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds m) (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds (k m)) (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 4) :=
    ⟨fun m => ⌈(c m)⁻¹⌉₊, fun m => (Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_two_pow_self), fun m => inferInstance⟩
  choose c₀ h_loc_15278 hw using fun m => (determinant_product_of_finite_family w (Fin m)).ex
  have cont_diff_at_smul_fderiv_apply : ∀ (f : ℕ → ℕ), ∀ m ≤ n, f m ≤ ∑ i ∈ Finset.range (n + 1), f i := fun f m l =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le l))
  refine ⟨∑ m ∈ Finset.range (n + 1), c₀ m, fun C _ => ?_⟩
  choose e be he using fun m => (hw m (10 * C)).ex
  have evr_100 : ∀ m, PolynomialMethods.FiniteVariableFamily.EtaleSolution ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds m).eve_100 (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds C)) (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds (Fintype.card (Fin (c₀ m)))) (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 10) := fun m => inferInstance
  have blm_100 : ∀ m s, PolynomialMethods.FiniteVariableFamily.EtaleSolution ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds m).eve_100 (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds C)) (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds (e m s)) (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 10) := fun m s =>
    have h1 : PolynomialMethods.FiniteVariableFamily.EtaleSolution ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds m).eve_100 (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds C)) ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds (Fintype.card (Fin m))).eve_100 (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds (10 * C))) (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 1) :=
      inferInstance
    PolynomialMethods.FiniteVariableFamily.EtaleSolution.reindex_bounded_family (x := PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data.eval_inclusion_eq_comp_map (T := PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds (e m)) (fun _ h => h s)
      (x := PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data.measure_singleton_eq_zero (x := be m) (y := PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data.measure_singleton_eq_zero (x := h1) (y := PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data.self))))
  have bs : ∀ m, PolynomialMethods.FiniteVariableFamily.EtaleSolution ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds m).eve_100 (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds C)) (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds (∑ s, e m s)) (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 11) := fun m =>
    have : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds m).eve_100 (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds C)) (PolynomialMethods.FiniteVariableFamily.Inv_100 Finset.univ (e m)) _ :=
      PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data.normalized_inverse_invariant_family (x := PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data.measure_singleton_eq_zero (x := evr_100 m) (y := PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data.self)) (y := fun s => PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data.measure_singleton_eq_zero (x := blm_100 m s) (y := PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data.self))
    PolynomialMethods.FiniteVariableFamily.EtaleSolution.reindex_bounded_family (x := PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data.pol_100 (s := Finset.univ) (f := e m))
  obtain ⟨uniform_transport_condition, hE, relation_factorial_bound⟩ : ∃ uniform_transport_condition : ℕ → ℕ, (∀ m, uniform_transport_condition m = ∑ s, e m s) ∧
    ∀ m, PolynomialMethods.FiniteVariableFamily.EtaleSolution ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds m).eve_100 (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds C)) (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds (uniform_transport_condition m)) (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 11) := ⟨_, fun _ => rfl, bs⟩
  have definable_vector_combination : ∀ m, PolynomialMethods.FiniteVariableFamily.EtaleSolution ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds m).eve_100 (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds C)) (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds ((k m + m + 1) * (10 * uniform_transport_condition m))) (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 12) :=
    fun m => inferInstance
  refine ⟨∑ m ∈ Finset.range (n + 1), (k m + m + 1) * (10 * uniform_transport_condition m), fun D X _ _ d l =>
    ⟨Finset.univ.image fun s => ((X + 2) ^ (k D.n + D.n + 1)) ^ (10 * e D.n s),
      Finset.card_image_le.trans ((Finset.card_fin _).trans_le (cont_diff_at_smul_fderiv_apply c₀ _ l)), fun y m => ?_⟩⟩
  obtain ⟨P, χ, wt⟩ := mk _ _ (local_approximation_bound.matrix_pos_def_of_mem m)
  have Y : (2 : ℝ) ≤ X + 2 := le_add_of_nonneg_left X.cast_nonneg
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (X + 2) ^ (k D.n + D.n + 1) := ⟨_, rfl⟩
  have pu : ∀ i ≤ k D.n + D.n + 1, (X + 2 : ℝ) ^ i ≤ u := fun i a => hu ▸ pow_le_restrict_scalars Y a
  have mem_subfield_of_algebraic_sequence := (pow_one _).ge.trans (pu 1 (by omega))
  have u1 : 1 < u := by linarith
  obtain ⟨up, lo⟩ := quadratic_coordinate_bound (c0 _) ((hk _).le.trans ((pow_le_pow_left₀ zero_le_two Y _).trans (pu _ (by omega)))) m wt
  have p : ∀ i : Option _, 0 < i.elim 1 χ := fun o => o.rec one_pos wt.2.1
  obtain ⟨s, a, ψ, e0, a0, p0, h1, h2, h3, h4⟩ := he _ u _ u1 rfl p
  have C0 := matrix_reduction_of_auxiliary_bounds m
  have d1 : |det_linear_evaluations_eq_det_mul_det D| ≤ u := le_trans (by rw [det_linear_evaluations_eq_det_mul_det]; exact_mod_cast d.trans (by omega)) mem_subfield_of_algebraic_sequence
  obtain ⟨F, E⟩ := N.A.weight_comparison_of_integral_lie_basis C0 u1.le p up lo rfl a0 h2 (fun i j => exists_integral_basis_coordinate (laurent_bracket_mem (coordinate_mem_field_1 i) (coordinate_mem_field_1 j)))
    (fun i j => exists_integer_valuation_specialization (coordinate_mem_field_1 i) (coordinate_mem_field_1 j)) (fun i => exists_integral_basis_coordinate (integer_point_mem_laurent_series _)) scaled_basis_repr_formula coordinate_factor_ne_zero_1 (sq_le_sq' (abs_le.1 d1).1 (abs_le.1 d1).2)
  obtain ⟨h, g1, g2⟩ := N.A.aev_100 C0 F E (N.A.weight_mem_range_of_ne_zero C0 F E) ψ (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ ⟨k, q⟩
    exact q ▸ h3 i j k q) (by
    rintro _ ⟨i, rfl⟩ ⟨j, q⟩
    have := h3 i j none (by omega)
    rw [a0, p0, q] at this
    linarith)
  have scaled_matrix_product_expansion : ((((X + 2) ^ (k D.n + D.n + 1)) ^ (10 * e D.n s) : ℕ) : ℝ) = u ^ (10 * e D.n s) := by rw [hu]; norm_cast
  have S : PolynomialExpressionBound (valuation_specialization_of_integral_generator D) (coordinate_field_condition_matrix D y) (exists_common_pullback_ring P) a ψ h (C * Real.log (u ^ (10 * e D.n s))) := ⟨C0, F, E, g1, fun i => by
    obtain ⟨v, r, q⟩ := N.A.exists_graded_representative C0 F E _ _ (mem_orbit_chart_family_self i)
    convert sub_mem (N.A.weight_space_invariant C0 F E g2 _ _ q) (Submodule.smul_mem _ (ψ (a (some i))) q) using 1
    rw [lie_sub, g2 _ v r]
    module, ⟨a0, p0, mul_nonneg C.cast_nonneg (Real.log_nonneg (one_le_pow₀ u1.le))⟩, fun i j q =>
    le_trans (le_of_eq (by rw [Real.log_pow]; push_cast; ring)) (h4 i j q)⟩
  have t2 : X + 2 ≤ u ^ (10 * e D.n s) := mem_subfield_of_algebraic_sequence.trans (le_self_pow₀ u1.le (by omega))
  have B : matrix_action_bound D (summand_witt_lift D (-h) y) P (u ^ (10 * e D.n s)) := ⟨(auxiliary_minor_bound D).mem _ _ m, Y.trans t2, fun i => by
    rw [← (auxiliary_minor_bound D).approximate_quadratic_form_invariant_1 h, (auxiliary_minor_bound D).inv]
    refine (N.A.exponential_eigenvector_bound C0 u1.le p up lo S (by positivity) h1 ?_ ((auxiliary_minor_bound D).isolate_weight_component h) i).trans
      ((pow_add u 6 _).ge.trans (pow_le_pow_right₀ u1.le (by omega)))
    rw [Fintype.card_fin]
    exact (padic_inv_norm_le_of_dvd le_rfl Y).trans (pu _ (by omega))⟩
  rw [← scaled_matrix_product_expansion] at S t2 B
  have r : ∀ b ∈ insert 0 (Set.range (a ∘ some)), ∃ i, b = a i := by
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [⟨none, a0.symm⟩, ⟨some i, rfl⟩]
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ s), by exact_mod_cast t2, ?_, summand_witt_lift D (-h) y, h,
    ⟨by exact_mod_cast B.2.1, B.wronskian_bounds_of_group_data le_rfl, (mem_fiber_iff (mem_homogeneous_system_1 B.1)).2 (lift_sends_cartan_to_neg g1 (by rw [neg_lie, lie_self, neg_zero])),
      ((auxiliary_minor_bound D).inv h y).symm⟩, P, a ∘ some, ψ, (dual_filtration_iff (orbit_chart_restriction a)).2 ⟨F, E⟩, fun i => ?_, p0, fun b q c q' => ?_⟩
  · rw [← pow_mul]
    refine Nat.pow_le_pow_right (by omega) (le_trans ?_ (cont_diff_at_smul_fderiv_apply (fun m => (k m + m + 1) * (10 * uniform_transport_condition m)) _ l))
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      ((Finset.single_le_sum (f := e D.n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)).trans_eq (hE D.n).symm))
  · rw [orbit_chart_restriction, ← pullback_eq_cast_transpose_row, quadratic_form_eq_neg_dot_product]
    exact ⟨B.2.2 i, S.exi_200 i⟩
  · obtain ⟨⟨i, rfl⟩, j, rfl⟩ := And.intro (r b q) (r c q')
    exact S.field_tower_derivation_property_of_uniformity i j
theorem differential_independence_of_different (pow_100 : PolynomialMethods.FiniteVariableFamily.valuation_reduction_principle) (exists_square_decomposition_of_quartic : SiegelGeometry.nondegenerate_matrix_conditions) : differential_rank_condition_3 := fun _ => finite_set_of_different_bound pow_100 exists_square_decomposition_of_quartic
end finite_scale_index.polynomial_differentiation_condition_1.U

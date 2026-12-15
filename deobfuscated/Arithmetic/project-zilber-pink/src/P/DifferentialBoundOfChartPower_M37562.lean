import P.AevalPreservesCongruence_M47403

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.U
open Matrix finite_scale_index.L
open W (bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation rational_matrix_bound_2 WronskianValuationBounds ThetaLevelHypotheses SubspaceDivisorData GermExpressionBound valuative_differential_condition)
open N.A (ApproximateQuadraticForm LocalProjectiveCoordinates BoundedLieFiltration Dual OrbitChartFamily PolynomialExpressionBound transfer_invariant_valuation_predicate mem_orbit_chart_family_iff orbit_chart_family_le orbit_chart_family_antitone mem_orbit_chart_family_self approximate_quadratic_form_smul_diag)
open N.monodromy_comparison_condition (valuation_specialization_of_integral_generator coordinate_field_condition_matrix summand_witt_lift matrix_family_regular_at quotient_mk_eq_of_eventually_eq exists_image_pair_of_cartier)
open scoped N.monodromy_comparison_condition

theorem differential_bound_of_chart_power (w : short_relation_gap_approximation) (ι : Type) [Fintype ι] : ∃ c₀ : ℕ, ∀ C : ℕ, ∃ e : Fin c₀ → ℕ, ∀ (u : ℝ) (χ : Option ι → ℝ), 1 < u →
    χ none = 1 → (∀ i, 0 < χ i) → ∃ (s : Fin c₀) (a : Option ι → ℤ) (ψ : ℤ → ℝ), 0 < e s ∧ a none = 0 ∧ ψ 0 = 0 ∧
      (∀ i, Real.exp (ψ (a i)) ^ 2 * χ i ≤ u ^ (4 * e s)) ∧
      (∀ i j k l, χ k * χ l ≤ u ^ 4 * (χ i * χ j) → a i + a j ≤ a k + a l) ∧
      (∀ i j k, a k = a i + a j → ψ (a k) = ψ (a i) + ψ (a j)) ∧
      ∀ i j, a j < a i → C * (e s * Real.log u) ≤ ψ (a i) - ψ (a j) := by
  classical
  refine (w (Option ι)).imp fun c₀ w C => (w (C + 7)).imp fun e w u χ u1 h0 p => ?_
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

theorem quadratic_coordinate_bound {D : IsHypersurfacePresentation} {P : matrix_transformation_group D.n} {y : complex_coordinate_condition D.n ℝ} {c u : ℝ} {χ : Fin D.n → ℝ} (c0 : 0 < c) (eventually_one_le_weighted_norm_sq : c⁻¹ ≤ u) (m : y ∈ D.X)
    (w : SiegelGeometry.DifferentialHeightData c ((exists_congruent_lift_of_small_coordinates ℝ P)ᵀ * D.exists_exponential_summability y * exists_congruent_lift_of_small_coordinates ℝ P) χ) : (∀ i j, |𝐐[D, y] (exists_common_pullback_ring P i) (exists_common_pullback_ring P j)| ≤ u * χ i) ∧
      ∀ x i, χ i * (exists_common_pullback_ring P).repr x i ^ 2 ≤ u * 𝐐[D, y] x x := by
  have k : ∀ a b, 𝐐[D, y] (exists_congruent_lift_of_small_coordinates ℝ P *ᵥ a) (exists_congruent_lift_of_small_coordinates ℝ P *ᵥ b) = a ⬝ᵥ ((exists_congruent_lift_of_small_coordinates ℝ P)ᵀ * D.exists_exponential_summability y * exists_congruent_lift_of_small_coordinates ℝ P) *ᵥ b := fun a b => by
    rw [quotient_mk_eq_of_eventually_eq, ← vecMul_transpose _ a, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
  have z : ∀ {a b : ℝ}, c * a ≤ b → 0 ≤ b → a ≤ u * b := fun l exi_122 =>
    ((le_inv_mul_iff₀ c0).2 l).trans (mul_le_mul_of_nonneg_right eventually_one_le_weighted_norm_sq exi_122)
  refine ⟨fun i j => z ?_ (w.2.1 i).le, fun x i => z ?_ ((matrix_reduction_of_auxiliary_bounds m).dot_mul_vec_nonneg_of_mem _)⟩
  · rw [column_eq_mul_single, column_eq_mul_single, k, single_dotProduct, one_mul, mulVec_single_one]
    exact w.2.2.1 i j
  · have := (w.2.2.2 _).trans_eq (k (exists_congruent_lift_of_small_coordinates ℝ P⁻¹ *ᵥ x) _).symm
    rw [mulVec_mulVec, (lift_mul_inv_and_inv_mul P).1, one_mulVec] at this
    exact (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => χ i * (exists_congruent_lift_of_small_coordinates ℝ P⁻¹ *ᵥ x) i ^ 2)
      (fun j _ => mul_nonneg (w.2.1 j).le (sq_nonneg _)) (Finset.mem_univ i)) c0.le).trans this

theorem exponential_eigenvector_bound (pow_100 : SiegelGeometry.valuation_reduction_principle) (exists_square_decomposition_of_quartic : SiegelGeometry.nondegenerate_matrix_conditions) (w : short_relation_gap_approximation) : analytic_derivative_condition_22 := fun n => by
  choose c c0 mk using R.invariant_subspace_isometry pow_100 exists_square_decomposition_of_quartic
  choose k hk using fun m => pow_unbounded_of_one_lt (c m)⁻¹ one_lt_two
  choose c₀ hw using fun m => differential_bound_of_chart_power w (Fin m)
  have cont_diff_at_smul_fderiv_apply : ∀ (f : ℕ → ℕ), ∀ m ≤ n, f m ≤ ∑ i ∈ Finset.range (n + 1), f i := fun f m l =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le l))
  refine ⟨∑ m ∈ Finset.range (n + 1), c₀ m, fun C _ => ?_⟩
  choose e he using fun m => hw m (10 * C)
  refine ⟨∑ m ∈ Finset.range (n + 1), (k m + m + 1) * (10 * ∑ s, e m s), fun D X _ _ d l =>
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
    refine Nat.pow_le_pow_right (by omega) (le_trans ?_ (cont_diff_at_smul_fderiv_apply (fun m => (k m + m + 1) * (10 * ∑ s, e m s)) _ l))
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Finset.single_le_sum (f := e D.n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)))
  · rw [orbit_chart_restriction, ← pullback_eq_cast_transpose_row, quadratic_form_eq_neg_dot_product]
    exact ⟨B.2.2 i, S.exi_200 i⟩
  · obtain ⟨⟨i, rfl⟩, j, rfl⟩ := And.intro (r b q) (r c q')
    exact S.field_tower_derivation_property_of_uniformity i j

theorem analytic_of_nondegenerate_matrix (pow_100 : SiegelGeometry.valuation_reduction_principle) (exists_square_decomposition_of_quartic : SiegelGeometry.nondegenerate_matrix_conditions) : analytic_derivative_bound_2 := fun _ => exponential_eigenvector_bound pow_100 exists_square_decomposition_of_quartic

end finite_scale_index.polynomial_differentiation_condition_1.U

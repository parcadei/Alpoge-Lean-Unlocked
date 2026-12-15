import P.ExistsBaseCoordinatesOfGaloisStableLin_M84741
import P.ExistsPositiveTraceRatio_M89270
import P.DeterminantProductEquationsOfPos_M73162
import P.PadicComplexValuationPartialDeriv_M23218
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.R
open Matrix Complex finite_scale_index.L
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation power_series_order_ideal exi_130 complex_of_rooted_direction_system derivation_to_triples stacked_period_matrix toR exists_derivation_over_algebraic_extension real_matrix_of_int PlaceSpecialization disjoint_average_norm_dist_bounds coefficient_norm_estimate nondegenerate_matrix_conditions_hold)
open SiegelGeometry.number_field_prime_condition_16 (exists_nonzero_twisted_power_sum)
open W (BoundedAlgebraicInteger bounded_complex_family ThetaLevelHypotheses bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation WronskianValuationBounds valuative_differential_condition rational_matrix_bound_2)
open analytic_on_complex_ball (sum_100 exists_bounded_integer_kernel_generators local_parameter)
open SiegelGeometry.finite_place_chordal_distance_properties.T (real_matrix_of_int_mul_3 real_matrix_inv_mul to_real_of_int up)
open finite_scale_index.polynomial_differentiation_condition_1.T (map_pow_and_aeval_of_map_mul_right clear)
variable {D : IsHypersurfacePresentation} {g B : ℕ} {q : ℚ} {l : transform_compatible D.n ℚ} {r : Fin D.n → upper_half_plane_relation g ℚ} {τ : complex_coordinate_condition D.n ℝ → WittCoordinateLift g} {x y v : complex_coordinate_condition D.n ℝ} {T : ℝ}
theorem uniform_symplectic_reduction_bound (pow_100 : PolynomialMethods.FiniteVariableFamily.valuation_reduction_principle) (g : ℕ) : PolynomialMethods.FiniteVariableFamily.determinant_product_equations (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds g) (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 3) PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds fun (C : ℕ) => 0 < C ∧ ∀ σ ∈ exi_130 g, ∀ (𝒜 : Set (upper_half_plane_relation g ℤ)) (ν : ℝ), 1 ≤ ν →
    (∀ A ∈ 𝒜, PlaceSpecialization (real_matrix_of_int A) ∧ sum_sq_norm_inner_matrix_mul_vec_eq (complex_of_rooted_direction_system σ) (real_matrix_of_int A) ≤ ν) → complex_of_rooted_direction_system σ ∈ Submodule.span ℝ (real_matrix_of_int '' 𝒜) → ∃ δ : SiegelGeometry.GermExpressionBound g,
      (∀ i j, |complex_of_rooted_direction_system (SiegelGeometry.arithmeticAction_1 δ.1 σ) i j| ≤ C * ν) ∧
        ∀ A, PlaceSpecialization A → ∀ i j, (real_matrix_of_int δ.1 * A * real_matrix_of_int δ⁻¹.1) i j ^ 2 ≤ C * ν ^ 2 * sum_sq_norm_inner_matrix_mul_vec_eq (complex_of_rooted_direction_system σ) A := by
  obtain ⟨c, hc, pow_100⟩ := pow_100 g
  obtain ⟨a, ha, H⟩ := PolynomialMethods.FiniteVariableFamily.PolynomialDifferentiation_4.determinant_product_equations_of_pos SiegelGeometry.binary_polynomial_relations g hc
  obtain ⟨b, hb, H'⟩ := PolynomialMethods.FiniteVariableFamily.PolynomialDifferentiation_4.exists_bounded_homogeneous_matrix SiegelGeometry.coordinate_degree_holds g ha
  have m0 := lt_min ha hb
  obtain ⟨R, hR⟩ := PolynomialMethods.FiniteVariableFamily.exists_nat_ge_real (1 + c⁻¹ + a⁻¹ + (min a b ^ 2)⁻¹)
  obtain ⟨maximal_valuation_difference, has_prescribed_valuation_weights_1, has_prime_valuation_power_bound, coordinate_valuation_1⟩ : 1 ≤ (R : ℝ) ∧ 1 ≤ R * c ∧ 1 ≤ R * a ∧ 1 ≤ R * min a b ^ 2 := by
    have k : ∀ x : ℝ, 0 < x → x⁻¹ ≤ R → 1 ≤ R * x := fun x x0 h => (inv_le_iff_one_le_mul₀ x0).1 h
    have := inv_pos.2 hc
    have := inv_pos.2 ha
    have := inv_pos.2 (pow_pos m0 2)
    exact ⟨by linarith, k _ hc (by linarith), k _ ha (by linarith), k _ (pow_pos m0 2) (by linarith)⟩
  refine ⟨2 * R ^ 3, Nat.cast_pos (α := ℝ).1 (by push_cast; positivity), fun σ hσ 𝒜 ν denominator_ne_zero_and_spec h hs => ?_⟩
  obtain ⟨δ, r⟩ := pow_100 σ hσ
  have e := SiegelGeometry.finite_place_chordal_distance_properties.T.symplectic_action_mem_and_intertwine nondegenerate_matrix_conditions_hold δ hσ
  obtain ⟨χ, x1, deformed_anticommutator⟩ : ∃ χ : power_series_order_ideal g → ℝ, (∀ i, χ (.inl i) = ((SiegelGeometry.arithmeticAction_1 δ.1 σ i i).im)⁻¹ ∧ χ (.inr i) = (SiegelGeometry.arithmeticAction_1 δ.1 σ i i).im) ∧
    SiegelGeometry.DifferentialHeightData a (SiegelGeometry.finite_type_of_open_fiber_point (SiegelGeometry.arithmeticAction_1 δ.1 σ)) χ := ⟨_, fun _ => ⟨rfl, rfl⟩, (H _ r).1⟩
  have w := ((SiegelGeometry.type_a_root_relations_1 _ _ _ _ _ m0 ((SiegelGeometry.type_a_root_relations_1 _ Unit _ _ _ ha deformed_anticommutator).1 _ m0 (min_le_left _ _))).2 _ _
    ((SiegelGeometry.type_a_root_relations_1 _ Unit _ _ _ hb (H' _ _ deformed_anticommutator).2).1 _ m0 (min_le_right _ _))).1
  have k : ∀ A, PlaceSpecialization A → ∀ i j, χ i * (χ j)⁻¹ * (real_matrix_of_int δ.1 * A * real_matrix_of_int δ⁻¹.1) i j ^ 2 ≤ R * sum_sq_norm_inner_matrix_mul_vec_eq (complex_of_rooted_direction_system σ) A := fun A s i j => by
    have n : sum_sq_norm_inner_matrix_mul_vec_eq (complex_of_rooted_direction_system σ) A = sum_sq_norm_inner_matrix_mul_vec_eq (complex_of_rooted_direction_system (SiegelGeometry.arithmeticAction_1 δ.1 σ)) (real_matrix_of_int δ.1 * A * real_matrix_of_int δ⁻¹.1) := by
      rw [sum_sq_norm_inner_matrix_mul_vec_eq, sum_sq_norm_inner_matrix_mul_vec_eq, e, ← mul_assoc, trace_mul_comm _ (real_matrix_of_int δ⁻¹.1)]
      simp only [mul_assoc, ← mul_assoc (real_matrix_of_int δ⁻¹.1) (real_matrix_of_int δ.1), real_matrix_inv_mul, one_mul]
    have s' := SiegelGeometry.finite_place_chordal_distance_properties.T.place_specialization_mul_1 δ s
    generalize real_matrix_of_int δ.1 * A * real_matrix_of_int δ⁻¹.1 = A' at n s'
    have := w.2.2.2 fun p => A' p.1 p.2
    rw [show _ ⬝ᵥ _ = sum_sq_norm_inner_matrix_mul_vec_eq (complex_of_rooted_direction_system σ) A by
      rw [n, sum_sq_norm_inner_matrix_mul_vec_eq, ← SiegelGeometry.finite_place_chordal_distance_properties.T.exists_spanning_families_of_power_bound coefficient_norm_estimate r.1 s', ← SiegelGeometry.finite_place_chordal_distance_properties.T.kronecker_apply_1, dotProduct, Fintype.sum_prod_type_right]; rfl] at this
    have z := fun p => mul_nonneg (w.2.1 p).le (sq_nonneg (A' p.1 p.2))
    exact (Finset.single_le_sum (fun p _ => z p) (Finset.mem_univ (i, j))).trans ((le_mul_of_one_le_left
      (Finset.sum_nonneg fun p _ => z p) coordinate_valuation_1).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this R.cast_nonneg))
  have h_le_4323 : 1 ≤ R * ν := one_le_mul_of_one_le_of_one_le maximal_valuation_difference denominator_ne_zero_and_spec
  have mixed_anticommutator_eq_scaled_delta : ∀ i, (SiegelGeometry.arithmeticAction_1 δ.1 σ i i).im ≤ R * ν := fun i => not_lt.1 fun lt => by
    refine (r.1.2.inv.diag_pos (i := i)).ne' ((congrFun (congrFun e (.inr i)) (.inl i)).trans (LinearMap.mem_ker (f := entryLinearMap ℝ ℝ
      (Sum.inr i) (Sum.inl i) ∘ₗ LinearMap.mulRight ℝ (real_matrix_of_int δ⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (real_matrix_of_int δ.1)).1 (Submodule.span_le.2 ?_ hs)))
    rintro _ ⟨A, m, rfl⟩
    have := (k _ (h A m).1 (.inr i) (.inl i)).trans (mul_le_mul_of_nonneg_left (h A m).2 R.cast_nonneg)
    change (real_matrix_of_int δ.1 * real_matrix_of_int A * real_matrix_of_int δ⁻¹.1) _ _ = 0
    rw [← real_matrix_of_int_mul_3, ← real_matrix_of_int_mul_3, real_matrix_of_int, map_apply] at this ⊢
    rw [(x1 i).1, (x1 i).2, inv_inv] at this
    by_contra z
    have map_zeta_ratio_inv_action : (1 : ℝ) ≤ ((δ.1 * A * δ⁻¹.1) (.inr i) (.inl i) : ℤ) ^ 2 := by
      exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs (by exact_mod_cast z))
    nlinarith [mul_le_mul_of_nonneg_left map_zeta_ratio_inv_action (mul_self_nonneg (SiegelGeometry.arithmeticAction_1 δ.1 σ i i).im)]
  have y2 : ∀ i, ((SiegelGeometry.arithmeticAction_1 δ.1 σ i i).im)⁻¹ ≤ R * ν := fun i => (inv_anti₀ hc (r.2.1 i)).trans
    (((inv_le_iff_one_le_mul₀ hc).2 has_prescribed_valuation_weights_1).trans (le_mul_of_one_le_right R.cast_nonneg denominator_ne_zero_and_spec))
  have h_le_4472 : ∀ i, χ i ≤ R * ν ∧ (χ i)⁻¹ ≤ R * ν := by
    rintro (i | i)
    exacts [by rw [(x1 i).1, inv_inv]; exact ⟨y2 i, mixed_anticommutator_eq_scaled_delta i⟩, by rw [(x1 i).2]; exact ⟨mixed_anticommutator_eq_scaled_delta i, y2 i⟩]
  refine ⟨δ, fun i j => ?_, fun A s i j => ?_⟩
  · have n1 : |SiegelGeometry.aeval_zero_of_universal_vanishing ((SiegelGeometry.arithmeticAction_1 δ.1 σ).map im) i j| ≤ R * (R * ν) := by
      rcases i with i | i <;> rcases j with j | j
      swap
      · exact (le_mul_of_one_le_left (abs_nonneg _) has_prescribed_valuation_weights_1).trans
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ((r.2.2.1 i j).trans (mixed_anticommutator_eq_scaled_delta i)) R.cast_nonneg)
      all_goals exact abs_zero.trans_le (by positivity)
    have power_growth_estimate_of_le_pow := (le_mul_of_one_le_left (abs_nonneg _) has_prime_valuation_power_bound).trans
      ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left ((H _ r).2 i j) R.cast_nonneg))
    have := abs_sub ((complex_of_rooted_direction_system (SiegelGeometry.arithmeticAction_1 δ.1 σ) + SiegelGeometry.aeval_zero_of_universal_vanishing ((SiegelGeometry.arithmeticAction_1 δ.1 σ).map im)) i j) (SiegelGeometry.aeval_zero_of_universal_vanishing ((SiegelGeometry.arithmeticAction_1 δ.1 σ).map im) i j)
    rw [Matrix.add_apply, add_sub_cancel_right, ← Matrix.add_apply] at this
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h_le_4323 R.cast_nonneg, mul_le_mul_of_nonneg_right maximal_valuation_difference (show (0 : ℝ) ≤ R * (R * ν) by positivity)]
  · have p1 := deformed_anticommutator.2.1 i
    have p2 := deformed_anticommutator.2.1 j
    have shifted_commutator_sandwich_eq_zero := k A s i j
    have := mul_le_mul (mul_le_mul (h_le_4472 i).2 (h_le_4472 j).1 p2.le (by positivity)) shifted_commutator_sandwich_eq_zero (by positivity) (by positivity)
    rw [← mul_assoc, mul_mul_mul_comm, inv_mul_cancel₀ p1.ne', mul_inv_cancel₀ p2.ne', one_mul, one_mul] at this
    push_cast
    nlinarith [sq_nonneg ((real_matrix_of_int δ.1 * A * real_matrix_of_int δ⁻¹.1) i j)]
variable (h : IterateGrowthBounds D l r τ B q) {m : ℕ} {V : transform_compatible D.n ℤ} {R : Fin D.n → upper_half_plane_relation g ℤ}
include h
omit h
theorem finite_condition_of_valuation_reduction (pow_100 : PolynomialMethods.FiniteVariableFamily.valuation_reduction_principle) (derivative_transformed_section : measure_family_condition) : coordinate_lift_condition_1 (h_arg_2719 := (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 9)) (Sₜ := PolynomialMethods.FiniteVariableFamily.BoundedCoefficientFamily.top) fun c q D _ l r τ B => ∃ m V R, IntegralMatrixRealization l r m V R ∧ ∀ Z : ℕ, let T : ℝ := (B + Z + 2) ^ c
    (2 ≤ T ∧ D.n ≤ T ∧ m ≤ T ∧ Z ≤ T ∧ B + q ≤ T) ∧ ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), WronskianValuationBounds D Z y → ∃ P δ, ProjectiveLatticeEmbedding D τ y T P δ := fun n g q => by
  obtain ⟨C, C0, exists_rational_intertwiner_of_weight_vanishing⟩ := uniform_symplectic_reduction_bound pow_100 g
  obtain ⟨c, derivative_transformed_section⟩ := derivative_transformed_section n
  obtain ⟨e, e1, e2, spe_100⟩ := PolynomialMethods.FiniteVariableFamily.annihilation_scalar_extension <| show ∃ e, n + 1 ≤ e ∧ c ≤ e ∧ ⌈q⌉₊ + 2 ≤ e from ⟨n + c + ⌈q⌉₊ + 2, by omega, by omega, by omega⟩
  refine ⟨C + 8 * e * 2, fun D l r τ B n1 s1 shifted_commutator_sandwich_eq_zero h => ?_⟩
  obtain ⟨m, V, R, z, m1⟩ := conjugate_matrix_action_bound h
  refine ⟨m, V, R, z, fun Z => ?_⟩
  have constantZero_1 : (0 : ℝ) ≤ B := B.cast_nonneg
  have ScaledDerivationConditions : (0 : ℝ) ≤ Z := Z.cast_nonneg
  have q0 : (0 : ℝ) < q := by exact_mod_cast h.inv.2.2.2.2
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = B + Z + 2 := ⟨_, rfl⟩
  have t : 2 ≤ x := by linarith
  have x1 : ∀ k, 0 < k → x ≤ x ^ k := fun k com_109 => le_self_pow₀ (by linarith) com_109.ne'
  have dot_product_singleton_words : (m : ℝ) ≤ x ^ e := (Nat.cast_le.2 m1).trans (by
    rw [Nat.cast_pow]; exact (pow_le_pow_left₀ constantZero_1 (by linarith) _).trans (pow_le_restrict_scalars t (by omega)))
  have bracket_quadratic_form_le : (B : ℝ) + q ≤ x ^ e := (add_le_add (le_trans (by linarith) (x1 _ (Nat.succ_pos ⌈q⌉₊))) (le_trans
    (by exact_mod_cast Nat.le_ceil q) ((nat_cast_le_pow_self t _).trans (pow_le_restrict_scalars t (Nat.le_succ _))))).trans ((ana_101 t _).trans (pow_le_restrict_scalars t spe_100))
  have l1 : x ^ e ≤ x ^ (C + 8 * e * 2) := pow_le_restrict_scalars t (by omega)
  rw [← hx]
  refine ⟨⟨t.trans (x1 _ (by omega)), (nat_cast_le_pow_self t _).trans (pow_le_restrict_scalars t (by omega)), dot_product_singleton_words.trans l1, le_trans (by linarith) (x1 _ (by omega)),
    bracket_quadratic_form_le.trans l1⟩, fun y hy int_109 => ?_⟩
  obtain ⟨P, hP⟩ := (derivative_transformed_section D B n1 s1 shifted_commutator_sandwich_eq_zero 3 Z y int_109).1
  replace hP : ∀ i, quadratic_forms_eq_sum_embeddings D y (projective_line_zero_count (P.1ᵀ i)) ≤ x ^ e := fun i => (hP i).trans (hx ▸ pow_le_restrict_scalars (hx ▸ t) e2)
  obtain ⟨Z', map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := exists_common_valuation_denominator h
  have log_product_ratio_le_matrix_bound : 2 ≤ x ^ e := t.trans (x1 _ (by omega))
  obtain ⟨δ, d1, d2⟩ := exists_rational_intertwiner_of_weight_vanishing _ (exists_combined_theta_data h hy) _ (x ^ (8 * e)) (one_le_pow₀ (by linarith)) (by
      rintro A (⟨_, ⟨i, rfl⟩, rfl⟩ | a)
      · obtain ⟨f1, f2⟩ := z.exists_base_coordinates_of_galois_stable_line h hy (P.1ᵀ i)
        refine ⟨(z.sum_sq_norm_inner_matrix_mul_vec_eq h hy f1).1, (z.sum_sq_norm_inner_matrix_mul_vec_eq h hy f1).2.trans ?_⟩
        have := quadratic_forms_bound hy.1 (projective_line_zero_count (P.1ᵀ i))
        have := quadratic_forms_bound hy.1 (projective_line_zero_count (V *ᵥ P.1ᵀ i))
        calc _ ≤ x ^ e * ((x ^ e) ^ 2 * ((x ^ e) ^ 2 * ((x ^ e) ^ 2 * x ^ e))) := by
              gcongr
              refine f2.trans ?_
              gcongr
              exacts [by nlinarith, hP i]
          _ = _ := by ring
      · exact ⟨(map_zeta_ratio_inv_action A a).2.1, (real_matrix_descent_eq_int_cast (exists_combined_theta_data h hy) (map_zeta_ratio_inv_action A a).2.1 ((determinant_product_equations_of_fintype y hy).1 A a)).trans_le (le_trans (by exact_mod_cast (map_zeta_ratio_inv_action A a).2.2.1)
          (le_trans (b := x) (a := (B : ℝ)) (by linarith) (x1 _ (by omega))))⟩)
    ((determinant_product_equations_of_fintype y hy).2 m V R z (Set.range fun i => V *ᵥ P.1ᵀ i) (by
      obtain ⟨c, hc⟩ := exists_transpose_row_expansion P y
      refine (Submodule.smul_mem_iff _ (mul_ne_zero (Nat.cast_ne_zero (R := ℝ).2 z.m0.ne') two_ne_zero)).1 ?_
      rw [show ((m : ℝ) * 2) • y = real_matrix_of_int V *ᵥ y by rw [z.hV, smul_mulVec, add_mulVec, one_mulVec, hy.2, mul_smul, two_smul], hc,
        mulVec_sum]
      exact sum_mem fun i _ => by
        rw [mulVec_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨i, rfl⟩, cast_mul_vec _ _⟩)))
  refine ⟨P, δ, fun i => (hP i).trans l1, fun i j => (d1 i j).trans ((map_pow_and_aeval_of_map_mul_right _ _ t).trans (pow_le_restrict_scalars t (by omega))), fun A s i j => ?_⟩
  have := d2 A s i j
  rw [← pow_mul] at this
  exact this.trans (mul_le_mul_of_nonneg_right (map_pow_and_aeval_of_map_mul_right _ _ t) (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans this) (by positivity)))
end finite_scale_index.polynomial_differentiation_condition_1.R

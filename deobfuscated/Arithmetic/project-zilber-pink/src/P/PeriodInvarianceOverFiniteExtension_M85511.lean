import P.ExistsFractionOfAdjoinEq_M20963

set_option autoImplicit false
open PolynomialMethods.FiniteCoordinates (bounded_range_condition is_compatible_lie_extension add_le_pow_add_succ mul_le_pow_add_of_le_pow_3 pow_le_pow_mul_of_le_pow coordinate_field_condition_var centralizer_commute_image)
variable {R₀ : ℕ} (B₀ : PolynomialMethods.ContainsSpecialLinear_1 R₀)

section

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.R
open Matrix SiegelGeometry
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ}
theorem finite_coordinate_bound {κ : Type} [Fintype κ] [DecidableEq κ] {c C : ℝ} (H : PolynomialMethods.FiniteCoordinates.finite_index_scale κ c C) : PolynomialMethods.FiniteCoordinates.absolute_value_family κ c C := by
  intro Q A P P' χ ν e w d s h0 t
  have e1 : real_matrix_of_int P * real_matrix_of_int P' = 1 := by rw [← real_matrix_of_int_mul, e]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have e2 : ∀ X, real_matrix_of_int P * (real_matrix_of_int P' * X) = X := fun X => by rw [← mul_assoc, e1, one_mul]
  have spe_100 : ∀ X, (real_matrix_of_int P')ᵀ * ((real_matrix_of_int P)ᵀ * X) = X := fun X => by rw [← mul_assoc, ← transpose_mul, e1, transpose_one, one_mul]
  have u : IsUnit ((real_matrix_of_int P)ᵀ * Q * real_matrix_of_int P).det := by
    have := isUnit_det_of_right_inverse e1
    rw [det_mul, det_mul, det_transpose]; exact (this.mul d.isUnit).mul this
  have s' : (real_matrix_of_int (P' * A * P))ᵀ * ((real_matrix_of_int P)ᵀ * Q * real_matrix_of_int P) = (real_matrix_of_int P)ᵀ * Q * real_matrix_of_int P * real_matrix_of_int (P' * A * P) := by
    simp only [real_matrix_of_int_mul, transpose_mul, mul_assoc, e2, spe_100]
    rw [← mul_assoc _ Q, s, mul_assoc]
  refine H _ χ ν {P' * A * P} w h0 (fun _ h => ?_) _ rfl (Submodule.subset_span ⟨_, rfl, ?_⟩)
  · rw [h, s', trace_mul_comm, mul_assoc _ _ (real_matrix_of_int (P' * A * P)), nonsing_inv_mul_cancel_left _ _ u]
    simp only [real_matrix_of_int_mul, mul_assoc, e2]
    rwa [trace_mul_comm, mul_assoc, mul_assoc, e1, mul_one]
  · rw [mul_assoc _⁻¹, s', nonsing_inv_mul_cancel_left _ _ u]
end finite_scale_index.R
end
end
section

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ClosedProjectiveEmbedding
open Matrix Complex SiegelGeometry SiegelGeometry.finite_place_chordal_distance_properties IntermediateField
variable {g : ℕ}
open MatrixSubmoduleGeometry in
theorem generated_algebra_of_coordinate_lift (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (le_one_sub_inv_mul : height_condition) (d : integral_extension_condition_3) (c2 : MatrixSubmoduleGeometry.automorphic_period_and_dual_lattice_laws) {g M : ℕ} {c₁ : ℝ} {𝒯 : _} (hM : 0 < M) (number_field_polynomial_data_2 : 4 ∣ M) (B : Base g M c₁ 𝒯)
    (a1 : level_action_with_cyclotomic_multiplier g M) : ∀ (τ : WittCoordinateLift g) k σ, GeneratedFunctionAlgebra M k τ → bou_100 k σ → ∃ u, GaloisLevelCompatibility σ τ τ u ∧ SiegelGeometry.congruent_at_prime M (u M) 1 := by
  intro τ k σ hk hσ
  obtain ⟨τ', u, mk, l, hu, hl⟩ := a1 σ τ hk.1
  have z : IsPrimitiveRoot (ex (1 / (2 * M ^ 2))) (2 * M ^ 2) := by
    exact_mod_cast ex_one_div_is_primitive_root (n := 2 * M ^ 2) (by positivity)
  rw [hσ _ (root_eq_zero_or_mem hM hk.2.2.1 ((z.pow_eq_one_iff_dvd _).2 ⟨4, by ring⟩)), ex_int_div] at hl
  have dl := (z.zpow_eq_one_iff_dvd (l - 1)).1 (by
    rw [zpow_sub_one₀ (z.ne_zero (by positivity)), ← hl, mul_inv_cancel₀ (z.ne_zero (by positivity))])
  have u1 : SiegelGeometry.congruent_at_prime (2 * M ^ 2) (u (2 * M ^ 2)) 1 := by
    rw [hu, ← fromBlocks_one]
    rintro (i | i) (j | j)
    · exact (dl.mul_right ((1 : Matrix _ _ ℤ) i j)).trans (dvd_of_eq (sub_one_mul _ _))
    all_goals simp [-fromBlocks_one]
  obtain ⟨κ, h_ne_zero_319, h⟩ := mk.val
  replace h : ∀ c, σ (number_field_evaluation_estimate M τ c) = κ * number_field_evaluation_estimate M τ' c := fun c => by
    have p := (c2 _ _ _ _ ((d g).2 τ' mk.tgt).1).1 M hM 0
    rw [period_action_zero] at p
    rw [theta_series_coordinate_formula d hk.1, theta_series_coordinate_formula d mk.tgt, ← complex_series_rational_argument d hk.1, h M _ (by positivity) dvd_rfl, complex_series_rational_argument d mk.tgt, ← p, ← p]
    obtain ⟨m, hm⟩ := MatrixSubmoduleGeometry.congruent_iff_eq_add_smul.1 u1
    congr 2
    ext i
    rw [hm, add_mulVec, smul_mulVec, one_mulVec, dist_le_of_rare_residue_error, dist_le_of_rare_residue_error, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
      Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
  obtain ⟨T, hT, adjoint_relation_of_local_coordinates⟩ := B.exists_bounded_eliminant_of_invariant_family τ hk.1
  obtain ⟨c₀, hc⟩ := Finset.card_pos.1 (B.card T hT ▸ (by positivity) : 0 < T.card)
  have n0 := Finset.prod_ne_zero_iff.1 adjoint_relation_of_local_coordinates c₀ hc
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, rfl⟩ := B.sep τ' mk.tgt τ hk.1 ⟨κ * number_field_evaluation_estimate M τ c₀ / σ (number_field_evaluation_estimate M τ c₀), div_ne_zero (mul_ne_zero h_ne_zero_319 n0) n1, funext fun c => by
    have := hσ _ (hk.2.2.2 c₀ c)
    rw [tangent_minor_cross_identity, map_div₀, h c, div_eq_div_iff n1 n0] at this
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  have h_loc_13857 := (B.symplectic_phase_eq γ hγ).imp (congruent_of_dvd (number_field_polynomial_data_2.mul_left 2)) (congruent_of_dvd (number_field_polynomial_data_2.mul_left 2))
  have analytic_complexity_bound : M ∣ 2 * M ^ 2 := (dvd_pow_self M two_ne_zero).mul_left 2
  have u4 := (congruent_iff_reduction_eq_1.1 (mk.cyclotomic_exponents_compatible M _ (by positivity) analytic_complexity_bound)).trans (congruent_iff_reduction_eq_1.1 (congruent_of_dvd analytic_complexity_bound u1))
  have m1 := (le_one_sub_inv_mul g).1 σ _ _ _ _ _ _ mk ((le_one_sub_inv_mul g).2 γ τ' mk.tgt h_loc_13857)
  obtain e | e := (B.symplectic_phase_eq γ hγ).imp (congruent_of_dvd (Dvd.intro_left 2 rfl)) (congruent_of_dvd (Dvd.intro_left 2 rfl))
  · exact ⟨_, m1, by simpa only [congruent_iff_reduction_eq_1, map_mul, u4, map_one, mul_one] using e⟩
  · have dot_product_singleton_words := (le_one_sub_inv_mul g).2 ⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩ _ hk.1 (.inr (congruent_iff_reduction_eq_1.2 rfl))
    rw [(exists_square_decomposition_of_quartic g).1 (Subtype.val (⟨-1, _⟩ : GermExpressionBound g)), show exists_derivation_over_algebraic_extension (-1 : upper_half_plane_relation g ℤ) = -1 from (fibre_relation_neg _).trans (congrArg _ matrix_transfer_one),
      ((exists_square_decomposition_of_quartic g).2.2.1 _).2] at dot_product_singleton_words
    exact ⟨_, (le_one_sub_inv_mul g).1 σ _ _ _ _ _ _ m1 dot_product_singleton_words, by
      simp only [congruent_iff_reduction_eq_1, map_mul, u4, congruent_iff_reduction_eq_1.1 e, map_one, map_neg, mul_one, neg_mul_neg]⟩
end finite_scale_index.ClosedProjectiveEmbedding
end
end
section

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ClosedProjectiveEmbedding.SiegelFieldExtensions
open Matrix
open SiegelGeometry (upper_half_plane_relation WittCoordinateLift power_series_order_ideal ex exists_derivation_over_algebraic_extension)
theorem coordinate_absolute_value_bound {g M : ℕ} (hM : 0 < M) (d3 : 3 ∣ M) (H : SiegelGeometry.level_action_with_cyclotomic_multiplier g M) : PolynomialMethods.FiniteCoordinates.comparison_field g (ex (1 / (2 * M ^ 2))) := by
  have n0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  refine ⟨IsIntegral.of_pow (n := 2 * M ^ 2) (by positivity) ?_, fun σ s τ t => ?_⟩
  · have : ((2 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (1 / (2 * M ^ 2))) = 2 * Real.pi * Complex.I := by
      push_cast; field_simp
    rw [ex, ← Complex.exp_nat_mul, this, Complex.exp_two_pi_mul_I]; exact isIntegral_one
  obtain ⟨τ', v, m, k, e1, e2⟩ := H σ τ t
  rw [s, ex, ex, Complex.exp_eq_exp_iff_exists_int] at e2
  obtain ⟨j, e2⟩ := e2
  have spe_100 : (1 : ℂ) = k + j * (2 * M ^ 2) := by
    have := mul_left_cancel₀ Complex.two_pi_I_ne_zero
      (e2.trans (show _ = 2 * Real.pi * Complex.I * (k / (2 * M ^ 2) + j) by ring))
    field_simp at this; linear_combination this
  have finite_prime_condition_of_max_valuation_diff : (1 : ℤ) = k + j * (2 * M ^ 2) := by exact_mod_cast spe_100
  refine ⟨τ', v, m, fun a b => ?_⟩
  have c := m.cyclotomic_exponents_compatible 3 (2 * M ^ 2) (by positivity) (Dvd.dvd.mul_left (dvd_pow d3 two_ne_zero) 2) a b
  obtain ⟨r, rfl⟩ := d3
  have d : (3 : ℤ) ∣ k - 1 := ⟨-(j * 6 * r ^ 2), by push_cast at finite_prime_condition_of_max_valuation_diff; linear_combination -finite_prime_condition_of_max_valuation_diff⟩
  have : ((3 : ℕ) : ℤ) ∣ (fromBlocks (k • 1) 0 0 1 - 1 : upper_half_plane_relation g ℤ) a b := by
    rcases a with a | a <;> rcases b with b | b
    · by_cases h : a = b
      · subst h; simpa only [Matrix.sub_apply, fromBlocks_apply₁₁, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, Nat.cast_ofNat] using d
      · simp only [Matrix.sub_apply, fromBlocks_apply₁₁, Matrix.smul_apply, one_apply_ne h, one_apply_ne (Sum.inl_injective.ne h), smul_zero, sub_zero, dvd_zero]
    all_goals simp [one_apply]
  rw [e1] at c
  simpa only [Matrix.sub_apply, sub_add_sub_cancel] using dvd_add c this
end finite_scale_index.ClosedProjectiveEmbedding.SiegelFieldExtensions
end
end
include B₀
section

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ClosedProjectiveEmbedding
open Matrix SiegelGeometry SiegelGeometry.number_field_prime_condition_16
open scoped Kronecker
variable {g : ℕ}
theorem finite_family_range_bound (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (mul_vec_eq_zero_of_det_ne_zero : TypeARootRelations) {g : ℕ} (z₀ : PolynomialMethods.FiniteCoordinates.Adj_101 g R₀) : bounded_range_condition 20 R₀ (PolynomialMethods.FiniteCoordinates.polynomial_evaluation_hypothesis_2 g) := by
  obtain ⟨c₀, c₁, c₂, C, ⟨c0, red⟩, ⟨c1, determinant_product_equations_of_pos⟩, ⟨c2, s1⟩, uniform_bound_self_adjoint_integral_matrix, hA⟩ := z₀.red
  have curve_point_vanishing_of_fiber_hypotheses := lt_min c1 c2
  replace uniform_bound_self_adjoint_integral_matrix := finite_scale_index.R.finite_coordinate_bound uniform_bound_self_adjoint_integral_matrix
  have io := z₀.io
  obtain ⟨A, hA, degree_factor⟩ : ∃ A : ℕ, C ≤ A ∧ A ≤ R₀ := ⟨_, hA, le_rfl⟩
  obtain ⟨c, hc, valuation_det_le_of_span⟩ : ∃ c, (∀ x : ℕ, ((2 * (A * (x * (x * Fintype.card (power_series_order_ideal g × power_series_order_ideal g)) + 1)) + 1) ^ Fintype.card (power_series_order_ideal g × power_series_order_ideal g)) ^
      Fintype.card (power_series_order_ideal g × power_series_order_ideal g) ≤ (x + 2) ^ c) ∧ c ≤ PolynomialMethods.A 20 R₀ :=
    ⟨_, fun x => pow_le_pow_mul_of_le_pow (pow_le_pow_mul_of_le_pow (add_le_pow_add_succ (mul_le_pow_add_of_le_pow_3 (centralizer_commute_image 2) (mul_le_pow_add_of_le_pow_3 (centralizer_commute_image A) (add_le_pow_add_succ (mul_le_pow_add_of_le_pow_3 coordinate_field_condition_var (mul_le_pow_add_of_le_pow_3 coordinate_field_condition_var (centralizer_commute_image _))) (centralizer_commute_image 1)))) (centralizer_commute_image 1)) _) _, by
      rw [Fintype.card_prod]; exact (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | with_reducible (first | apply PolynomialMethods.NumberFieldPolynomials_5.ad B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero B₀ | apply PolynomialMethods.FiniteCoordinates.bounded_comparison_of_total_degree) | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B₀ (by decide))⟩
  refine ⟨c, valuation_det_le_of_span, fun δ d0 τ₁ h₁ => ?_⟩
  obtain ⟨γ₁, r₁⟩ := red τ₁ h₁
  suffices H : IterateGrowthBounds _ fun τ => Med_100 c₀ τ ∧ level_period_relation δ (SiegelGeometry.arithmeticAction_1 γ₁.1 τ₁) τ by
    obtain ⟨F, a, b⟩ := H
    exact ⟨F, a.trans (hc δ), fun τ₂ h₂ i => (red τ₂ h₂).imp fun γ r => b _ ⟨r, i.arithmeticAction_1 exists_square_decomposition_of_quartic h₁ h₂ _ _⟩⟩
  generalize SiegelGeometry.arithmeticAction_1 γ₁.1 τ₁ = τ₁ at r₁
  generalize hX : A * (δ * (δ * Fintype.card (power_series_order_ideal g × power_series_order_ideal g)) + 1) = X
  have : ∀ τ, Med_100 c₀ τ ∧ level_period_relation δ τ₁ τ → ∃ M : Matrix (power_series_order_ideal g × power_series_order_ideal g) (power_series_order_ideal g × power_series_order_ideal g) ℤ, (∀ p q, M p q ∈ Finset.Icc (-X : ℤ) X) ∧
      (∀ T w, real_matrix_of_int M *ᵥ w = elliptic_quotient_parameter T → T * complex_of_rooted_direction_system τ₁ = complex_of_rooted_direction_system τ * T) ∧ ∃ φ w, IsUnit φ ∧ real_matrix_of_int M *ᵥ w = elliptic_quotient_parameter φ := by
    rintro τ ⟨r, 𝔞, ⟨φ₀, a, u⟩, b, e⟩
    choose φ e1 e2 spe_100 using fun q : power_series_order_ideal g × power_series_order_ideal g => e (finite_type_countable_fibre_relations (single q.1 q.2 1)) (integer_matrix_satisfies_system _)
    choose Z int_109 using fun q => (e2 q).ex
    obtain ⟨P, hP⟩ : ∃ P : Matrix (power_series_order_ideal g × power_series_order_ideal g) (power_series_order_ideal g × power_series_order_ideal g) ℝ, P = Matrix.of fun p q => elliptic_quotient_parameter (skew_adjoint_of_hermitian_contraction ℝ (φ q)) p := ⟨_, rfl⟩
    have m1 : real_matrix_of_int (Matrix.of fun p q : power_series_order_ideal g × power_series_order_ideal g => Z q p.1 p.2) = (δ : ℝ) • P := by
      ext p q
      simpa [real_matrix_of_int, finite_type_countable_fibre_relations, hP, elliptic_quotient_parameter] using congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun (int_109 q) p.1) p.2)
    have p1 := ((l1 g).1 _ r₁.1).2.2.1
    have w := ((mul_vec_eq_zero_of_det_ne_zero _ (power_series_order_ideal g) _ _ _ curve_point_vanishing_of_fiber_hypotheses ((mul_vec_eq_zero_of_det_ne_zero _ (power_series_order_ideal g) _ _ _ c1 (determinant_product_equations_of_pos τ r).1).1 _ curve_point_vanishing_of_fiber_hypotheses (min_le_left _ _))).2 _ _
      ((mul_vec_eq_zero_of_det_ne_zero _ (power_series_order_ideal g) _ _ _ c2 (s1 _ _ (determinant_product_equations_of_pos τ₁ r₁).1).2).1 _ curve_point_vanishing_of_fiber_hypotheses (min_le_right _ _))).1
    have coordinate_field_condition_reindex := ((l1 g).1 _ r.1).2.2.1.kronecker p1.inv
    have k : ∀ ψ ∈ 𝔞, elliptic_quotient_parameter (skew_adjoint_of_hermitian_contraction ℝ ψ) ᵥ* (finite_type_of_open_fiber_point τ ⊗ₖ (finite_type_of_open_fiber_point τ₁)⁻¹ * P) = elliptic_quotient_parameter (skew_adjoint_of_hermitian_contraction ℝ ψ) ᵥ* (finite_type_of_open_fiber_point τ ⊗ₖ (finite_type_of_open_fiber_point τ₁)⁻¹) := fun ψ m => funext fun q => by
      have := kronecker_pairing_eq_trace p1 (transpose_period_matrix_intertwining l1 r₁.1 r.1 (b ψ m))
      rw [hP]
      refine (this (skew_adjoint_of_hermitian_contraction ℝ (φ q))).trans ?_
      rw [← algebraic_independence_bound, ← map_mul, trace_rat_cast_matrix, spe_100 q ψ m, ← trace_rat_cast_matrix, map_mul, algebraic_independence_bound, ← this,
        show elliptic_quotient_parameter (skew_adjoint_of_hermitian_contraction ℝ (finite_type_countable_fibre_relations (single q.1 q.2 1))) = Pi.single q 1 by
          ext p
          by_cases o : q = p
          · subst o; simp [elliptic_quotient_parameter, finite_type_countable_fibre_relations]
          · have n : ¬(q.1 = p.1 ∧ q.2 = p.2) := fun k => o (Prod.ext k.1 k.2)
            simp [elliptic_quotient_parameter, finite_type_countable_fibre_relations, single_apply, n, Pi.single_eq_of_ne' o], mulVec_single_one]
      rfl
    generalize finite_type_of_open_fiber_point τ ⊗ₖ (finite_type_of_open_fiber_point τ₁)⁻¹ = G at w coordinate_field_condition_reindex k
    have s : Gᵀ = G := coordinate_field_condition_reindex.1
    have shifted_commutator_sandwich_eq_zero : Pᵀ * (G * P) = Pᵀ * G := Matrix.ext fun p q => by
      have := congrFun (k _ (e1 p)) q
      rw [hP] at this ⊢; exact this
    have mul_106 : Pᵀ * G = G * P := by
      have := congrArg transpose shifted_commutator_sandwich_eq_zero
      rwa [transpose_mul, transpose_mul, transpose_transpose, s, mul_assoc, shifted_commutator_sandwich_eq_zero, transpose_mul, s, transpose_transpose] at this
    obtain ⟨j, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := finite_scale_index.R.exists_nat_trace_of_idempotent (coordinate_field_condition_reindex.isUnit.mul_left_cancel (by rw [← mul_assoc, ← mul_106, mul_assoc, shifted_commutator_sandwich_eq_zero]) : P * P = P)
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : P * P = P := coordinate_field_condition_reindex.isUnit.mul_left_cancel (by rw [← mul_assoc, ← mul_106, mul_assoc, shifted_commutator_sandwich_eq_zero])
    have d1 : (δ : ℝ) ≠ 0 := by positivity
    refine ⟨Matrix.of fun p q => Z q p.1 p.2, fun p q => Finset.mem_Icc.2 (abs_le.1 ?_), fun T v h => ?_, _,
      (δ : ℝ)⁻¹ • elliptic_quotient_parameter (skew_adjoint_of_hermitian_contraction ℝ φ₀), u.map (skew_adjoint_of_hermitian_contraction ℝ), ?_⟩
    · have := uniform_bound_self_adjoint_integral_matrix G _ 1 1 _ (δ * (δ * Fintype.card (power_series_order_ideal g × power_series_order_ideal g)) + 1) (one_mul 1) (by simpa [real_matrix_of_int] using w) coordinate_field_condition_reindex.det_pos.ne'
        (by rw [m1, transpose_smul, smul_mul_assoc, mul_106, mul_smul_comm]) (by positivity) (by
          rw [m1, smul_mul_assoc, mul_smul_comm, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, trace_smul, trace_smul, deriv_eq_sub_base_value, smul_eq_mul, smul_eq_mul]
          refine le_trans ?_ (le_add_of_nonneg_right zero_le_one); gcongr) p q
      rw [one_mul, mul_one] at this
      rw [← hX]
      exact_mod_cast this.trans (mul_le_mul_of_nonneg_right hA (by positivity))
    · have : T = ∑ q, (δ * v q) • skew_adjoint_of_hermitian_contraction ℝ (φ q) := Matrix.ext fun a b => (congrFun h (a, b)).symm.trans (by
        simp only [m1, hP, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, of_apply, elliptic_quotient_parameter, smul_eq_mul, mul_right_comm])
      simp only [this, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, b _ (e1 _)]
    · rw [m1, smul_mulVec, mulVec_smul, smul_inv_smul₀ d1]
      have := k φ₀ a
      rw [← mul_106, ← vecMul_vecMul, vecMul_transpose] at this
      exact vecMul_injective_of_isUnit coordinate_field_condition_reindex.isUnit this
  choose! f f1 f2 map_ring_bifiltration_exp_mul_exp using this
  refine growth_bounds_of_inj_on (iterate_growth_pi fun _ => iterate_growth_pi fun _ => ⟨Finset.Icc (-X : ℤ) X, by rw [Int.card_Icc]; omega, fun _ => id⟩) f f1
    fun τ τ' a b e => (l1 g).2.1 a.1.1 b.1.1 ?_
  obtain ⟨φ, w, u, k⟩ := map_ring_bifiltration_exp_mul_exp τ a
  exact u.mul_right_cancel ((f2 τ a φ w k).symm.trans (f2 τ' b φ w (e ▸ k)))
end finite_scale_index.ClosedProjectiveEmbedding
end
end
section

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ClosedProjectiveEmbedding
open Matrix Complex SiegelGeometry SiegelGeometry.finite_place_chordal_distance_properties IntermediateField
variable {g : ℕ}
open SiegelGeometry.finite_place_chordal_distance_properties.T in
theorem finite_coordinate_range_bound (h2 : nondegenerate_matrix_conditions) (d1 : integral_extension_condition_3) (f1 : MatrixSubmoduleGeometry.constraint_indicator_product) {M : ℕ} {c : ℝ} {𝒯 : _} (b : Base g M c 𝒯) (hM : 0 < M) (m₀ : M ≤ R₀)
    (io : Fintype.card (power_series_order_ideal g) ≤ R₀) : bounded_range_condition 9 R₀ (PolynomialMethods.FiniteCoordinates.level_absolute_value g M) := by
  classical
  have arithmetic_polynomial_condition_5 : 0 < 8 * M ^ 2 := by positivity
  let F := (Finset.univ : Finset (FiniteRelationWitnesses g M → FiniteRelationWitnesses g M)) ×ˢ
    Fintype.piFinset fun _ : FiniteRelationWitnesses g M => Polynomial.nthRootsFinset (8 * M ^ 2) (1 : ℂ)
  refine ⟨F.card, by
    simp only [F, Finset.card_product, Finset.card_univ, Fintype.card_piFinset, Finset.prod_const, Fintype.card_fun,
      Fintype.card_fin, (exponential_is_primitive_root hM).card_nthRootsFinset]
    exact (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | with_reducible (first | apply PolynomialMethods.NumberFieldPolynomials_5.ad B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero B₀ | apply PolynomialMethods.FiniteCoordinates.bounded_comparison_of_total_degree) | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B₀ (by decide)), fun τ k S hk hζ H => ?_⟩
  obtain ⟨_, _, -, m, -⟩ := H (RingEquiv.refl ℂ) fun _ _ => rfl
  obtain ⟨k₁, a1, a2, a3, le_one_sub_inv_mul⟩ := f1 k (FiniteRelationWitnesses g M × FiniteRelationWitnesses g M) (fun p => tangent_minor_cross_identity M p.1 τ p.2) ((F ×ˢ S).image
    fun w p => w.1.2 p.2 * number_field_evaluation_estimate M w.2 (w.1.1 p.2) / (w.1.2 p.1 * number_field_evaluation_estimate M w.2 (w.1.1 p.1))) fun σ hσ => by
      obtain ⟨τ', u, γ, m, hS⟩ := H σ hσ
      obtain ⟨κ, h_ne_zero_319, v⟩ := m.val
      obtain ⟨π, ζ, map_zeta_ratio_inv_action, -, determinant_product_equations_of_fintype⟩ := b.mono γ
      obtain ⟨s, s1, s2⟩ := determinant_product_equations_of_fintype τ' m.tgt
      have s0 : s ≠ 0 := fun h => (((h2 g).2.1 γ).2 τ' m.tgt).1 (pow_eq_zero_iff arithmetic_polynomial_condition_5.ne' |>.1 (by
        rw [← s1, h, zero_pow (by positivity)]))
      choose f ξ x1 deformed_anticommutator using fun c : FiniteRelationWitnesses g M => shift d1 hM m.tgt (u (2 * M ^ 2) *ᵥ fun i => (c i : ℕ))
      have k : ∀ c, σ (number_field_evaluation_estimate M τ c) = κ / s * (ξ c / ζ (f c) * number_field_evaluation_estimate M (SiegelGeometry.arithmeticAction_1 γ.1 τ') (π (f c))) := fun c => by
        have := v M _ (by positivity) dvd_rfl fun i => (c i : ℕ)
        have z0 : ζ (f c) ≠ 0 := fun h => by simpa [h, hM.ne'] using map_zeta_ratio_inv_action (f c)
        rw [deformed_anticommutator] at this
        rw [s2, show σ (number_field_evaluation_estimate M τ c) = _ from this]
        field_simp
      refine Finset.mem_image.2 ⟨((fun c => π (f c), fun c => ξ c / ζ (f c)), SiegelGeometry.arithmeticAction_1 γ.1 τ'),
        Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Fintype.mem_piFinset.2 fun c =>
          (Polynomial.mem_nthRootsFinset arithmetic_polynomial_condition_5 _).2 (by rw [div_pow, x1, map_zeta_ratio_inv_action, div_one])⟩, hS⟩,
        funext fun p => ?_⟩
      rw [tangent_minor_cross_identity, map_div₀, k, k, mul_div_mul_left _ _ (div_ne_zero h_ne_zero_319 s0)]
  exact ⟨k₁, a2, ⟨m.src, a1, a2 hζ, fun c₀ c => le_one_sub_inv_mul (c₀, c)⟩, a3.trans (Nat.mul_le_mul_left _
    (Finset.card_image_le.trans (Finset.card_product _ _).le))⟩
end finite_scale_index.ClosedProjectiveEmbedding
end
end
section

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ClosedProjectiveEmbedding
open Matrix Complex SiegelGeometry SiegelGeometry.finite_place_chordal_distance_properties IntermediateField
variable {g : ℕ}
theorem finite_coordinates_bounded_range (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (pulled_back_operator_condition : integral_extension_condition_3) (c2 : MatrixSubmoduleGeometry.automorphic_period_and_dual_lattice_laws) (f1 : MatrixSubmoduleGeometry.constraint_indicator_product) {g : ℕ} (z₀ : PolynomialMethods.FiniteCoordinates.Adj_101 g R₀) : bounded_range_condition 10 R₀ (PolynomialMethods.FiniteCoordinates.absolute_value_field g) := by
  obtain ⟨M, m₀, hM, d, ⟨_, 𝒯, b⟩, a1, -⟩ := z₀.norm_kronecker_eq_mul
  have d3 : 3 ∣ M := dvd_trans ⟨4, rfl⟩ d
  have lift_compatibility_of_intertwining := generated_algebra_of_coordinate_lift exists_square_decomposition_of_quartic (number_field_prime_condition_16.ring_property_of_nondegenerate l1 exists_square_decomposition_of_quartic) pulled_back_operator_condition c2 hM (dvd_trans ⟨3, rfl⟩ d) b a1
  obtain ⟨C, valuation_det_le_of_span, integral_base_of_positive_level⟩ := finite_coordinate_range_bound B₀ exists_square_decomposition_of_quartic pulled_back_operator_condition f1 b hM m₀ z₀.io
  have sum_imaginary_smul_eq : IsIntegral ℚ _ := ((exponential_is_primitive_root hM).isIntegral (by positivity)).tower_top
  have := adjoin.finiteDimensional sum_imaginary_smul_eq
  refine ⟨Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C, PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B₀ ((PolynomialMethods.FiniteCoordinates.exists_fraction_of_adjoin_eq (exponential_is_primitive_root hM) (by positivity)).trans (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | with_reducible (first | apply PolynomialMethods.NumberFieldPolynomials_5.ad B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero B₀ | apply PolynomialMethods.FiniteCoordinates.bounded_comparison_of_total_degree) | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B₀ (by decide))) valuation_det_le_of_span,
    fun k τ S f h => ?_⟩
  obtain ⟨k₁, a, b, c⟩ := integral_base_of_positive_level τ (ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k) S inferInstance (le_sup_left (b := k) (mem_adjoin_simple_self _ _))
    fun σ s => h σ fun a m => s a (le_sup_right (b := k) m)
  refine ⟨k₁, le_sup_right.trans a, b.2.1, c.trans ?_, fun σ s => ?_⟩
  · exact (Nat.mul_le_mul_right _ (finrank_sup_le _ k)).trans (le_of_eq (by ring))
  · obtain ⟨v, x, y⟩ := lift_compatibility_of_intertwining τ k₁ σ b s
    exact ⟨v, x, congruent_iff_reduction_eq_1.2 ((congruent_iff_reduction_eq_1.1 (x.cyclotomic_exponents_compatible 3 M hM d3)).trans (congruent_iff_reduction_eq_1.1 (congruent_of_dvd d3 y)))⟩
end finite_scale_index.ClosedProjectiveEmbedding
end
end
section

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ClosedProjectiveEmbedding
open Matrix Complex SiegelGeometry SiegelGeometry.number_field_prime_condition_16 IntermediateField
open SiegelGeometry.finite_place_chordal_distance_properties (Equ_100 GeneratedFunctionAlgebra multivariate_polynomial_condition_29 polynomial_backward_orbit_and exponential_is_primitive_root)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem period_invariance_over_finite_extension {g M : ℕ} (hM : 0 < M) (m₀ : M ≤ R₀) (integral_base_of_positive_level : bounded_range_condition 9 R₀ (PolynomialMethods.FiniteCoordinates.level_absolute_value g M)) : bounded_range_condition 10 R₀ fun C => ∀ (k : Equ_100) (τ : WittCoordinateLift g),
    FiniteDimensional ℚ k → (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → galois_coordinate_compatibility σ τ) →
      ∃ k₁, GeneratedFunctionAlgebra M k₁ τ ∧ Module.finrank ℚ k₁ ≤ C * Module.finrank ℚ k := by
  obtain ⟨C, valuation_det_le_of_span, integral_base_of_positive_level⟩ := integral_base_of_positive_level
  have sum_imaginary_smul_eq : IsIntegral ℚ _ := ((exponential_is_primitive_root hM).isIntegral (by positivity)).tower_top
  have := adjoin.finiteDimensional sum_imaginary_smul_eq
  refine ⟨Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C, PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B₀ ((PolynomialMethods.FiniteCoordinates.exists_fraction_of_adjoin_eq (exponential_is_primitive_root hM) (by positivity)).trans (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | with_reducible (first | apply PolynomialMethods.NumberFieldPolynomials_5.ad B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero B₀ | apply PolynomialMethods.FiniteCoordinates.bounded_comparison_of_total_degree) | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B₀ (by decide))) valuation_det_le_of_span,
    fun k τ f h => ?_⟩
  obtain ⟨k₁, -, a, b⟩ := integral_base_of_positive_level τ (ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k) {τ} inferInstance (le_sup_left (b := k) (mem_adjoin_simple_self _ _))
    fun σ s => by
      obtain ⟨τ', u, γ, x, y⟩ := h σ fun a m => s a (le_sup_right (b := k) m)
      exact ⟨τ', u, γ, x, Finset.mem_singleton.2 y⟩
  refine ⟨k₁, a, b.trans ?_⟩
  rw [Finset.card_singleton, mul_one, mul_right_comm]
  exact Nat.mul_le_mul_right _ (finrank_sup_le _ _)
end finite_scale_index.ClosedProjectiveEmbedding
end
end
section

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ClosedProjectiveEmbedding
open Matrix Complex SiegelGeometry SiegelGeometry.number_field_prime_condition_16 IntermediateField
open SiegelGeometry.finite_place_chordal_distance_properties (Equ_100 GeneratedFunctionAlgebra multivariate_polynomial_condition_29 polynomial_backward_orbit_and exponential_is_primitive_root)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem polynomial_matrix_expression_bound (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (exists_affine_fourth_power_repr : exponential_coordinate_list) (polynomial_continuity_2 : polynomial_continuity_condition_17) (lie_normalizer_reduction_1 : lie_normalizer_reduction_2) (polynomial_matrix_data_5 : small_range_lie_subspace_laws) (pulled_back_operator_condition : finite_place_chordal_distance_properties.integral_extension_condition_3) (f1 : MatrixSubmoduleGeometry.constraint_indicator_product) {g : ℕ} (z₀ : PolynomialMethods.FiniteCoordinates.Adj_101 g R₀) :
    bounded_range_condition 25 R₀ (PolynomialMethods.FiniteCoordinates.field_height g) := by
  obtain ⟨M, m₀, hM, -, ⟨_, 𝒯, map_polynomial_family_comp⟩, -, a, a₀, b, b₀, valuation_det_le_of_span⟩ := z₀.norm_kronecker_eq_mul
  obtain ⟨C, c₀, dg⟩ := period_invariance_over_finite_extension B₀ hM m₀ (finite_coordinate_range_bound B₀ exists_square_decomposition_of_quartic pulled_back_operator_condition f1 map_polynomial_family_comp hM m₀ z₀.io)
  obtain ⟨e, e₀, eval_eq_zero_of_mapped_theta_vanishing⟩ := z₀.eval_eq_zero_of_mapped_theta_vanishing
  obtain ⟨c, hc, c₁⟩ : ∃ c, (∀ x : ℕ, ((a * (C * x) ^ b + 2) ^ e + 2) ^ e ≤ (x + 2) ^ c) ∧ c ≤ PolynomialMethods.A 25 R₀ :=
    ⟨_, fun x => pow_le_pow_mul_of_le_pow (add_le_pow_add_succ (pow_le_pow_mul_of_le_pow (add_le_pow_add_succ (mul_le_pow_add_of_le_pow_3 (centralizer_commute_image a) (pow_le_pow_mul_of_le_pow (mul_le_pow_add_of_le_pow_3 (centralizer_commute_image C) coordinate_field_condition_var) b)) (centralizer_commute_image 2)) e) (centralizer_commute_image 2)) e, (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | with_reducible (first | apply PolynomialMethods.NumberFieldPolynomials_5.ad B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero B₀ | apply PolynomialMethods.FiniteCoordinates.bounded_comparison_of_total_degree) | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B₀ (by decide))⟩
  refine ⟨c, c₁, fun k τ 𝔩 f s t m => ?_⟩
  obtain ⟨k₁, i, d⟩ := dg k τ f s
  obtain ⟨𝔥, N, h1, h2, h3, h4⟩ := valuation_det_le_of_span _ τ i.1 (ideal_degree_of_generated_algebra i)
  obtain ⟨m1, dot_product_singleton_words⟩ := (exists_affine_fourth_power_repr g).2.2.2.2 τ i.1
  have n1 := ((polynomial_matrix_data_5 g τ).2.1 _ h1).1
  have power_growth_estimate_of_le_pow := ((polynomial_matrix_data_5 g τ).2.1 _ m1).1
  have mono : ∀ {x y : Lie g}, x ≤ y → analytic_sequence_of_auxiliary_hypotheses x τ ⊆ analytic_sequence_of_auxiliary_hypotheses y τ := fun l _ p =>
    ⟨p.1, Submodule.span_mono (Set.image_mono l) p.2⟩
  have w : analytic_sequence_of_auxiliary_hypotheses (SiegelGeometry.subobject_of_weighted_submodule τ) τ = analytic_sequence_of_auxiliary_hypotheses 𝔥 τ := ((((polynomial_continuity_2 g _ τ power_growth_estimate_of_le_pow).2.2.2.1 _ n1).2 (mono (dot_product_singleton_words _ h1.2.2))).2 h2.le)
  obtain ⟨h_arg_5483, def_101, ist_100, matrix_criterion_of_valuation_reduction, parameter_product_le_1⟩ := (lie_normalizer_reduction_1 g 𝔥 τ).1 n1
  obtain ⟨-, p1, p2⟩ := (lie_normalizer_reduction_1 g h_arg_5483 τ).2 ist_100
  obtain ⟨-, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := (lie_normalizer_reduction_1 g 𝔩 τ).2 t
  obtain ⟨N₁, r1, r2⟩ := eval_eq_zero_of_mapped_theta_vanishing 𝔥 h_arg_5483 τ N n1 ist_100.1 def_101 parameter_product_le_1 p1 h3
  obtain ⟨N₂, add_le_mul_add_div, mul_pow_add_sq_le⟩ := eval_eq_zero_of_mapped_theta_vanishing h_arg_5483 𝔩 τ N₁ ist_100.1 t.1 (definable_formula_exists_arrays _ τ ist_100.1 (by rw [matrix_criterion_of_valuation_reduction, ← w]; exact mono m))
    ((p2 _ τ power_growth_estimate_of_le_pow (by rw [matrix_criterion_of_valuation_reduction, w])).trans (dot_product_singleton_words _ (((exists_affine_fourth_power_repr g).2.2.1 𝔩 _).2 t.1.2.2))) bracket_quadratic_form_le r2
  refine ⟨N₂, add_le_mul_add_div.trans (le_trans ?_ (hc _)), mul_pow_add_sq_le⟩
  gcongr
  refine r1.trans ?_
  gcongr
  refine h4.trans ?_
  gcongr
end finite_scale_index.ClosedProjectiveEmbedding
end
end
section

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ClosedProjectiveEmbedding
open Matrix Complex SiegelGeometry SiegelGeometry.number_field_prime_condition_16
open SiegelGeometry.finite_place_chordal_distance_properties (Equ_100 multivariate_polynomial_condition_29 integral_extension_condition_3 eq_zero_of_residue_pairings polynomial_backward_orbit_and)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} (k : Equ_100) (τ : WittCoordinateLift g) {N N' : ℕ}
variable {k τ}
theorem differential_matrix_extension_bound (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (exists_affine_fourth_power_repr : exponential_coordinate_list) (count_le_succ_height_mul_pi : lie_trace_nondegeneracy) (polynomial_continuity_2 : polynomial_continuity_condition_17) (lie_normalizer_reduction_1 : lie_normalizer_reduction_2) (polynomial_matrix_data_5 : small_range_lie_subspace_laws) (lie_compatible_arithmetic_action : continuous_polynomial_condition_36) (a1 : unlikely_intersection_height_bound_2) (pulled_back_operator_condition : integral_extension_condition_3)
    (c2 : MatrixSubmoduleGeometry.automorphic_period_and_dual_lattice_laws) (f1 : MatrixSubmoduleGeometry.constraint_indicator_product) {g : ℕ} (z₀ : PolynomialMethods.FiniteCoordinates.Adj_101 g R₀) (z₁ : PolynomialMethods.FiniteCoordinates.Adj_101 (BoundedCentralizerWitness g) R₀) : bounded_range_condition 30 R₀ (PolynomialMethods.FiniteCoordinates.embedding_bound_1 g) := by
  obtain ⟨c, c₀, d1⟩ := polynomial_matrix_expression_bound B₀ exists_square_decomposition_of_quartic exists_affine_fourth_power_repr polynomial_continuity_2 lie_normalizer_reduction_1 polynomial_matrix_data_5 pulled_back_operator_condition f1 z₀
  obtain ⟨e, e₀, d2⟩ := polynomial_matrix_expression_bound B₀ exists_square_decomposition_of_quartic exists_affine_fourth_power_repr polynomial_continuity_2 lie_normalizer_reduction_1 polynomial_matrix_data_5 pulled_back_operator_condition f1 z₁
  obtain ⟨C, C₀, d3⟩ := finite_coordinates_bounded_range B₀ l1 exists_square_decomposition_of_quartic pulled_back_operator_condition c2 f1 z₀
  obtain ⟨c', hc, c₁⟩ : ∃ c, (∀ x : ℕ, (C * x + 2) ^ e ≤ (x + 2) ^ c) ∧ c ≤ PolynomialMethods.A 29 R₀ :=
    ⟨_, fun x => pow_le_pow_mul_of_le_pow (add_le_pow_add_succ (mul_le_pow_add_of_le_pow_3 (centralizer_commute_image C) coordinate_field_condition_var) (centralizer_commute_image 2)) e, (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | with_reducible (first | apply PolynomialMethods.NumberFieldPolynomials_5.ad B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero B₀ | apply PolynomialMethods.FiniteCoordinates.bounded_comparison_of_total_degree) | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B₀ (by decide))⟩
  refine ⟨c' + c, (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | with_reducible (first | apply PolynomialMethods.NumberFieldPolynomials_5.ad B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero B₀ | apply PolynomialMethods.FiniteCoordinates.bounded_comparison_of_total_degree) | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B₀ (by decide)), fun k τ 𝔩 ⟨f, o⟩ t m => ?_⟩
  have sf : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → galois_coordinate_compatibility σ τ := fun σ s => by
    obtain ⟨v, wed_100⟩ := o σ s
    exact ⟨τ, v, 1, wed_100, by rw [(exists_square_decomposition_of_quartic g).1, show exists_derivation_over_algebraic_extension (1 : GermExpressionBound g).1 = 1 from matrix_transfer_one, ((exists_square_decomposition_of_quartic g).2.2.1 τ).1]⟩
  obtain ⟨n, n1, n0, power_growth_estimate_of_le_pow⟩ := d1 k τ 𝔩 f sf t m
  obtain ⟨k', shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, o'⟩ := d3 k τ {τ} f fun σ s => by simpa only [Finset.mem_singleton, galois_coordinate_compatibility] using sf σ s
  rw [Finset.card_singleton, mul_one] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  obtain ⟨b, exi_122, evr_100, blm_100⟩ : ∃ b, 0 < b ∧ b ≤ (Module.finrank ℚ k + 2) ^ c' ∧
      ∀ N, 0 < N → ∀ A, exists_derivation_over_algebraic_extension A ∈ 𝔩 → b • A ∈ compatible_derivation k τ N := by
    by_contra! hn
    choose! F fixed_subfield A hA hF using hn
    have p : 0 < ∏ b ∈ Finset.Icc 1 ((Module.finrank ℚ k + 2) ^ c'), F b :=
      Finset.prod_pos fun b h => fixed_subfield b (Finset.mem_Icc.1 h).1 (Finset.mem_Icc.1 h).2
    obtain ⟨b, exi_122, evr_100, blm_100⟩ := con_101 l1 exists_square_decomposition_of_quartic exists_affine_fourth_power_repr count_le_succ_height_mul_pi lie_compatible_arithmetic_action a1 shifted_commutator_sandwich_eq_zero (fun τ 𝔩 => d2 k' τ 𝔩 mul_106) o' t m p
    replace evr_100 := evr_100.trans ((Nat.pow_le_pow_left (Nat.add_le_add_right ad_mul_vec_eq_inclusion_mul_ad_mul_projection 2) e).trans (hc _))
    exact hF b exi_122 evr_100 (compatible_derivation_antitone_dvd p (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.2 ⟨exi_122, evr_100⟩)) (blm_100 _ (hA b exi_122 evr_100)))
  refine ⟨b * n, by rw [pow_add]; exact Nat.mul_le_mul evr_100 n1, ⟨by positivity, fun A => ?_⟩, fun A a N h0 =>
    exists_congruent_mem_add_closure l1 exists_square_decomposition_of_quartic t.1.1 ?_⟩
  · obtain ⟨B, p, q⟩ := power_growth_estimate_of_le_pow (b • A)
    refine ⟨B, p, fun Y y => ?_⟩
    rw [← q Y y, show exists_derivation_over_algebraic_extension (b • A) = _ from fibre_relations_nsmul b A, smul_smul, Nat.cast_mul, mul_comm (b : ℚ)]; rfl
  · rw [mul_comm, mul_smul]; exact nsmul_mem (blm_100 N h0 A a) _
end finite_scale_index.ClosedProjectiveEmbedding
end
end
section

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ClosedProjectiveEmbedding.SiegelFieldExtensions
open Matrix BinaryPolynomial_1 Filter Topology IntermediateField
open SiegelGeometry (upper_half_plane_relation WittCoordinateLift power_series_order_ideal complex_of_rooted_direction_system exists_derivation_over_algebraic_extension)
theorem approximation_range_bound (a3 : SiegelGeometry.elimination_zilber_pink_height_bound) (integral_base_of_positive_level : fib_100.multivariate_polynomial_condition_29) (weierstrass_invariants_and_torsion_mem : coefficient_family_field_extension_condition) (first_factor_relation_of_product : fib_100.polynomial_analyticity_condition_1) (sum_mul_vec_smul : prime_matrix_condition_26) (S : DerivationEmbeddingInvariance) (D : IsHypersurfacePresentation) {g : ℕ} (z₀ : PolynomialMethods.FiniteCoordinates.Adj_101 g R₀) :
    bounded_range_condition 9 R₀ (PolynomialMethods.FiniteCoordinates.intertwiner_condition S D g) := by
  obtain ⟨M, m₀, hM, d₀, -, a1, -⟩ := z₀.norm_kronecker_eq_mul
  obtain ⟨ζ, ⟨sum_imaginary_smul_eq, mk⟩, z₁⟩ : ∃ ζ, PolynomialMethods.FiniteCoordinates.comparison_field g ζ ∧ Module.finrank ℚ ℚ⟮ζ⟯ ≤ 2 * M ^ 2 := ⟨_, coordinate_absolute_value_bound hM (dvd_trans ⟨4, rfl⟩ d₀) a1,
    PolynomialMethods.FiniteCoordinates.exists_fraction_of_adjoin_eq (by exact_mod_cast SiegelGeometry.finite_place_chordal_distance_properties.ex_one_div_is_primitive_root (n := 2 * M ^ 2) (by positivity)) (by positivity)⟩
  obtain ⟨_, sum_mul_vec_smul⟩ := sum_mul_vec_smul D g
  have := adjoin.finiteDimensional sum_imaginary_smul_eq
  refine ⟨Module.finrank ℚ ℚ⟮ζ⟯, z₁.trans (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | with_reducible (first | apply PolynomialMethods.NumberFieldPolynomials_5.ad B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero B₀ | apply PolynomialMethods.FiniteCoordinates.bounded_comparison_of_total_degree) | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B₀ (by decide)), fun y U ρ τ i un k hk => ?_⟩
  have := hk.2.1
  refine ⟨ℚ⟮ζ⟯ ⊔ k, le_sup_right, inferInstance, finrank_sup_le _ k, fun σ s => ?_⟩
  obtain ⟨u, mu⟩ := (integral_base_of_positive_level D _ k y hk).2.1 σ fun a m => s a (le_sup_right (b := k) m)
  obtain ⟨τ', v, mv, curve_point_vanishing_of_fiber_hypotheses⟩ := mk σ (s _ (le_sup_left (b := k) (mem_adjoin_simple_self _ _))) τ un.re.2.1
  obtain ⟨U', ρ', re, coeff_add_2, d, p, H⟩ := weierstrass_invariants_and_torsion_mem S D g U ρ σ y y u τ τ' v un.re mu mv curve_point_vanishing_of_fiber_hypotheses
  obtain ⟨u', mu', valuation_int_eq_one_of_not_dvd_1⟩ := (S.C D).inv _ _ _ _ mu
  obtain ⟨⟨v', h_mem_2556, exists_uniform_adjoint_residual_bound⟩, en⟩ := a3 g σ τ τ' v mv
  choose V half_support_integral paired_coordinate_map_2 _ using fun (l : ℕ) (_ : Fact l.Prime) => compatible_inverse_system l mv.cyclotomic_exponents_compatible h_mem_2556.cyclotomic_exponents_compatible exists_uniform_adjoint_residual_bound
  choose w tez_100 twm_100 analytic_tensor_entry using fun (l : ℕ) (_ : Fact l.Prime) =>
    compatible_inverse_system l ((S.C D).wf _ _ _ _ mu).2.2.2.1 ((S.C D).wf _ _ _ _ mu').2.2.2.1 valuation_int_eq_one_of_not_dvd_1
  have c1 := first_factor_relation_of_product _ _ _ _ _ _ mu un.re.1
  have c2 := first_factor_relation_of_product _ _ _ _ _ _ mu' un.re.1
  have f := Nat.fact_prime_two
  have le : U ≤ U' := fun x m => mem_subspace_of_mem_extended_span (K := ℚ_[2]) (by
    have := operator_relations_of_anticommutation (twm_100 2 f) coeff_add_2 _ (operator_relations_of_anticommutation (analytic_tensor_entry 2 f) c2 _ (Submodule.subset_span ⟨x, m, rfl⟩))
    rwa [mulVec_mulVec, Units.mul_inv, one_mulVec] at this)
  obtain ⟨γ, hγ⟩ := exists_intermediate_field_with_indep_generators (V 2 f)
  have k : ∀ b ∈ matrix_radius_condition U ρ i, (∀ l h, (V l h).1 * skew_adjoint_of_hermitian_contraction _ b = skew_adjoint_of_hermitian_contraction _ (γ.1 * b * γ⁻¹.1) * (V l h).1) ∧
      skew_adjoint_of_hermitian_contraction ℝ (γ.1 * b * γ⁻¹.1) * complex_of_rooted_direction_system τ' = complex_of_rooted_direction_system τ' * skew_adjoint_of_hermitian_contraction ℝ (γ.1 * b * γ⁻¹.1) := fun b m => by
    obtain ⟨b', shifted_commutator_sandwich_eq_zero, mul_106⟩ := en b ((sum_mul_vec_smul y U ρ τ i un).coordinate_transform b m).1.symm
    rw [hγ b b' (transcendence_basis_specialization_step (paired_coordinate_map_2 2 f) shifted_commutator_sandwich_eq_zero)]
    exact ⟨fun l h => transcendence_basis_specialization_step (paired_coordinate_map_2 l h) shifted_commutator_sandwich_eq_zero, mul_106.symm⟩
  refine ⟨⟨τ', ρ', γ, fun l h => V l h, fun l h => w l h, ⟨un.re.1, re.2.1, re.2.2.1.mono le,
    fun x m => ⟨(re.2.2.2.1 x (le m)).1, fun x' m' => (re.2.2.2.1 x (le m)).2 x' (le m')⟩,
    re.2.2.2.2.imp fun r h => ⟨h.1, fun x m => h.2 x (Submodule.span_mono (Set.image_mono le) m)⟩⟩,
    fun b m => ⟨(k b m).2, (hγ _ _ ?_).symm⟩, fun l h => ⟨half_support_integral l h, tez_100 l h⟩, fun l h b m => (k b m).1 l h,
    fun l h x m => ⟨⟨operator_relations_of_anticommutation (twm_100 l h) c1 x m, operator_relations_of_anticommutation (analytic_tensor_entry l h) c2 x m⟩, level_coordinate_comparison (twm_100 l h) (paired_coordinate_map_2 l h) coeff_add_2 p H x m⟩⟩, v, mv⟩
  have e : coefficient_bound_of_algebraic_independence (V 2 f)⁻¹.1 * coefficient_bound_of_algebraic_independence (V 2 f).1 = 1 := by rw [← total_degree_mul_le_of_add_le, Units.mul_inv, singleton_weight_matrix_equals_diagonal]
  rw [algebraic_independence_bound, algebraic_independence_bound, ← one_mul ((V 2 f).1 * _), ← one_mul (coefficient_bound_of_algebraic_independence _ * (V 2 f).1), ← e, mul_assoc, mul_assoc, ← mul_assoc (coefficient_bound_of_algebraic_independence (V 2 f).1),
    exists_common_valuation_denominator mv (paired_coordinate_map_2 2 f), ← mul_assoc (coefficient_bound_of_algebraic_independence (V 2 f).1), conjugation_intertwines_mul ((k b m).1 2 f) rfl rfl, mul_assoc]
end finite_scale_index.ClosedProjectiveEmbedding.SiegelFieldExtensions
end
end

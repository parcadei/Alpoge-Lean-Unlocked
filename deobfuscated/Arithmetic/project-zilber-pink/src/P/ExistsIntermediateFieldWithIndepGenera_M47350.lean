import P.EventuallyScaleEstimateOfLiftAndShadow_M32643
import P.IterateGrowthBounds_M05918
import P.NormalizedCoeffAutomorphism_M49642
import P.GermValueMul_M27053
import P.ExistsCommonPolynomialDenominator_M63649

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.T
open Matrix Complex SiegelGeometry
open SiegelGeometry.number_field_prime_condition_16 hiding com_124 bifiltration_and_deriv_compatibility_of_over prime_dvd_of_deriv_eq_zero_of_residue_eq_zero
open W (BoundedAlgebraicInteger bounded_complex_family)
open W.IntegralLinearIndependence
variable {g : ℕ} {τ : WittCoordinateLift g} {s : ℂ} {B : ℝ}

theorem polynomial_growth_and_local_extension (A : upper_half_plane_relation g ℤ) {K : ℤ} (hK : K ≠ 0) (h : Aᵀ * J (Fin g) ℤ * A = K • J (Fin g) ℤ) :
    ∃ γ : SiegelGeometry.GermExpressionBound g, (γ.1 * A).toBlocks₂₁ = 0 := by
  rw [← fromCols_toCols A] at h ⊢
  generalize A.toCols₁ = V at h ⊢
  generalize A.toCols₂ = W at h ⊢
  rw [transpose_fromCols, fromRows_mul, fromRows_mul_fromCols, show K • J (Fin g) ℤ = fromBlocks 0 (-K • 1) (K • 1) 0 by
    simp [J, fromBlocks_smul], fromBlocks_inj] at h
  obtain ⟨h1, h2, -⟩ := h
  have h3 : Vᵀ * J (Fin g) ℤ * (J (Fin g) ℤ * (Vᵀ * J (Fin g) ℤ)ᵀ) = 0 := by
    rw [transpose_mul, transpose_transpose, J_transpose, ← Matrix.mul_assoc (J _ _), Matrix.mul_neg, J_squared, neg_neg,
      Matrix.one_mul, h1]
  generalize Vᵀ * J (Fin g) ℤ = F at h1 h2 h3
  have hr : Module.finrank ℤ (LinearMap.range F.mulVecLin) = g := by
    refine le_antisymm (by simpa using (LinearMap.range F.mulVecLin).finrank_le) ?_
    have := LinearMap.finrank_le_finrank_of_injective (f := F.mulVecLin.rangeRestrict ∘ₗ W.mulVecLin) fun x y e => by
      have : F *ᵥ W *ᵥ x = F *ᵥ W *ᵥ y := congrArg Subtype.val e
      rw [mulVec_mulVec, mulVec_mulVec, h2, smul_mulVec, smul_mulVec, one_mulVec, one_mulVec] at this
      exact smul_right_injective _ (neg_ne_zero.2 hK) this
    simpa using this
  let d := Module.finBasisOfFinrankEq ℤ _ hr
  let c := d.equivFun.toLinearMap ∘ₗ F.mulVecLin.rangeRestrict
  have hc : Function.Surjective c := d.equivFun.surjective.comp F.mulVecLin.surjective_rangeRestrict
  have hC : ∀ x, LinearMap.toMatrix' c *ᵥ x = c x := fun x => by rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  have kill : ∀ U : Matrix (power_series_order_ideal g) (Fin g) ℤ, F * U = 0 → LinearMap.toMatrix' c * U = 0 := fun U hU => by
    ext i j
    have : F.mulVecLin.rangeRestrict (fun k => U k j) = 0 := Subtype.ext (funext fun l => congrFun (congrFun hU l) j)
    exact congrFun ((hC fun k => U k j).trans ((congrArg d.equivFun this).trans (map_zero _))) i
  choose f hf using fun j => hc (Pi.single j 1)
  have cf : LinearMap.toMatrix' c * (Matrix.of f)ᵀ = 1 := by
    ext i j
    change (LinearMap.toMatrix' c *ᵥ f j) i = _
    rw [hC, hf, one_apply, Pi.single_apply]
  generalize LinearMap.toMatrix' c = C at kill cf
  have tr : ∀ X Y : Matrix (Fin g) (power_series_order_ideal g) ℤ, X * J (Fin g) ℤ * Yᵀ = -(Y * J (Fin g) ℤ * Xᵀ)ᵀ := fun X Y => by
    rw [transpose_mul, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  have cc : C * J (Fin g) ℤ * Cᵀ = 0 := by
    rw [Matrix.mul_assoc, kill]
    rw [← Matrix.mul_assoc, tr, Matrix.mul_assoc, kill _ h3, transpose_zero, neg_zero]
  obtain ⟨X, hX⟩ : ∃ X, C * J (Fin g) ℤ * Xᵀ = 1 := ⟨Matrix.of f * J (Fin g) ℤ, by
    rw [transpose_mul, J_transpose, ← Matrix.mul_assoc, Matrix.mul_assoc C, Matrix.mul_neg, J_squared, neg_neg, Matrix.mul_one, cf]⟩
  obtain ⟨T, hT⟩ : ∃ T : Matrix (Fin g) (Fin g) ℤ, X * J (Fin g) ℤ * Xᵀ = T - Tᵀ := by
    have hs := tr X X
    generalize X * J (Fin g) ℤ * Xᵀ = S at hs
    refine ⟨Matrix.of fun i j => if i < j then S i j else 0, ?_⟩
    ext i j
    have h1 : S i j = -S j i := congrFun (congrFun hs i) j
    simp only [Matrix.sub_apply, transpose_apply, of_apply]
    rcases lt_trichotomy i j with a | rfl | a
    · simp [a, a.not_gt]
    · simp; omega
    · simp [a, a.not_gt, h1]
  have c1 : C * J (Fin g) ℤ * (X - T * C)ᵀ = 1 := by
    rw [transpose_sub, Matrix.mul_sub, hX, transpose_mul, ← Matrix.mul_assoc, cc, Matrix.zero_mul, sub_zero]
  refine ⟨⟨fromRows (X - T * C) C, SymplecticGroup.mem_iff.2 ?_⟩, by
    rw [fromRows_mul_fromCols, toBlocks_fromBlocks₂₁, kill _ h1]⟩
  rw [transpose_fromRows, fromRows_mul, fromRows_mul_fromCols, c1, cc, tr _ C, c1, transpose_one, Matrix.sub_mul, Matrix.sub_mul,
    Matrix.mul_assoc T, Matrix.mul_assoc T, c1, transpose_sub, Matrix.mul_sub, hT, transpose_mul, ← Matrix.mul_assoc, tr X C, hX]
  simp [J]

theorem clear {a b : Type} {N : ℕ} {α : Matrix a b ℚ} (h : ∀ i j, (α i j).den ∣ N) :
    ∃ A : Matrix a b ℤ, A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • α := by
  choose m hm using h
  refine ⟨Matrix.of fun i j => (α i j).num * m i j, Matrix.ext fun i j => ?_⟩
  rw [Matrix.smul_apply, hm i j, map_apply, of_apply]
  push_cast
  rw [← Rat.mul_den_eq_num, smul_eq_mul]
  ring
theorem of_real_matrix_mul_1 {a b c : Type} [Fintype b] (A : Matrix a b ℚ) (C : Matrix b c ℚ) : com_124 (A * C) = com_124 A * com_124 C :=
  Matrix.map_mul (f := Rat.castHom ℂ)
theorem complexify_matrix_rat_smul_1 {a b : Type} (q : ℚ) (A : Matrix a b ℚ) : com_124 (q • A) = (q : ℂ) • com_124 A := by ext; simp [com_124]
theorem complexify_matrix_eq (A : upper_half_plane_relation g ℤ) : com_124 (exists_derivation_over_algebraic_extension A) = number_field_prime_condition_16.com_124 A := by ext; simp [com_124, exists_derivation_over_algebraic_extension, number_field_prime_condition_16.complexify_quadratic_matrix_apply]

theorem exists_intermediate_field_with_indep_generators {M N : ℕ} {c : ℝ} {𝒯 : _} (b : Base g M c 𝒯) (hM : 0 < M) (hN : 0 < N) (hτ : τ ∈ exi_130 g) (s0 : s ≠ 0) (h : box_parametrization_principle s B τ)
    {α : upper_half_plane_relation g ℚ} (hα : α ∈ symplecticGroup (Fin g) ℚ) (hd : ∀ i j, (α i j).den ∣ N) : ∃ s' ≠ 0, ∀ i,
      BoundedAlgebraicInteger (3 * g * N + 4 * g * (2 * N ^ 4 * M ^ 2 : ℕ) + 2 * B) (s' * Sum.elim (fun i => number_field_evaluation_estimate M (upper_half_plane_action α τ) i ^ 2)
        (fun i => ((com_124 α).toBlocks₂₁ * τ + (com_124 α).toBlocks₂₂).det * number_field_evaluation_estimate M τ i ^ 2) i) := by
  have n0 : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have n1 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨A, hA : exists_derivation_over_algebraic_extension A = _⟩ := clear hd
  have sp : ∀ (α : upper_half_plane_relation g ℚ) (A : upper_half_plane_relation g ℤ), α ∈ symplecticGroup (Fin g) ℚ → exists_derivation_over_algebraic_extension A = (N : ℚ) • α →
      Aᵀ * J (Fin g) ℤ * A = (N : ℤ) ^ 2 • J (Fin g) ℤ := fun α A hα hA => integral_matrix_transform_injective (by
    rw [germ_value_mul, germ_value_mul, matrix_extension_transpose, rational_matrix_int_smul, map_symplectic_form_rat_1, hA, transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
      SymplecticGroup.mem_iff'.1 hα, smul_smul, ← sq]; norm_cast)
  obtain ⟨γ, hγ⟩ := polynomial_growth_and_local_extension A (by positivity) (sp α A hα hA)
  obtain ⟨l1, exists_square_decomposition_of_quartic, -, exi_119⟩ := nondegenerate_matrix_conditions_hold g
  have hp := mul_mem (exists_square_decomposition_of_quartic γ).1 hα
  have hP : exists_derivation_over_algebraic_extension (γ.1 * A) = (N : ℚ) • (exists_derivation_over_algebraic_extension γ.1 * α) := by rw [germ_value_mul, hA, mul_smul_comm]
  have ha : α = exists_derivation_over_algebraic_extension γ⁻¹.1 * (exists_derivation_over_algebraic_extension γ.1 * α) := by
    rw [← mul_assoc, ← germ_value_mul, ← Submonoid.coe_mul, inv_mul_cancel]
    simp [exists_derivation_over_algebraic_extension]
  have hs := sp _ _ hp hP
  rw [← fromBlocks_toBlocks (γ.1 * A), hγ] at hP hs
  generalize (γ.1 * A).toBlocks₁₁ = a, (γ.1 * A).toBlocks₁₂ = b', (γ.1 * A).toBlocks₂₂ = d, exists_derivation_over_algebraic_extension γ.1 * α = p, γ⁻¹ = δ at hP hs hp ha
  have ad : aᵀ * d = (N : ℤ) ^ 2 • 1 := by
    have := congrArg toBlocks₁₂ hs
    simpa [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul] using this
  have add_lt_of_lt_1 : ((N : ℂ)⁻¹ • (number_field_prime_condition_16.com_124 a)ᵀ) * ((N : ℂ)⁻¹ • number_field_prime_condition_16.com_124 d) = 1 := by
    rw [smul_mul_smul_comm, ← complexify_transpose_1, ← map_mul, ad, number_field_prime_condition_16.complexify_matrix_rat_smul_1, map_one, smul_smul]
    convert one_smul ℂ _; push_cast; field_simp
  have mp : com_124 p = fromBlocks ((N : ℂ)⁻¹ • number_field_prime_condition_16.com_124 a) ((N : ℂ)⁻¹ • number_field_prime_condition_16.com_124 b') 0 ((N : ℂ)⁻¹ • number_field_prime_condition_16.com_124 d) := by
    have := congrArg com_124 hP
    rw [complexify_matrix_rat_smul_1, complexify_matrix_eq, Rat.cast_natCast, ← inv_smul_eq_iff₀ n1] at this
    rw [← this]
    ext (i | i) (j | j) <;> simp [number_field_prime_condition_16.complexify_quadratic_matrix_apply]
  have ap : upper_half_plane_action p τ = ((N : ℂ)⁻¹ • number_field_prime_condition_16.com_124 a * τ + (N : ℂ)⁻¹ • number_field_prime_condition_16.com_124 b') * ((N : ℂ)⁻¹ • (number_field_prime_condition_16.com_124 a)ᵀ) := by
    change ((com_124 p).toBlocks₁₁ * τ + (com_124 p).toBlocks₁₂) * ((com_124 p).toBlocks₂₁ * τ + (com_124 p).toBlocks₂₂)⁻¹ = _
    rw [mp, ← inv_eq_left_inv add_lt_of_lt_1]
    simp
  obtain ⟨p1, -, p2⟩ := (exi_119 p hp).2 τ hτ
  have exi_145 : (com_124 α).toBlocks₂₁ * τ + (com_124 α).toBlocks₂₂ = den δ.1 (upper_half_plane_action p τ) * ((N : ℂ)⁻¹ • number_field_prime_condition_16.com_124 d) := by
    rw [ha, of_real_matrix_mul_1, complexify_matrix_eq, ← fromBlocks_toBlocks (number_field_prime_condition_16.com_124 δ.1), mp, fromBlocks_multiply, ap, den, Matrix.add_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, add_lt_of_lt_1, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, Matrix.mul_zero, add_zero,
      Matrix.mul_one, Matrix.mul_add, Matrix.mul_assoc, add_assoc]
    rfl
  have t1 := exi_200 hτ h hN hM aᵀ d (b' * aᵀ) ad p1 (by
    rw [ap, map_mul, complexify_transpose_1, transpose_transpose, smul_mul_assoc, ← smul_add, smul_mul_smul_comm, Matrix.add_mul, sq, mul_inv])
  obtain ⟨π, ζ, map_zeta_ratio_inv_action, -, determinant_product_equations_of_fintype⟩ := b.mono δ
  obtain ⟨t, t2, matrix_submodule_bound_combined⟩ := determinant_product_equations_of_fintype _ p1
  have d0 := ((exists_square_decomposition_of_quartic δ).2 _ p1).1
  have local_pair_relation : 0 < 2 * N ^ 4 * M ^ 2 := by positivity
  rw [exi_145, ha, p2 _ (exists_square_decomposition_of_quartic δ).1, ← l1, det_mul, det_smul, Fintype.card_fin]
  generalize 2 * N ^ 4 * M ^ 2 = R, (den δ.1 (upper_half_plane_action p τ)).det = Δ at *
  have maximal_valuation_difference : (R : ℂ) ≠ 0 := by exact_mod_cast local_pair_relation.ne'
  refine ⟨(R ^ g * s) ^ 2 * N ^ g / Δ, by simp [maximal_valuation_difference, s0, n1, d0], ?_⟩
  rintro (i | i)
  · obtain ⟨i, rfl⟩ := π.surjective i
    convert mul (mul (bounded_algebraic_integer_pow N g) (scaled_correction_lift (z := t ^ 2 / Δ * ζ i ^ 2) (n := 8 * M ^ 2) (by positivity) ?_)) (pow (t1 i) 2) using 1
    · push_cast; ring
    · rw [Sum.elim_inl, matrix_submodule_bound_combined]; ring
    · rw [mul_pow, div_pow, ← t2, pow_right_comm (ζ i), map_zeta_ratio_inv_action, ← pow_mul, show 2 * (8 * M ^ 2) = 16 * M ^ 2 by ring, div_self, one_pow,
        one_mul]
      rw [t2]; exact pow_ne_zero _ d0
  · have exists_continuous_polynomial_divided_difference : |((d.det : ℤ) : ℝ)| ≤ Real.exp ((2 * g : ℕ) * N) := by
      have := congrArg det ad
      rw [det_mul, det_smul, det_one, mul_one, Fintype.card_fin, ← pow_mul] at this
      refine le_trans ?_ (exists_binomial_remainder N _)
      exact_mod_cast Int.le_of_dvd (by positivity) ((abs_dvd _ _).2 (Dvd.intro_left _ this))
    refine mono (x := _) (by
      convert mul (mul (bounded_algebraic_integer_pow R (2 * g)) (bounded_integer_of_abs_le _ exists_continuous_polynomial_divided_difference)) (pow (h fun j => ((i j : ℕ) : ℚ) / M) 2) using 1
      rw [Sum.elim_inr, show (number_field_prime_condition_16.com_124 d).det = d.det from ((Int.castRingHom ℂ).map_det d).symm, number_field_evaluation_estimate, inv_pow]
      field_simp
      ring) ?_
    push_cast
    nlinarith [show (0 : ℝ) ≤ g * N by positivity, show (0 : ℝ) ≤ g * R by positivity]

theorem exists_evaluation_ne_zero_1 {M : ℕ} {c : ℝ} {𝒯 : _} (b : Base g M c 𝒯) (hτ : τ ∈ exi_130 g) : ∃ i, number_field_evaluation_estimate M τ i ≠ 0 := by
  obtain ⟨T, hT, h⟩ := b.exists_bounded_eliminant_of_invariant_family τ hτ
  obtain ⟨i, hi⟩ := Finset.card_pos.1 ((b.card T hT).symm ▸ (by positivity : 0 < 4 ^ g))
  exact ⟨i, Finset.prod_ne_zero_iff.1 h i hi⟩

theorem exists_rational_intertwiner_of_weight_vanishing (base : SiegelGeometry.absolute_value_hypothesis) : polynomial_group_condition := fun g => by
  obtain ⟨M₀, m0, H⟩ := base g 1 one_pos
  refine ⟨M₀, m0, fun M hM hd => ⟨15 * g + 8 * g * M ^ 2 + 2 + 4, fun τ hτ B N hB hN ⟨_, s, s0, hs⟩ => ?_⟩⟩
  obtain ⟨⟨m, hm⟩, 𝒯, b⟩ := H M hM hd
  obtain ⟨m', h_arg_14064, b'⟩ := H (M * N) (by positivity) (hd.mul_right N)
  have a : box_parametrization_principle (2 ^ g * s) (6 * g + B) τ := by
    obtain rfl : M = 2 * (2 * m) := by omega
    exact all (finite_place_chordal_distance_properties.finite_bound_of_coefficient_norm coefficient_norm_estimate base (finite_place_chordal_distance_properties.is_term_conditional_prod coefficient_norm_estimate)) hτ (by omega) s0 hs
  have s1 : 2 ^ g * s ≠ 0 := by simp [s0]
  have deformed_anticommutator : 2 ≤ B + N + 2 := by have : (0 : ℝ) ≤ N := N.cast_nonneg; linarith
  have norm_sq_mul_pow_le_sum_of_squares : 3 * g * N + 4 * g * (2 * N ^ 4 * M ^ 2 : ℕ) + 2 * (6 * g + B) ≤ (B + N + 2) ^ (15 * g + 8 * g * M ^ 2 + 2 + 4) := by
    refine le_trans ?_ (map_pow_and_aeval_of_map_mul_right _ 4 deformed_anticommutator)
    have h1 := le_self_pow₀ (one_le_two.trans deformed_anticommutator) four_ne_zero
    have h2 := pow_le_pow_left₀ N.cast_nonneg (show (N : ℝ) ≤ B + N + 2 by linarith) 4
    have h3 : (0 : ℝ) ≤ N := N.cast_nonneg
    generalize (B + N + 2) ^ 4 = y at h1 h2
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ g * M ^ 2 by positivity),
      mul_le_mul_of_nonneg_left (show (N : ℝ) ≤ y by linarith) (show (0 : ℝ) ≤ g by positivity),
      mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ y by linarith) (show (0 : ℝ) ≤ g by positivity)]
  refine ⟨⟨Function.ne_iff.2 (exists_evaluation_ne_zero_1 b' hτ), _, s1, fun i => mono (a _) (le_trans ?_ norm_sq_mul_pow_le_sum_of_squares)⟩, fun α hα hn => ?_⟩
  · have : (0 : ℝ) ≤ 3 * g * N + 4 * g * (2 * N ^ 4 * M ^ 2 : ℕ) + (6 * g + B) := by positivity
    linarith
  · obtain ⟨s', h0, h1⟩ := exists_intermediate_field_with_indep_generators b hM hN hτ s1 a hα hn
    obtain ⟨i, hi⟩ := exists_evaluation_ne_zero_1 b (symplectic_action_mem_and_intertwine nondegenerate_matrix_conditions_hold hα hτ).1
    exact ⟨Function.ne_iff.2 ⟨.inl i, pow_ne_zero 2 hi⟩, s', h0, fun i => mono (h1 i) norm_sq_mul_pow_le_sum_of_squares⟩

theorem total_degree_rename_mul_var_le (base : SiegelGeometry.absolute_value_hypothesis) : field_polynomial_compatibility_1 := fun g => by
  obtain ⟨M₀, m0, H⟩ := base g 1 one_pos
  refine ⟨M₀, m0, fun M hM hd => ?_⟩
  obtain ⟨-, 𝒯, b⟩ := H M hM hd
  refine ⟨⟨8 * M ^ 2 * Fintype.card (Equiv.Perm (FiniteRelationWitnesses g M)), by have := Fintype.card_pos (α := Equiv.Perm (FiniteRelationWitnesses g M)); positivity,
    fun δ s τ hτ _ h => ?_⟩, fun δ h => Subgroup.subset_closure fun τ hτ => ?_⟩
  · obtain ⟨π, ζ, map_zeta_ratio_inv_action, -, determinant_product_equations_of_fintype⟩ := b.mono δ
    obtain ⟨t, t2, matrix_submodule_bound_combined⟩ := determinant_product_equations_of_fintype _ hτ
    obtain ⟨i, hi⟩ := exists_evaluation_ne_zero_1 b hτ
    have k : ∀ k : ℕ, (s ^ (8 * M ^ 2)) ^ k * number_field_evaluation_estimate M τ ((π ^ k : Equiv.Perm _) i) ^ (8 * M ^ 2) =
        (t ^ (8 * M ^ 2)) ^ k * number_field_evaluation_estimate M τ i ^ (8 * M ^ 2) := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        have := congrArg (· ^ (8 * M ^ 2)) (matrix_submodule_bound_combined ((π ^ k : Equiv.Perm _) i))
        simp only [h, Pi.smul_apply, smul_eq_mul, mul_pow, map_zeta_ratio_inv_action, mul_one] at this
        rw [pow_succ' π, Equiv.Perm.mul_apply, pow_succ, mul_assoc, this, mul_left_comm, ih, pow_succ' _ k, mul_assoc]
    have := k (Fintype.card (Equiv.Perm (FiniteRelationWitnesses g M)))
    rw [pow_card_eq_one, Equiv.Perm.one_apply, mul_left_inj' (pow_ne_zero _ hi)] at this
    rw [pow_mul', pow_mul, this, pow_mul _ (8 * M ^ 2), ← t2]
    ring
  · obtain ⟨κ, com_109, v⟩ := (galois_level_compatibility_refl coefficient_norm_estimate nondegenerate_matrix_conditions_hold δ hτ (eliminant_invariant_of_congruent coefficient_norm_estimate (Or.inl h))).val
    refine ⟨κ⁻¹, inv_ne_zero com_109, funext fun c => ?_⟩
    obtain ⟨n, hn⟩ := CompatibleRealComplexCoordinates.exists_mul_vec_eq_add_of_congruent h (CompatibleRealComplexCoordinates.pre_100 c)
    have := v M _ (by positivity) dvd_rfl (CompatibleRealComplexCoordinates.pre_100 c)
    rw [hn, show ((2 * M ^ 2 : ℕ) : ℤ) • n = ((2 * M : ℕ) : ℤ) • (M : ℤ) • n by rw [smul_smul]; congr 1; push_cast; ring,
      CompatibleRealComplexCoordinates.rational_intertwiner_translate _ _ _ hM, ← CompatibleRealComplexCoordinates.theta_value_eq_scaled_eval, ← CompatibleRealComplexCoordinates.theta_value_eq_scaled_eval, weighted_degree_sequence_condition.map_aeval_eq_zero_of_ker_le, smul_dotProduct, smul_eq_mul, Int.cast_mul, Int.cast_natCast,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hM.ne'), quadratic_exp_invariant_int_shift, one_mul, RingEquiv.refl_apply] at this
    rw [Pi.smul_apply, this, smul_eq_mul, inv_mul_cancel_left₀ com_109]

end finite_scale_index.polynomial_differentiation_condition_1.T

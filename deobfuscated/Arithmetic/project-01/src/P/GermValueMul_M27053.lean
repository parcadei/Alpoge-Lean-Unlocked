import P.WittFiltrationFinsetProd_M34149
import P.ExistsBoundedEliminantOfInvariantFamil_M35441
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.number_field_prime_condition_16
open Matrix Complex
variable {g : ℕ}

theorem transform_div_nat (τ : WittCoordinateLift g) (m : power_series_order_ideal g → ℤ) (N : ℕ) : (exists_rational_intertwiner_of_weight_vanishing τ fun i => (m i : ℚ) / N) = period_point_functional τ ((N : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m) := by
  rw [theta_translate_eq_exp_mul]; congr 1; ext i; simp [int_family_apply, div_eq_inv_mul]
theorem galois_level_compatibility_iff {σ : ℂ ≃+* ℂ} {τ τ' : WittCoordinateLift g} {u : ℕ → upper_half_plane_relation g ℤ} :
    GaloisLevelCompatibility σ τ τ' u ↔ τ ∈ exi_130 g ∧ τ' ∈ exi_130 g ∧ ThetaConjugacySystem (J (Fin g) ℤ) σ (period_point_functional τ) (period_point_functional τ') u := by
  have h0 : ∀ {N N' : ℕ}, 0 < N' → 2 * N ^ 2 ∣ N' → (N : ℂ) ≠ 0 := fun a b => by
    have := Nat.pos_of_dvd_of_pos b a
    rw [Nat.cast_ne_zero]; rintro rfl; simp at this
  refine ⟨fun h => ⟨h.src, h.tgt, h.cyclotomic_exponents_compatible, h.mul, ?_⟩, fun ⟨a, b, h⟩ => ⟨a, b, h.cyclotomic_exponents_compatible, h.mul, ?_⟩⟩
  · obtain ⟨κ, hκ, wed_100⟩ := h.val
    refine ⟨κ, hκ, fun N N' a b y ⟨m, hm⟩ => ?_⟩
    have := wed_100 N N' a b m
    rwa [transform_div_nat, transform_div_nat, ← complexify_matrix_mul_vec_eq, ← mulVec_smul, hm, inv_smul_smul₀ (h0 a b)] at this
  · obtain ⟨κ, hκ, wed_100⟩ := h.val
    refine ⟨κ, hκ, fun N N' a b m => ?_⟩
    rw [transform_div_nat, transform_div_nat, ← complexify_matrix_mul_vec_eq, ← mulVec_smul]
    exact wed_100 N N' a b _ (by rw [smul_inv_smul₀ (h0 a b)]; exact integer_frequency_mem m)
theorem to_real_int_matrix (A : upper_half_plane_relation g ℤ) : toR (exists_derivation_over_algebraic_extension A) = bifiltration_and_deriv_compatibility_of_over A := by ext i j; simp [toR, exists_derivation_over_algebraic_extension, lift_integer_matrix_apply]
theorem to_real_rat_smul (c : ℚ) (A : upper_half_plane_relation g ℚ) : toR (c • A) = (c : ℝ) • toR A := by ext i j; simp [toR]
theorem germ_value_mul (A B : upper_half_plane_relation g ℤ) : exists_derivation_over_algebraic_extension (A * B) = exists_derivation_over_algebraic_extension A * exists_derivation_over_algebraic_extension B := by ext i j; simp [exists_derivation_over_algebraic_extension, mul_apply]
theorem rational_matrix_int_smul (c : ℤ) (A : upper_half_plane_relation g ℤ) : exists_derivation_over_algebraic_extension (c • A) = (c : ℚ) • exists_derivation_over_algebraic_extension A := by
  ext i j; rw [exists_derivation_over_algebraic_extension, exists_derivation_over_algebraic_extension, map_apply, Matrix.smul_apply, Matrix.smul_apply]; simp
theorem matrix_extension_transpose (A : upper_half_plane_relation g ℤ) : exists_derivation_over_algebraic_extension Aᵀ = (exists_derivation_over_algebraic_extension A)ᵀ := rfl
theorem map_symplectic_form_rat_1 : exists_derivation_over_algebraic_extension (J (Fin g) ℤ) = J (Fin g) ℚ := by
  ext (i | i) (j | j) <;> simp [J, exists_derivation_over_algebraic_extension, one_apply]
theorem integral_matrix_transform_injective {A B : upper_half_plane_relation g ℤ} (h : exists_derivation_over_algebraic_extension A = exists_derivation_over_algebraic_extension B) : A = B := by
  ext i j; exact Int.cast_injective (congrFun (congrFun h i) j : (A i j : ℚ) = B i j)
theorem exists_common_denominator_of_transcendental (α : upper_half_plane_relation g ℚ) : ∃ (D : ℕ) (A : upper_half_plane_relation g ℤ), 0 < D ∧ exists_derivation_over_algebraic_extension A = (D : ℚ) • α := by
  refine ⟨α.den, α.num, Nat.pos_of_ne_zero α.den_ne_zero, ?_⟩
  have h : (α.den : ℚ) ≠ 0 := by exact_mod_cast α.den_ne_zero
  exact (inv_smul_eq_iff₀ h).1 α.inv_denom_smul_num
theorem real_symplectic_det_is_unit {α : upper_half_plane_relation g ℚ} (h : α ∈ symplecticGroup (Fin g) ℚ) : IsUnit (toR α).det := by
  have := (SymplecticGroup.symplectic_det h).map (Rat.castHom ℝ)
  rwa [RingHom.map_det] at this
theorem symplectic_action_mem_and_intertwine (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) {α : upper_half_plane_relation g ℚ} (h : α ∈ symplecticGroup (Fin g) ℚ) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    upper_half_plane_action α τ ∈ exi_130 g ∧ toR α * complex_of_rooted_direction_system τ = complex_of_rooted_direction_system (upper_half_plane_action α τ) * toR α := by
  obtain ⟨a, b, -⟩ := ((exists_square_decomposition_of_quartic g).2.2.2 α h).2 τ hτ
  exact ⟨a, by rw [b, nonsing_inv_mul_cancel_right _ _ (real_symplectic_det_is_unit h)]⟩
theorem valuation_estimate_action (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    arithmeticAction_1 γ.1 τ ∈ exi_130 g ∧ bifiltration_and_deriv_compatibility_of_over γ.1 * complex_of_rooted_direction_system τ = complex_of_rooted_direction_system (arithmeticAction_1 γ.1 τ) * bifiltration_and_deriv_compatibility_of_over γ.1 := by
  rw [(exists_square_decomposition_of_quartic g).1, ← to_real_int_matrix]; exact symplectic_action_mem_and_intertwine exists_square_decomposition_of_quartic ((exists_square_decomposition_of_quartic g).2.1 γ).1 hτ
theorem quadratic_matrix_transformation (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) (hχ : ∀ m, exists_bounded_eliminant_of_invariant_family (γ.1 *ᵥ m) = exists_bounded_eliminant_of_invariant_family m) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y, period_point_functional τ y = κ * period_point_functional (arithmeticAction_1 γ.1 τ) (com_124 γ.1 *ᵥ y) :=
  exists_nonzero_theta_multiplier_1 (approximate_translations_of_small_range l1 hτ) (approximate_translations_of_small_range l1 (valuation_estimate_action exists_square_decomposition_of_quartic γ hτ).1) (SymplecticGroup.mem_iff'.1 γ.2) hχ (valuation_estimate_action exists_square_decomposition_of_quartic γ hτ).2
theorem eliminant_invariant_of_congruent (l1 : coefficientNorm_1) {γ : upper_half_plane_relation g ℤ} {N : ℕ} (h : congruent_at_prime (2 * N) γ 1 ∨ congruent_at_prime (2 * N) γ (-1)) (m : power_series_order_ideal g → ℤ) :
    exists_bounded_eliminant_of_invariant_family (γ *ᵥ m) = exists_bounded_eliminant_of_invariant_family m := by
  obtain ⟨τ, hτ⟩ := (l1 g).2.2.2
  have h2 : ConjugatePeriodLattice 2 γ 1 := by
    rcases h with h | h
    · exact ConjugatePeriodLattice.integral_condition_of_dvd h (Dvd.intro _ rfl)
    · intro i j
      have := dvd_sub (ConjugatePeriodLattice.integral_condition_of_dvd h (Dvd.intro N rfl) i j) (Dvd.intro ((1 : upper_half_plane_relation g ℤ) i j) rfl)
      have e : (γ - 1) i j = (γ - -1) i j - ((2 : ℕ) : ℤ) * (1 : upper_half_plane_relation g ℤ) i j := by simp; ring
      rwa [e]
  choose K hK using h2
  have : γ = 1 + (Matrix.of K + Matrix.of K) := by
    ext i j; have := hK i j; simp only [Matrix.sub_apply, Matrix.add_apply, of_apply] at this ⊢; push_cast at this; linarith
  rw [this, add_mulVec, add_mulVec, one_mulVec, (approximate_translations_of_small_range l1 hτ).character_add_double]
theorem galois_level_compatibility_refl (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) (hχ : ∀ m, exists_bounded_eliminant_of_invariant_family (γ.1 *ᵥ m) = exists_bounded_eliminant_of_invariant_family m) :
    GaloisLevelCompatibility (RingEquiv.refl ℂ) τ (arithmeticAction_1 γ.1 τ) fun _ => γ.1 :=
  galois_level_compatibility_iff.2 ⟨hτ, (valuation_estimate_action exists_square_decomposition_of_quartic γ hτ).1, theta_conjugacy_identity (SymplecticGroup.mem_iff'.1 γ.2) (quadratic_matrix_transformation l1 exists_square_decomposition_of_quartic γ hτ hχ)⟩

theorem ring_property_of_nondegenerate (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) : height_condition := fun _ =>
  ⟨fun _ _ _ _ _ _ _ h h' => galois_level_compatibility_iff.2 ⟨h.src, h'.tgt, (galois_level_compatibility_iff.1 h).2.2.trans (galois_level_compatibility_iff.1 h').2.2⟩,
    fun γ _ hτ h => galois_level_compatibility_refl l1 exists_square_decomposition_of_quartic γ hτ (eliminant_invariant_of_congruent l1 (N := 2) h)⟩
theorem group_condition_of_nondegenerate_matrix (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) : zilber_pink_height_condition_3 := by
  intro g σ τ τ' τ'' u u'' α hα h h'
  obtain ⟨D, A, hD, hA⟩ := exists_common_denominator_of_transcendental α
  have h0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  obtain ⟨B, evr_100, blm_100, def_100⟩ := addition_formula_derivatives (approximate_translations_of_small_range l1 h.src) (approximate_translations_of_small_range l1 h'.src) (approximate_translations_of_small_range l1 h.tgt) (approximate_translations_of_small_range l1 h'.tgt)
    (galois_level_compatibility_iff.1 h).2.2 (galois_level_compatibility_iff.1 h').2.2 (A := A) hD (integral_matrix_transform_injective (by
      rw [germ_value_mul, germ_value_mul, matrix_extension_transpose, rational_matrix_int_smul, map_symplectic_form_rat_1, hA, transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
        SymplecticGroup.mem_iff'.1 hα, smul_smul, ← sq]; norm_cast)) (by
      rw [← to_real_int_matrix, hA, to_real_rat_smul, smul_mul_assoc, mul_smul_comm, (symplectic_action_mem_and_intertwine exists_square_decomposition_of_quartic hα h.src).2])
  have hβ : (D : ℚ)⁻¹ • exists_derivation_over_algebraic_extension B ∈ symplecticGroup (Fin g) ℚ := by
    rw [SymplecticGroup.mem_iff', transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← map_symplectic_form_rat_1, ← matrix_extension_transpose,
      ← germ_value_mul, ← germ_value_mul, evr_100, rational_matrix_int_smul, smul_smul, smul_smul]
    convert one_smul ℚ _; push_cast; field_simp
  obtain ⟨c1, c2⟩ := symplectic_action_mem_and_intertwine exists_square_decomposition_of_quartic hβ h.tgt
  refine ⟨_, hβ, ⟨D, A, B, hD, hA, (smul_inv_smul₀ h0 _).symm, blm_100⟩, (l1 g).2.1 h'.tgt c1 ?_⟩
  refine ((isUnit_iff_isUnit_det _).2 (real_symplectic_det_is_unit hβ)).mul_right_cancel ?_
  rw [← c2, to_real_rat_smul, to_real_int_matrix, smul_mul_assoc, mul_smul_comm, def_100]
theorem differential_property_of_coeff_norm (l1 : coefficientNorm_1) : elimination_zilber_pink_height_bound := by
  intro g σ τ τ' u h
  refine ⟨?_, fun φ hφ => ?_⟩
  · obtain ⟨w, a, b⟩ := (galois_level_compatibility_iff.1 h).2.2.exi_104 (approximate_translations_of_small_range l1 h.tgt)
    exact ⟨w, galois_level_compatibility_iff.2 ⟨h.tgt, h.src, a⟩, fun N hN => conjugate_period_lattice_iff_local.2 (by simpa using (b N hN).1)⟩
  · obtain ⟨D, A, hD, hA⟩ := exists_common_denominator_of_transcendental φ
    obtain ⟨Δ, T, a, b, c⟩ := exists_conjugate_period_lattice_matrix (approximate_translations_of_small_range l1 h.src) (approximate_translations_of_small_range l1 h.tgt) (galois_level_compatibility_iff.1 h).2.2 (φ := A) (by
      rw [← to_real_int_matrix, hA, to_real_rat_smul, smul_mul_assoc, mul_smul_comm, hφ])
    have hp : 0 < Δ.natAbs ^ 2 * D := by positivity
    refine ⟨((Δ.natAbs ^ 2 * D : ℕ) : ℚ)⁻¹ • exists_derivation_over_algebraic_extension (Δ • T), ⟨_, Δ • Δ • A, Δ • T, hp, ?_,
      (smul_inv_smul₀ (by exact_mod_cast hp.ne') _).symm, fun N hN => conjugate_period_lattice_iff_local.2 ?_⟩, ?_⟩
    · rw [rational_matrix_int_smul, rational_matrix_int_smul, hA, smul_smul, smul_smul]
      congr 1; push_cast; rw [Nat.cast_natAbs, Int.cast_abs, sq_abs, sq]
    · rw [mul_smul_comm, smul_mul_assoc, lie_representation_zsmul, lie_representation_zsmul N Δ (T * _), conjugate_period_lattice_iff_local.1 (b N hN)]
    · rw [to_real_rat_smul, to_real_int_matrix, matrix_realization_zsmul]
      simp only [smul_mul_assoc, mul_smul_comm, c]

end SiegelGeometry.number_field_prime_condition_16

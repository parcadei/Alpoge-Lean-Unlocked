import P.IsHypersurfacePresentation_M18356
import P.ExistsBoundedReductionOfLocalBounds_M11447
import P.NormalizedCoeffAutomorphism_M49642
import P.ExPowSuccNeZero_M22192
set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.CompatibleRealComplexCoordinates
open Matrix Complex SiegelGeometry SiegelGeometry.number_field_prime_condition_16 SiegelGeometry.scaled_corrections_mem_valuation_subring is_admissible_matrix.galois_equivariant_correspondence_growth
open SiegelGeometry.weighted_degree_sequence_condition (IntegralLieBracketBasis map_aeval_eq_zero_of_ker_le exists_combined_theta_data weighted_product_bound not_mem_of_residue_relations theta_coefficient_1)
variable {g r M : ℕ}

theorem theta_coordinate_expansion_1 {T : WittCoordinateLift (g + r)} (h : T.IsSymm) (a : IntegralLieBracketBasis (g + r)) (N : ℚ) :
    (exists_bounded_rational_witness T fun i => (a i : ℚ) / N) = period_series_value T ((N : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) := by
  rw [show (N : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a = fun i => (((a i : ℚ) / N : ℚ) : ℂ) from funext fun i => by simp [int_family_apply, div_eq_inv_mul], exists_bounded_rational_witness,
    period_series_expansion h _ (fun n j => Fin.addCases (fun i => (n i : ℂ)) (fun _ => 0) j + -(((a (.inr j) : ℚ) / N : ℚ) : ℂ))
      (fun n => funext fun i => (congrArg (· + _) (Fin.addCases_left i)).trans (sub_eq_add_neg _ _).symm)
      fun n => funext fun i => (congrArg (· + _) (Fin.addCases_right i)).trans (zero_add _)]
  refine tsum_congr fun n => congrArg ex ((sub_eq_add_neg _ _).trans (congrArg (HAdd.hAdd _) ?_))
  rw [← neg_div, ← neg_dotProduct]
  exact congrArg₂ (fun x y : Fin (g + r) → ℂ => x ⬝ᵥ y / 2) (funext fun j => neg_neg _) rfl
theorem specialize_rename_inl (i : power_series_order_ideal g) : spe_100 g r (.inl i) = Sum.map (Fin.castAdd r) (Fin.castAdd r) i := by cases i <;> rfl
theorem row_update_specialization (η : IntegralLieBracketBasis g) (x : power_series_order_ideal g ⊕ (Fin r ⊕ Fin r)) : det_rename_update_eq_update_row η (spe_100 g r x) = Sum.elim η 0 x :=
  congrArg (Sum.elim η 0) ((spe_100 g r).symm_apply_apply x)
theorem idempotent_coordinates_invariant (η : IntegralLieBracketBasis g) : coordinate_components_invariant_1 (det_rename_update_eq_update_row (r := r) η) = η := funext fun i => (congrArg (det_rename_update_eq_update_row η) (specialize_rename_inl i).symm).trans (row_update_specialization η _)
theorem bounded_cocharacter_of_idempotent (η : IntegralLieBracketBasis g) : exists_bounded_conjugate_cocharacter (det_rename_update_eq_update_row (r := r) η) = 0 := funext fun j => row_update_specialization η (.inr (.inr j))
theorem local_statistic_of_idempotent (η : IntegralLieBracketBasis g) : loc_100 (det_rename_update_eq_update_row (r := r) η) = 0 := funext fun j => row_update_specialization η (.inr (.inl j))
theorem eq_zero_of_ad_annihilated {κ : Type} {a : κ → ℤ} (h : a = 0) : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a = 0 := by rw [h, map_zero]
theorem lattice_mem_of_integral_coordinates {T : WittCoordinateLift (g + r)} (h : T.IsSymm) {a : IntegralLieBracketBasis (g + r)} (e : exists_bounded_conjugate_cocharacter a = 0) (N : ℚ) :
    (exists_bounded_rational_witness T fun i => (a i : ℚ) / N) = exists_rational_intertwiner_of_weight_vanishing (local_component_lifting T) fun i => ((coordinate_components_invariant_1 a i : ℤ) : ℚ) / N := (theta_coordinate_expansion_1 h a N).trans (rational_period_restrict_coordinates T e N)

theorem ultralimit_number_field_valuation_condition : valuation_condition_on_number_field := by
  intro g r h h0 T hT
  have hc : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have u : ∀ a : IntegralLieBracketBasis (g + r), (exists_bounded_rational_witness T fun i => (a i : ℚ) / (2 * h)) = period_series_value T (((2 * h : ℕ) : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) := fun a =>
    (theta_coordinate_expansion_1 hT.1 a _).trans (by push_cast; rfl)
  have h1 : ∀ m : IntegralLieBracketBasis g, coordinate_components_invariant_1 (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (det_rename_update_eq_update_row (r := r) m)) = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m := fun m => congrArg prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (idempotent_coordinates_invariant m)
  have h2 : ∀ m : IntegralLieBracketBasis g, exists_bounded_conjugate_cocharacter (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (det_rename_update_eq_update_row (r := r) m)) = 0 := fun m => eq_zero_of_ad_annihilated (bounded_cocharacter_of_idempotent m)
  have h3 : ∀ m : IntegralLieBracketBasis g, loc_100 (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (det_rename_update_eq_update_row (r := r) m)) = 0 := fun m => eq_zero_of_ad_annihilated (local_statistic_of_idempotent m)
  refine ⟨?_, fun a => ?_, fun a n => ?_, fun a j => ?_, fun a b c d y e => ?_, fun a => ?_⟩
  · simp only [lattice_mem_of_integral_coordinates hT.1 (bounded_cocharacter_of_idempotent _), idempotent_coordinates_invariant]
    exact (SiegelGeometry.CompatibleRealComplexCoordinates.valuative_matrix_condition_1 g h h0 _ hT.2).1
  all_goals simp only [u, mat_110 h0]
  · rw [map_neg, smul_neg, period_series_neg]
  · rw [map_add, complex_map_nsmul, smul_add, smul_smul, show ((2 * h : ℕ) : ℂ)⁻¹ * ((2 * h : ℤ) : ℂ) = 1 by push_cast; field_simp,
      one_smul, period_series_transform T _ (h1 n) (h2 n), separator_smul_right, SiegelGeometry.CompatibleRealComplexCoordinates.adjoint_separator_eq_linearized_chart, not_mem_of_residue_relations]
    congr 2; push_cast; field_simp; ring
  · rw [low, period_series_shift_single, not_mem_of_residue_relations]
    congr 2; push_cast; field_simp; ring
  · simp only [map_add, smul_add]
    rw [period_series_translation hT.2 h1 h2 h3 (y := ((2 * h : ℕ) : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero y) (by
      simp only [← smul_add, ← map_add]; rw [add_assoc _ y, ← two_smul ℤ y, e, map_zero, smul_zero])]
    refine Finset.sum_congr rfl fun m _ => congrArg (· * _) ?_
    rw [separator_smul_left, SiegelGeometry.CompatibleRealComplexCoordinates.adjoint_separator_eq_linearized_chart, not_mem_of_residue_relations]; congr 1; push_cast; field_simp; ring
  · exact exists_nonzero_half_period_translate hT.2 h1 h2 h3 _

theorem sta_101 {T : WittCoordinateLift (g + r)} (h : T.IsSymm) {N : ℕ} (h0 : 0 < N) {a b : IntegralLieBracketBasis (g + r)}
    (d : ∀ i, ((2 * N ^ 2 : ℕ) : ℤ) ∣ a i - b i) (e : exists_bounded_conjugate_cocharacter a = exists_bounded_conjugate_cocharacter b) :
    (exists_bounded_rational_witness T fun i => (a i : ℚ) / N) = exists_bounded_rational_witness T fun i => (b i : ℚ) / N := by
  rw [theta_coordinate_expansion_1 h, theta_coordinate_expansion_1 h, Rat.cast_natCast, period_series_eq_of_congruence T h0 d e]
def matrix_exponent_weight (k : is_admissible_complex_matrix g r M) : IntegralLieBracketBasis (g + r) := Sum.elim (Fin.addCases (fun i => relation_idempotent_presentation k.2 (.inl i)) fun _ => 0)
  (Fin.addCases (fun i => relation_idempotent_presentation k.2 (.inr i)) fun j => k.1.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then -M else 0)
theorem coefficient_eq_mul_exp (h : 0 < M) (T : WittCoordinateLift (g + r)) (k : is_admissible_complex_matrix g r M) : is_admissible_matrix.co M T k = exists_bounded_rational_witness T fun i => (matrix_exponent_weight k i : ℚ) / M := by
  refine congrArg (exists_bounded_rational_witness T) (funext fun i => ?_)
  obtain ⟨o, c⟩ := k
  rcases i with i | i <;> induction i using Fin.addCases <;> simp only [matrix_exponent_weight, Sum.elim_inl, Sum.elim_inr, Fin.addCases_left,
    Fin.addCases_right, relation_idempotent_presentation, Int.cast_natCast, Int.cast_zero, zero_div]
  cases o
  · simp
  · simp only [Option.elim]
    split_ifs <;> simp [h.ne']
theorem exponent_weight_statistic_zero (k : is_admissible_complex_matrix g r M) : loc_100 (matrix_exponent_weight k) = 0 := funext fun j => by simp [matrix_exponent_weight]
theorem exists_bounded_exponent_cocharacter (c : FiniteRelationWitnesses g M) : exists_bounded_conjugate_cocharacter (matrix_exponent_weight (r := r) (none, c)) = 0 := funext fun j => by simp [matrix_exponent_weight]
theorem normalized_witness_coordinate_formula (L : ℕ) (c₀ : FiniteRelationWitnesses g M) (T : WittCoordinateLift (g + r)) (a : IntegralLieBracketBasis (g + r)) :
    lattice_span_locus_mono L c₀ T a = (exists_bounded_rational_witness T fun i => (a i : ℚ) / (4 * L : ℕ)) / is_admissible_matrix.co M T (none, c₀) := by rw [lattice_span_locus_mono, Nat.cast_mul, Nat.cast_ofNat]

theorem congruence_of_nonzero_coefficient (M0 : 0 < M) (c₀ : FiniteRelationWitnesses g M) {u : ℕ → upper_half_plane_relation (g + r) ℤ} (hu : congruent_at_prime (2 * M) (algebraic_descent_of_valuation_tests (u (2 * M ^ 2))) 1) :
    ∃ k : ℕ, ∀ σ T T', ConjugateLiftConditions σ T T' u → is_admissible_matrix.co M T (none, c₀) ≠ 0 → (congruent_at_prime (2 * M ^ 2) (u (2 * M ^ 2)) 1 → galois_equivariant_correspondence_growth.dou_100 M ^ k = 1) ∧
      ∀ L N : ℕ, 0 < N → 32 * L ^ 2 ∣ N → ∀ a, σ (lattice_span_locus_mono L c₀ T a) = galois_equivariant_correspondence_growth.dou_100 M ^ k * lattice_span_locus_mono L c₀ T' (u N *ᵥ a) := by
  obtain ⟨n, hn⟩ := SiegelGeometry.CompatibleRealComplexCoordinates.exists_mul_vec_eq_add_of_congruent hu (coordinate_components_invariant_1 (matrix_exponent_weight (r := r) (none, c₀)))
  obtain ⟨k, hk⟩ := MatrixSpecialization.exists_pow_ex_eq_ex M0 (-map_aeval_eq_zero_of_ker_le n (coordinate_components_invariant_1 (matrix_exponent_weight (r := r) (none, c₀))))
  refine ⟨k, fun σ T T' m n0 => ?_⟩
  obtain ⟨κ, h_ne_zero_319, hκ⟩ := m.val
  have e1 := hκ M _ (by positivity) dvd_rfl (matrix_exponent_weight (none, c₀))
  rw [← coefficient_eq_mul_exp M0] at e1
  have e2 : is_admissible_matrix.co M T' (none, c₀) = galois_equivariant_correspondence_growth.dou_100 M ^ k * exists_bounded_rational_witness T' fun i => ((u (2 * M ^ 2) *ᵥ matrix_exponent_weight (none, c₀)) i : ℚ) / M := by
    rw [coefficient_eq_mul_exp M0, lattice_mem_of_integral_coordinates m.tgt.1 (exists_bounded_exponent_cocharacter _), lattice_mem_of_integral_coordinates m.tgt.1 ((cocharacter_invariant_mul_vec (m.row _) _).trans (exists_bounded_exponent_cocharacter _)),
      (restrict_mul_vec_eq_submatrix_mul_vec (exponent_weight_statistic_zero _) (exists_bounded_exponent_cocharacter _)).trans hn, SiegelGeometry.CompatibleRealComplexCoordinates.rational_intertwiner_translate _ _ _ M0, galois_equivariant_correspondence_growth.dou_100, hk, ← mul_assoc, ← determinant_product_equations_add, Int.cast_neg, neg_div, neg_add_cancel, ex_zero_2, one_mul]
  have z0 : galois_equivariant_correspondence_growth.dou_100 M ^ k ≠ 0 := pow_ne_zero _ (ex_pow_succ_ne_zero _)
  have n1 := right_ne_zero_of_mul (e1.symm.trans_ne ((map_ne_zero σ).2 n0))
  refine ⟨fun h => ?_, fun L N is_compatible_lie_extension d a => ?_⟩
  · rw [coefficient_eq_mul_exp M0, sta_101 m.tgt.1 M0 (MatrixSpecialization.dvd_sub_mul_vec h _) (cocharacter_invariant_mul_vec (m.row _) _).symm] at e2
    exact (mul_eq_right₀ n1).1 e2.symm
  · rw [normalized_witness_coordinate_formula, normalized_witness_coordinate_formula, map_div₀, hκ (4 * L) N is_compatible_lie_extension (by convert d using 1; ring), e1, e2]
    field_simp

theorem valuation_of_lift_compatibility (combine_algebra_blocks : admissible_weight) (lift_compatibility_of_intertwining : analytic_polynomial_condition_54) : coefficient_transformation_condition := by
  rintro g r M ⟨⟨q, hq⟩, lw, -⟩ c₀ γ hγ integer_ring_criterion_of_saturation
  obtain ⟨c, 𝒯, G, -⟩ := lw g (.inl rfl)
  have B := combine_algebra_blocks g r M c 𝒯 G
  have P := ((B.mem γ).1 hγ).1
  have c2 := MatrixSpecialization.congruent_one_of_congruent_sign ⟨32 * q, by omega⟩ integer_ring_criterion_of_saturation ((B.symplectic_phase_eq γ hγ).1.imp_right And.right)
  have curve_point_vanishing_of_fiber_hypotheses : congruent_at_prime 32 (algebraic_descent_of_valuation_tests γ.1) 1 := congruent_of_dvd ⟨4 * q, by omega⟩ c2
  have auxiliary_polynomial_substitution_1 := SymplecticGroup.mem_iff'.1 γ.2
  have row := fun j => dual_row_of_fixed_basis_vector γ (P j)
  obtain ⟨k, hk⟩ := congruence_of_nonzero_coefficient G.field_tower_polynomial_criterion.1 c₀ (u := fun _ => γ.1) c2
  refine ⟨⟨hγ, curve_point_vanishing_of_fiber_hypotheses⟩, fun L => ⟨curve_point_vanishing_of_fiber_hypotheses, by rw [auxiliary_polynomial_substitution_1]; exact congruent_at_prime_refl _ _, fun j => ⟨row j, fun i =>
    Dvd.dvd.trans ⟨4 * q, by omega⟩ ((B.symplectic_phase_eq γ hγ).2 i j)⟩⟩, k, fun T hT n0 L h_loc_19327 => ?_⟩
  have m := (lift_compatibility_of_intertwining g r).2 γ P integer_ring_criterion_of_saturation T hT
  obtain ⟨z, h⟩ := hk _ _ _ m n0
  have h1 : ∀ a, lattice_span_locus_mono L c₀ T a = _ := h L _ (by positivity) dvd_rfl
  refine ⟨h1, fun c => funext fun a => ?_⟩
  rw [h1, z (congruent_of_dvd ⟨16 * L ^ 2, by ring⟩ c), one_mul, normalized_witness_coordinate_formula, normalized_witness_coordinate_formula,
    sta_101 m.tgt.1 (N := 4 * L) (by omega) (MatrixSpecialization.dvd_sub_mul_vec (congruent_of_dvd ⟨M ^ 2, by ring⟩ c) a) (cocharacter_invariant_mul_vec row a).symm]

theorem valuation_of_intertwining (combine_algebra_blocks : admissible_weight) (exists_congruent_lift_of_small_coordinates : matrix_submodule_condition_5) (lift_compatibility_of_intertwining : analytic_polynomial_condition_54) : local_valuation_hypothesis_4 := by
  rintro g r M ⟨⟨q, hq⟩, lw, -⟩ σ c₀ T hT T' hT' h0 hz hr
  obtain ⟨c, 𝒯, G, -⟩ := lw g (.inl rfl)
  have B := combine_algebra_blocks g r M c 𝒯 G
  have M0 := G.field_tower_polynomial_criterion.1
  have p2 : 0 < 2 * M ^ 2 := by positivity
  obtain ⟨τ₁, u₀, mk, k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := G.exists_independent_descent σ _ hT.2
  have scaled_product_le_scaled_sq := dvd_sub_one_of_exponential_eq p2 (k := k) (by
    push_cast; exact mul_106.symm.trans (show σ (SiegelGeometry.dou_100 M) = SiegelGeometry.dou_100 M by rw [SiegelGeometry.CompatibleRealComplexCoordinates.double_pair_locus_eq_fourth_power, map_pow]; exact congrArg (· ^ 4) hz))
  obtain ⟨T₁, u, m, -, u1, mem_subfield_of_algebraic_sequence⟩ := exists_congruent_lift_of_small_coordinates g r σ T τ₁ u₀ hT mk _ p2
  obtain ⟨s, -, hs⟩ := m.mul _ p2
  have cl := homogeneous_gradient_estimate (((u1 _).trans shifted_commutator_sandwich_eq_zero).symm.subst (motive := (congruent_at_prime (2 * M ^ 2) · 1)) (scalar_block_congruent_one scaled_product_le_scaled_sq)) (m.row _) mem_subfield_of_algebraic_sequence hs
  obtain ⟨κ, h_ne_zero_319, hκ⟩ := m.val
  have n1 : ∀ c, σ (is_admissible_matrix.co M T c) = κ * is_admissible_matrix.co M T₁ c := fun c => by
    rw [coefficient_eq_mul_exp M0, coefficient_eq_mul_exp M0, hκ M _ p2 dvd_rfl, sta_101 m.tgt.1 M0 (cl.exi_110 (exponent_weight_statistic_zero c)) (cocharacter_invariant_mul_vec (m.row _) _)]
  have map_zeta_ratio_inv_action : is_admissible_matrix.co M T₁ (none, c₀) ≠ 0 := right_ne_zero_of_mul ((n1 _).symm.trans_ne ((map_ne_zero σ).2 h0))
  have determinant_product_equations_of_fintype : is_admissible_matrix.co M T' (none, c₀) ≠ 0 := fun z => by simpa [F.exists_intermediate_field_with_indep_generators, h0, z] using hr (none, c₀)
  obtain ⟨γ, hγ, rfl⟩ := B.sep T₁ m.tgt T' hT' ⟨_, div_ne_zero determinant_product_equations_of_fintype map_zeta_ratio_inv_action, funext fun c => by
    have := hr c
    rw [F.exists_intermediate_field_with_indep_generators, F.exists_intermediate_field_with_indep_generators, map_div₀, n1, n1, mul_div_mul_left _ _ h_ne_zero_319] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, this, div_mul_cancel₀ _ determinant_product_equations_of_fintype]⟩
  obtain ⟨ε, e0, e1, e2, finite_prime_condition_of_max_valuation_diff⟩ : ∃ ε : GermExpressionBound (g + r), laurent_series_compatible ε ∧ congruent_at_prime (2 * M) (algebraic_descent_of_valuation_tests ε.1) 1 ∧ arithmeticAction_1 γ.1 T₁ = arithmeticAction_1 ε.1 T₁ ∧
      ∀ i j, (M : ℤ) ∣ ε.1 (spe_100 g r (.inl i)) (.inr (Fin.natAdd g j)) := by
    obtain a | ⟨rfl, a⟩ := (B.symplectic_phase_eq γ hγ).1
    · exact ⟨γ, ((B.mem γ).1 hγ).1, a, rfl, (B.symplectic_phase_eq γ hγ).2⟩
    · exact ⟨⟨-γ.1, SymplecticGroup.neg_mem γ.2⟩, fun j => j.elim0, neg_congruent_one_of_congruent_neg_one a, (arithmetic_action_neg_1 _ _).symm, fun _ j => j.elim0⟩
  rw [e2]
  have dot_product_singleton_words : ConjugateLiftConditions σ T (arithmeticAction_1 ε.1 T₁) fun N => ε.1 * u N :=
    ((lift_compatibility_of_intertwining g r).1 _ _ _ _ m).2.1 _ _ _ ((lift_compatibility_of_intertwining g r).2 ε e0 (congruent_of_dvd ⟨32 * q, by omega⟩ e1) T₁ m.tgt)
  have c2 : congruent_at_prime (2 * M) (algebraic_descent_of_valuation_tests (ε.1 * u (2 * M ^ 2))) 1 := congruent_at_prime_trans (congruent_of_dvd (N' := 2 * M ^ 2) ⟨M, by ring⟩
    fun i j => cl.mul ε.1 (matrix_family_bilinear_form g r i) fun x => (matrix_index_avoids_shifted_indices j x).1) e1
  obtain ⟨k, hk⟩ := congruence_of_nonzero_coefficient M0 c₀ (u := fun N => ε.1 * u N) c2
  refine ⟨_, dot_product_singleton_words, k, fun L N is_compatible_lie_extension hN => ⟨fun z => ?_, (hk _ _ _ dot_product_singleton_words h0).2 L N is_compatible_lie_extension hN⟩⟩
  have h_loc_19327 := Nat.pos_of_dvd_of_pos hN is_compatible_lie_extension
  have x : congruent_at_prime 32 (ε.1 * u N) (ε.1 * u (2 * M ^ 2)) := congruent_at_prime_trans (congruent_at_prime_symm (dot_product_singleton_words.cyclotomic_exponents_compatible _ _ is_compatible_lie_extension ((dvd_mul_right _ _).trans hN)))
    (dot_product_singleton_words.cyclotomic_exponents_compatible _ _ p2 ⟨4 * q * M, by rw [hq]; ring⟩)
  obtain ⟨t, s1, s2⟩ := dot_product_singleton_words.mul _ h_loc_19327
  have y := congruent_at_prime_symm (dot_product_singleton_words.cyclotomic_exponents_compatible _ _ is_compatible_lie_extension hN)
  have e : not_mem_of_residue_relations (2 * L) 1 = ex (1 / (32 * L ^ 2 : ℕ)) := congrArg ex (by push_cast; ring)
  rw [e] at z
  have y' : congruent_at_prime (32 * L ^ 2) (ε.1 * u N)ᵀ (ε.1 * u (32 * L ^ 2))ᵀ := fun i j => y j i
  refine ⟨congruent_at_prime_trans (fun i j => x (matrix_family_bilinear_form g r i) (matrix_family_bilinear_form g r j)) (congruent_of_dvd ⟨4 * q, by omega⟩ c2),
    congruent_at_prime_trans (congruent_intertwiner_mul (congruent_intertwiner_mul y' (congruent_at_prime_refl _ _)) y) (congruent_at_prime_trans s2 (smul_congruent_self (dvd_sub_one_of_exponential_eq h_loc_19327 (s1.symm.trans z)) _)),
    fun j => ⟨dot_product_singleton_words.row N j, fun i => ?_⟩⟩
  obtain ⟨a, ha⟩ := x (spe_100 g r (.inl i)) (.inr (Fin.natAdd g j))
  obtain ⟨b, hb⟩ := cl.mul ε.1 (spe_100 g r (.inl i)) (x := .inr (Fin.natAdd g j)) fun _ => Sum.inr_ne_inl
  obtain ⟨d, hd⟩ := finite_prime_condition_of_max_valuation_diff i j
  rw [Matrix.sub_apply] at ha
  have hq' : (M : ℤ) = 64 * q := by omega
  push_cast at ha hb
  exact ⟨2 * a + 8 * q * M * b + 4 * q * d, by linear_combination ha + hb + hd + (2 * M * b + d) * hq'⟩

end is_admissible_matrix.CompatibleRealComplexCoordinates

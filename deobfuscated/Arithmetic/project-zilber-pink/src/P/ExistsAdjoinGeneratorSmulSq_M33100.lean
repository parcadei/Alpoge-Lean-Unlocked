import P.ExistsAlgEquivOfFixedValues_M51982

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra
open Matrix finite_scale_index.integral_matrix_polynomial_bound LocalEvaluationField exists_minor_with_bounded_coordinates_1
open valuation_polynomial_data_1.CompatibleLevelOperators (local_inclusion_injective eq_of_agree_on_eigenvectors ext_apply_inclusion)
theorem exists_adjoin_generator_smul_sq (a1 : uniform_lie_comparison) (local_congruence_of_intertwining : intermediate_field_matrix_condition_2) (isi_100 : H.matrix_descent_1) (exists_rational_intertwiner_of_weight_vanishing : integer_exponent_data.analytic_differential_condition_101) : binary_lie_comparison_property := fun D C T o m is => by
  classical
  obtain ⟨ζ, h_arg_12272, compatible_correspondences_of_level⟩ := is.compatible_correspondences_of_level
  obtain ⟨ζ', h_arg_1059, galois_valuation_estimate⟩ : ∃ ζ' : ℂ, IsAlgebraic ℚ ζ' ∧ ((∀ i, D.OrthogonalTripotentDecomposition 3 T.k fun y => C.θ 3 y i) → ∀ σ x x' x'' u u'' α β, σ ζ' = ζ' →
      D.OrderedFamilyIso D α → D.OrderedFamilyIso D β → C.GaloisLevelCompatibility σ x x' u → C.GaloisLevelCompatibility σ (trdeg_of_independent_coordinate_polynomials α x) x'' u'' → ScaledFiltrationCompatibility u u'' α β → ∀ i j,
        σ (C.θ 3 (trdeg_of_independent_coordinate_polynomials α x) i / (D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses α) x ^ T.k * C.θ 3 x j)) = C.θ 3 (trdeg_of_independent_coordinate_polynomials β x') i / (D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses β) x' ^ T.k * C.θ 3 x' j)) := by
    by_cases h : ∀ i, D.OrthogonalTripotentDecomposition 3 T.k fun y => C.θ 3 y i
    · exact (isi_100 D C T.k h).imp fun _ p => ⟨p.1, fun _ => p.2⟩
    · exact ⟨0, isAlgebraic_zero, fun p => (h p).elim⟩
  refine ⟨.adjoin ℚ {ζ, ζ', C.ζ 3}, IntermediateField.finiteDimensional_adjoin (by
    rintro _ (rfl | rfl | rfl)
    exacts [h_arg_12272.isIntegral, h_arg_1059.isIntegral, (C.base 3 three_pos dvd_rfl).2.isIntegral]), fun s K ε W ψ l H N tendsto_coeff_sum_smul le => ?_⟩
  obtain ⟨-, den, pull, val, -, field_tower_polynomial_criterion, reg, -⟩ := a1 D C s K T o m ε W ψ l H N tendsto_coeff_sum_smul
  have pl : ∀ {M γ}, γ ∈ D.norm_kronecker_eq_mul M → ∀ {y}, y ∈ D.X → ∀ a z, W.IntegralMatrixHypotheses y (W.π (pairing_condition_of_abs_det_le γ.1) a) z ↔ W.IntegralMatrixHypotheses (arithmeticAction_1 γ y) a z := fun g _ t a z =>
    matrix_action_eq_arithmetic_action _ _ ▸ pull 1 _ (exists_intertwining_congruence_element g) _ t a z
  refine ⟨fun σ y y' u fx m₀ => ?_, fun M l a h => ?_⟩
  swap
  · obtain ⟨A, hA⟩ := orthogonal_relation_expansion tendsto_coeff_sum_smul exists_rational_intertwiner_of_weight_vanishing l h
    refine ⟨insert ⟨ζ, mem_algebraicClosure_iff.2 h_arg_12272⟩ (insert ⟨C.ζ M, mem_algebraicClosure_iff.2 (C.base M l.1 l.2).2⟩ A), fun σ f => ?_⟩
    have determinant_product_equations_of_fintype : σ (C.ζ M) = C.ζ M := f _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    obtain ⟨y', u, m₀, c⟩ := (C.ex M σ l.1 l.2 determinant_product_equations_of_fintype).1 _ (mem_connectedComponentIn D.mem)
    obtain ⟨Φ, cont_diff_at_smul_fderiv_apply, -, mv⟩ := compatible_correspondences_of_level σ _ _ u (f _ (Finset.mem_insert_self _ _)) m₀ (C.wf _ _ _ _ m₀).2.2.1
    obtain ⟨Ψ, hΨ⟩ := lift (W := W) (ψ := ψ) cont_diff_at_smul_fderiv_apply.2.1
    have := exists_alg_equiv_of_fixed_values tendsto_coeff_sum_smul m₀ cont_diff_at_smul_fderiv_apply.2.1 mv hΨ l h
    rw [hA (fun c p => f c (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem p))) determinant_product_equations_of_fintype m₀ c cont_diff_at_smul_fderiv_apply.2.1 mv hΨ] at this
    exact ⟨⟨_, _, _, m₀, c⟩, fun x x' v z mk c' => this x x' v z mk (conjugate_period_lattice_trans c' (is_symm_congr c))⟩
  have finite_of_separating_valuations : ∀ c ∈ ({ζ, ζ', C.ζ 3} : Set ℂ), σ c = c := fun c p => fx c (le (IntermediateField.subset_adjoin _ _ p))
  obtain ⟨Φ, cont_diff_at_smul_fderiv_apply, valuation_subring_coordinate_criterion, mv⟩ := compatible_correspondences_of_level σ _ _ u (finite_of_separating_valuations _ (.inl rfl)) m₀ (C.wf _ _ _ _ m₀).2.2.1
  obtain ⟨Ψ, hΨ⟩ := lift (W := W) (ψ := ψ) cont_diff_at_smul_fderiv_apply.2.1
  have symplectic_congruences : ∀ {M a}, ThresholdIndexedPath M → a ∈ W.Ari_100 M → W.RationalAndLocalMatrixData σ M (u M) a (Ψ a) := exists_alg_equiv_of_fixed_values tendsto_coeff_sum_smul m₀ cont_diff_at_smul_fderiv_apply.2.1 mv hΨ
  have exists_computable_phase_bound : ∀ (a b : W.F) (S : Finset W.F) (L : ℕ), 0 < L → (∀ x x' v, (∀ c ∈ S, ∃ z, W.IntegralMatrixHypotheses x c z) → C.GaloisLevelCompatibility σ x x' v →
      ConjugatePeriodLattice L (v L) (u L) → ∃ z, W.IntegralMatrixHypotheses x' (Ψ a) z ∧ W.IntegralMatrixHypotheses x' b z) → Ψ a = b := fun a b S L p h => by
    obtain ⟨M, l, q⟩ := field_tower_polynomial_criterion (a - Ψ.symm b)
    obtain ⟨x, t, e⟩ := den (insert (a - Ψ.symm b) S)
    obtain ⟨z, e1, e2⟩ := e _ (Finset.mem_insert_self _ _)
    have p' := mul_pos p l.1
    obtain ⟨x', v, mk, c⟩ := exists_compatible_conjugate_point m₀ p' (l.2.mul_left L) t
    obtain ⟨w, tez_100, twm_100⟩ := h x x' v (fun c p => (e c (Finset.mem_insert_of_mem p)).imp fun _ p => p.1) mk
      (exists_prime_le_of_derivative_det_not_mem mk m₀ p' (dvd_mul_right _ _) c)
    have := symplectic_congruences l q x x' v z mk (exists_prime_le_of_derivative_det_not_mem mk m₀ p' (dvd_mul_left _ _) c) e1
    rw [map_sub, Ψ.apply_symm_apply] at this
    rw [sub_eq_zero.1 (e2 ((map_eq_zero σ).1 ((integral_matrix_value_unique this (eval_aeval_sum_option tez_100 twm_100)).trans (sub_self w)))), Ψ.apply_symm_apply]
  have symplectic_comparison_of_auxiliary_bounds : ∀ l, T.φ (ψ (W.ζ 1 l)) = T.ι (m.z (ε.symm l)) / T.ι T.ν := fun l => by
    have := tendsto_coeff_sum_smul.symplectic_comparison_of_auxiliary_bounds 1 l
    rw [map_one, inv_one, map_one] at this
    exact eq_div_of_mul_eq ((map_ne_zero_iff _ local_inclusion_injective).2 T.denominator_ne_zero_and_spec.1) this
  refine ⟨Ψ, fun c c' e => ψ.injective (T.φ.injective ?_), fun i l => ψ.injective (T.φ.injective ?_), fun M l a =>
    ⟨⟨fun h => mem_arithmetic_family_iff.2 fun γ g => ?_, fun h => mem_arithmetic_family_iff.2 fun γ g => (exists_computable_phase_bound a _ {a} M l.1 fun x x' v e mk c => ?_).symm⟩, symplectic_congruences l⟩,
    fun d α β x₁ x₁' u₁ h h' m₁ l₁ i l => ?_⟩
  · rw [hΨ, tendsto_coeff_sum_smul.cs, tendsto_coeff_sum_smul.cs, ext_apply_inclusion]
    exact congrArg _ (eq_of_agree_on_eigenvectors fun x => (cont_diff_at_smul_fderiv_apply.1 c x).trans (e.symm.trans (AlgHom.commutes (T.ev x) c').symm))
  · rw [hΨ, LocalEvaluationField.f, map_div₀, map_div₀, symplectic_comparison_of_auxiliary_bounds, symplectic_comparison_of_auxiliary_bounds, div_div_div_cancel_right₀ ((map_ne_zero_iff _ local_inclusion_injective).2 T.denominator_ne_zero_and_spec.1), map_div₀, ext_apply_inclusion, ext_apply_inclusion, valuation_subring_coordinate_criterion, valuation_subring_coordinate_criterion]
  · obtain ⟨M₁, l₁, q⟩ := field_tower_polynomial_criterion a
    obtain ⟨x, t, e⟩ := den {a, W.π (pairing_condition_of_abs_det_le γ.1) a, W.π (pairing_condition_of_abs_det_le γ.1) a - a}
    obtain ⟨z₁, e1, -⟩ := e a (by simp)
    obtain ⟨z₂, e2, -⟩ := e (W.π (pairing_condition_of_abs_det_le γ.1) a) (by simp)
    obtain ⟨z, spe_100, finite_prime_condition_of_max_valuation_diff⟩ := e (W.π (pairing_condition_of_abs_det_le γ.1) a - a) (by simp)
    have p := mul_pos l.1 l₁.1
    obtain ⟨x', v, mk, c⟩ := exists_compatible_conjugate_point m₀ p (l.2.mul_right M₁) t
    obtain ⟨x'', v', mk', c'⟩ := exists_compatible_conjugate_point m₀ p (l.2.mul_right M₁) (matrix_action_mem_of_maps_le g t)
    obtain ⟨δ, d3, rfl, h_le_3921⟩ := exists_action_and_conjugate_lattices mk (galois_level_compatibility_mul mk' (generated_le_of_subset l.2 g) t)
    have matrix_directional_derivative : δ ∈ D.norm_kronecker_eq_mul M := mem_congruence_image_iff.2 ⟨(mem_congruence_image_iff.1 d3).1, local_conjugacy_of_period_lattice.2 (level_matrix_right_cancel mk l.1 (by
      rw [← map_mul, ← local_conjugacy_of_period_lattice.1 (h_le_3921 M l.1), map_mul, local_conjugacy_of_period_lattice.1 (mem_congruence_image_iff.1 g).2, map_one, mul_one, one_mul,
        local_conjugacy_of_period_lattice.1 (exists_prime_le_of_derivative_det_not_mem mk' mk p (dvd_mul_right _ _) (conjugate_period_lattice_trans c' (is_symm_congr c)))]))⟩
    have k := (pl matrix_directional_derivative (C.wf _ _ _ _ mk).2.1 _ _).2 (symplectic_congruences l₁ q _ _ v' z₂ mk' (exists_prime_le_of_derivative_det_not_mem mk' m₀ p (dvd_mul_left _ _) c') ((pl g t _ _).1 e2))
    rw [mem_arithmetic_family_iff.1 h δ matrix_directional_derivative] at k
    exact sub_eq_zero.1 (finite_prime_condition_of_max_valuation_diff ((integral_matrix_value_unique spe_100 (eval_aeval_sum_option e2 e1)).trans (sub_eq_zero.2 (σ.injective
      (integral_matrix_value_unique k (symplectic_congruences l₁ q _ _ v z₁ mk (exists_prime_le_of_derivative_det_not_mem mk m₀ p (dvd_mul_left _ _) c) e1))))))
  · obtain ⟨z, e⟩ := e a (Finset.mem_singleton_self a)
    exact ⟨σ z, symplectic_congruences l h _ _ v z mk c e, (pl g (C.wf _ _ _ _ mk).2.1 _ _).2 (symplectic_congruences l h _ _ _ z (galois_level_compatibility_action mk (generated_le_of_subset l.2 g))
      (one_mul (u M) ▸ congruent_mul_left (mem_congruence_image_iff.1 g).2 c) e)⟩
  · obtain z0 | z0 := eq_or_ne (W.ζ 1 i) 0
    · rw [z0, div_zero, div_zero, map_zero]
    obtain ⟨M, exists_uniform_length_of_degree_growth, q⟩ := field_tower_polynomial_criterion (W.ζ α l / W.ζ 1 i)
    have p := mul_pos three_pos (pow_pos h.1 2)
    refine exists_computable_phase_bound _ _ (Finset.univ.image (W.f i)) (M * (3 * d ^ 2)) (mul_pos exists_uniform_length_of_degree_growth.1 p) fun x x' v e mk c => ?_
    obtain ⟨t, t', curve_point_vanishing_of_fiber_hypotheses, -⟩ := C.wf _ _ _ _ mk
    have exists_theta_ne_zero : C.θ 3 x i ≠ 0 := fun z => by
      obtain ⟨I, n, -⟩ := m.scalar_eq_zero_of_tangent_relation (o.sec x)
      obtain ⟨a, ha⟩ := tendsto_coeff_sum_smul.is.2.1.2
      rw [map_mul, ha x t] at n
      have n' := right_ne_zero_of_mul (left_ne_zero_of_mul n)
      obtain ⟨-, evr_100, blm_100⟩ := (((val 1 1 orbit_approximation_even_scale _ i).2 x t).2 n').2
      obtain ⟨w, -, tez_100, -⟩ := e (W.f i (ε (I 0))) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have := map_mul (W.ev x) ⟨_, tez_100⟩ ⟨_, evr_100⟩
      rw [blm_100, z, zero_div, mul_zero, show (⟨_, tez_100⟩ * ⟨_, evr_100⟩ : W.L x) = 1 from Subtype.ext (show W.f _ _ * W.f _ _ = 1 by
        rw [LocalEvaluationField.f, LocalEvaluationField.f, div_mul_div_cancel₀ z0, div_self ((reg x t _).1 n').1]), map_one] at this
      exact one_ne_zero this
    obtain ⟨-, -, ρ, family_projection_1, hρ⟩ := (C.ex 3 σ three_pos dvd_rfl (finite_of_separating_valuations _ (.inr (.inr rfl)))).2 _ _ _ mk curve_point_vanishing_of_fiber_hypotheses
    have h_le_4518 : C.θ 3 x' i ≠ 0 := by
      rw [hρ]
      exact mul_ne_zero family_projection_1 ((map_ne_zero σ).2 exists_theta_ne_zero)
    obtain ⟨A, a⟩ := (weighted_pullback_self_iff.1 h).2.2.2.2.1
    obtain ⟨B, b⟩ := (weighted_pullback_self_iff.1 h').2.2.2.2.1
    obtain ⟨w, monodromy_sup, lw, -⟩ := (local_congruence_of_intertwining D C σ d α x x' v h mk).2.2 β A B (u₁ (3 * d ^ 2)) 3 h' a b ⟨three_pos, dvd_rfl⟩
      (conjugate_period_lattice_trans (is_symm_congr (level_reduction_eq_of_congruence m₁ p (dvd_mul_right _ _))) (C.wf _ _ _ _ m₁).2.2.1) (local_conjugacy_of_period_lattice.2 (by
        rw [map_mul, map_mul, reduction_mul_eq_of_common_denominator m₀ m₁ l₁ a b _ p, local_conjugacy_of_period_lattice.1 (exists_prime_le_of_derivative_det_not_mem mk m₀ (mul_pos exists_uniform_length_of_degree_growth.1 p) (dvd_mul_left _ _) c)]))
    refine ⟨_, symplectic_congruences exists_uniform_length_of_degree_growth q _ _ v _ mk (exists_prime_le_of_derivative_det_not_mem mk m₀ (mul_pos exists_uniform_length_of_degree_growth.1 p) (dvd_mul_right _ _) c) (((val d α h i l).2 x t).2 exists_theta_ne_zero).1, ?_⟩
    rw [tendsto_coeff_sum_smul.is.2.2, galois_valuation_estimate (fun i => mul_one T.k ▸ (tendsto_coeff_sum_smul.is.2.1.1.2 1 _).2 ⟨.X i, MvPolynomial.isHomogeneous_X _ _, fun _ _ =>
      (MvPolynomial.eval_X _).symm⟩) σ x x' _ v w α β (finite_of_separating_valuations _ (.inr (.inl rfl))) (symplectic_similitude_product_transport h) (symplectic_similitude_product_transport h') mk monodromy_sup lw, ← tendsto_coeff_sum_smul.is.2.2]
    exact (((val d β h' i l).2 x' t').2 h_le_4518).1
end finite_scale_index.extended_lie_algebra

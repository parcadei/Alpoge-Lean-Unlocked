import P.ArithmeticAction_M31251
import P.ExistsBoundedConjugateCocharacter_M64289

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.matrix_analytic_at
open Matrix Complex finite_scale_index
open SiegelGeometry (upper_half_plane_relation WittCoordinateLift GermExpressionBound exists_derivation_over_algebraic_extension derivation_to_triples stacked_period_matrix PlaceSpecialization arithmeticAction_1 den)
open is_admissible_matrix (theta_coordinate_value_pow_four_transform is_semisimple_ad_of_commuting local_component_lifting low bounded_aeval_of_common_denominator idempotent_glue_mul analytic_continuity_condition_1)
open is_admissible_matrix.subfield_descent
variable {g r M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (SiegelGeometry.FiniteRelationWitnesses g M))}

theorem determinant_action_norm_identity (H : WeightedAutomorphyFactor) {γ : GermExpressionBound (g + r)} (a : is_admissible_matrix.laurent_series_compatible γ) {T : WittCoordinateLift (g + r)} (t : T ∈ theta_coordinate_value_pow_four_transform g r) :
    eventually_bounded_family_relation_of_mem_adjoin T = ‖(den γ.1 T).det‖ ^ 2 * eventually_bounded_family_relation_of_mem_adjoin (arithmeticAction_1 γ.1 T) := by
  refine period_determinant_transform t.1 (H.aeval_mem_valuation_subring_2 a t).1 (by ext; simp) ?_ (fun j => funext fun k => ?_) (det_block_column_product (H.interpolation_bound_of_height a t))
  · have := congrArg (Int.castRingHom ℂ).mapMatrix (SymplecticGroup.mem_iff'.1 γ.2)
    rw [map_mul, map_mul] at this
    simp only [RingHom.mapMatrix_apply, Matrix.map_J] at this
    exact this
  · have := congrArg (Int.cast : ℤ → ℂ) (congrFun (a j) k)
    simpa [low, Pi.single_apply, apply_ite (Int.cast : ℤ → ℂ)] using this
theorem exists_uniform_projection_bound (H : WeightedAutomorphyFactor) (G : is_admissible_matrix.Num_100 g M c 𝒯) {f : WittCoordinateLift (g + r) → ℂ} {m : is_admissible_matrix.IteratedIdealBounds r ℚ} {e : ℕ} {K : ℝ} (K0 : 0 ≤ K)
    (h : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ‖f T‖ ^ 2 * eventually_bounded_family_relation_of_mem_adjoin T ^ e ≤ K * ‖exists_galois_equivariant_injection m (is_semisimple_ad_of_commuting T)‖ ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ‖f T‖ ≤ C * ‖SiegelGeometry.number_field_evaluation_estimate M (local_component_lifting T)‖ ^ (2 * e) * ‖exists_galois_equivariant_injection m (is_semisimple_ad_of_commuting T)‖ := by
  have c0 := G.red.1
  refine imaginary_period_quadratic_identity H G (C := √(K / ((c ^ 2) ^ g) ^ e)) (Real.sqrt_nonneg _) fun γ a T t => ?_
  have x := h _ (H.aeval_mem_valuation_subring_2 a t.1)
  rw [norm_fourier_term, H.im_diagonal_quadratic_form a t.1, ← norm_fourier_term] at x
  have y : ((c ^ 2) ^ g) ^ e ≤ eventually_bounded_family_relation_of_mem_adjoin T ^ e := pow_le_pow_left₀ (by positivity) (det_add_lower_bound c0 t.2.1) e
  rw [determinant_action_norm_identity H a t.1, mul_pow, ← pow_mul ‖_‖] at y
  rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc _ ≤ ‖f (arithmeticAction_1 γ.1 T)‖ ^ 2 * (‖(den γ.1 T).det‖ ^ (2 * e) * eventually_bounded_family_relation_of_mem_adjoin (arithmeticAction_1 γ.1 T) ^ e) := mul_le_mul_of_nonneg_left y (by positivity)
    _ = ‖(den γ.1 T).det‖ ^ (2 * e) * (‖f (arithmeticAction_1 γ.1 T)‖ ^ 2 * eventually_bounded_family_relation_of_mem_adjoin (arithmeticAction_1 γ.1 T) ^ e) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left x (by positivity)

theorem box_divisibility_of_separation (H : WeightedAutomorphyFactor) (core_condition_22 : analytic_continuity_condition_1) (st : SiegelGeometry.polynomial_degree_condition_73) (evr_100 : is_admissible_matrix.vector_submodule_of_matrix) (hb : is_admissible_matrix.admissible_weight) (symplectic_comparison_of_auxiliary_bounds : is_admissible_matrix.analytic_zero_locus_closedness) (eval_eq_zero_of_aeval_eq_zero_of_indep : bounded_presentation_embedding) (tr : even_theta_relations_condition_3) (fr : dehomogenization_coeff_spec_1) : exists_dvd_of_box_dimension := by
  rintro n g r 𝔲 D ρ T₀ μ₀ P h₀ M c 𝒯 Γ G im F ⟨k, s, f, hf, hF⟩
  have combine_algebra_blocks := hb g r M c 𝒯 G
  obtain ⟨-, B, t, h_le_1636, -, hB⟩ := fr n g r 𝔲 D ρ T₀ μ₀ P h₀
  obtain ⟨t1, t2, -⟩ := tr n g r 𝔲 D ρ T₀ μ₀ P h₀
  have law : ∀ T μ p (a : transform_compatible n ℂ) T', EtaleSolution ρ T μ → period_map_absolute_value_bound ρ ℂ p a → EtaleSolution ρ T' (a *ᵥ μ) → ∃ (d : WittCoordinateLift (g + r)) (z : ℂ),
      p * stacked_period_matrix T = stacked_period_matrix T' * d ∧ (d = 1 → z = 1) ∧ z ^ 2 = d.det ^ (2 * (g + r + 1)) ∧
        ∀ χ ∈ s, f χ (aᵀ * Matrix.of (B T')) = z ^ k * f χ (B T) := fun T μ p a T' h A h' => by
    obtain ⟨d, y, d1, d2, d3, analytic_complexity_bound, valuation_bound_of_zero_free_polydisc⟩ := (hB T μ h).2.2 p a T' A h'
    have frame_residual : y.det ≠ 0 := fun o => pow_ne_zero _ d2 (by rw [← analytic_complexity_bound, o, zero_pow two_ne_zero])
    refine ⟨d, y.det, d1, fun o => by rw [d3 o, det_one], analytic_complexity_bound, fun χ m => ?_⟩
    have := (hf χ m).1.wt μ _ (hB T μ h).1 y⁻¹ (by rw [det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero frame_residual)
    rw [← valuation_bound_of_zero_free_polydisc, mul_nonsing_inv_cancel_right _ _ (Ne.isUnit frame_residual), det_nonsing_inv, Ring.inverse_eq_inv'] at this
    rw [← this, mul_left_comm, ← mul_pow, mul_inv_cancel₀ frame_residual, one_pow, mul_one]
  have exists_nonarchimedean_approximation : ∀ χ ∈ s, ∃ m, FourierJacobiConditions M (2 * ((g + r + 1) * k)) m fun T => f χ (B T) := fun χ x => by
    obtain ⟨m, e⟩ := P.exists_common_coordinate_indexing eval_eq_zero_of_aeval_eq_zero_of_indep H.m1 χ
    have reindex_sigma_of_admissible : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ S : WittCoordinateLift r, S.IsSymm → f χ (B (T + idempotent_glue_mul g S)) = exists_galois_equivariant_injection m S * f χ (B T) := fun T u S y => by
      obtain ⟨μ, h⟩ := P.exists_etale_solution_of_det_transform core_condition_22 u
      obtain ⟨v, v2, q⟩ := P.analytic_matrix_criterion eval_eq_zero_of_aeval_eq_zero_of_indep y
      obtain ⟨A, w⟩ := P.homogeneous_triple_comparison eval_eq_zero_of_aeval_eq_zero_of_indep H.m1 H.ad_cube_apply_eq_ad_apply H.number_field_polynomial_data_2 y q
      obtain ⟨d, z, d1, d2, -, d3⟩ := law T μ _ _ _ h A (w T μ h)
      have := ((hf χ x).1.index v v2 _ _ (hB _ _ (w T μ h)).1).symm.trans (d3 χ x)
      rw [d2 (by rw [period_factor_eq_lower_blocks d1, lift_zero_blocks, ← fromBlocks_one, fromBlocks_add]; simp), one_pow, one_mul] at this
      rw [← this, ← mul_assoc, exists_galois_equivariant_injection, e S v y q, one_mul]
    obtain ⟨C, hC⟩ := (hf χ x).1.bdd μ₀ _ (hB _ _ h₀).1
    have q0 : 0 ≤ eventually_bounded_family_relation_of_mem_adjoin T₀ := h₀.1.2.2.det_pos.le
    refine ⟨m, (hf χ x).1.holo.differentiableOn.comp h_le_1636.differentiableOn fun T u => (P.exists_etale_solution_of_det_transform core_condition_22 u).imp fun μ h => (hB _ μ h).1,
      reindex_sigma_of_admissible, exists_uniform_projection_bound H G (K := C ^ 2 * eventually_bounded_family_relation_of_mem_adjoin T₀ ^ ((g + r + 1) * k) * ‖exists_galois_equivariant_injection m (-is_semisimple_ad_of_commuting T₀)‖ ^ 2) (by positivity) fun T u => ?_⟩
    have y : (is_semisimple_ad_of_commuting T₀ - is_semisimple_ad_of_commuting T).IsSymm := ((H.ad_cube_apply_eq_ad_apply g r).1 _ h₀.1).2.1.sub ((H.ad_cube_apply_eq_ad_apply g r).1 _ u).2.1
    obtain ⟨u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, -⟩ := H.homogeneous_triple_comparison u y
    obtain ⟨μ, h⟩ := P.exists_etale_solution_of_det_transform core_condition_22 u1
    obtain ⟨p, a, A, w⟩ := t2 _ μ h (by rw [triple_sub_one_mul_eq_zero, add_sub_cancel])
    have A' := A.map ofRealHom
    obtain ⟨d, z, d1, -, d2, d3⟩ := law _ μ _ _ T₀ h A' (w.symm ▸ h₀)
    have bracket_quadratic_form_le := period_determinant_transform u1.1 h₀.1.1 (by ext; simp) (SymplecticGroup.mem_iff'.1 A'.1) A'.2.1 d1
    rw [eventually_bounded_family_relation_of_mem_adjoin, mem_subfield_of_algebraic_sequence, ← eventually_bounded_family_relation_of_mem_adjoin] at bracket_quadratic_form_le
    have b := pow_le_pow_left₀ (norm_nonneg _) ((congrArg norm (d3 χ x)).symm.trans_le (hC a (t1 p a A))) 2
    have i : f χ (B T) = exists_galois_equivariant_injection m (-is_semisimple_ad_of_commuting T₀) * exists_galois_equivariant_injection m (is_semisimple_ad_of_commuting T) * f χ (B (T + idempotent_glue_mul g (is_semisimple_ad_of_commuting T₀ - is_semisimple_ad_of_commuting T))) := by
      rw [reindex_sigma_of_admissible T u _ y, ← mul_assoc, ← lift_character_mul, ← lift_character_mul, show -is_semisimple_ad_of_commuting T₀ + is_semisimple_ad_of_commuting T + (is_semisimple_ad_of_commuting T₀ - is_semisimple_ad_of_commuting T) = 0 by abel, equivariant_injection_zero, one_mul]
    rw [norm_mul, mul_pow, norm_pow, ← pow_mul, mul_comm k, pow_mul, ← norm_pow, d2, norm_pow, ← pow_mul, mul_assoc 2] at b
    rw [i, bracket_quadratic_form_le, norm_mul, norm_mul, mul_pow, mul_pow, mul_pow, ← pow_mul ‖d.det‖]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right b (show 0 ≤ eventually_bounded_family_relation_of_mem_adjoin T₀ ^ ((g + r + 1) * k) * ‖exists_galois_equivariant_injection m (-is_semisimple_ad_of_commuting T₀)‖ ^ 2 *
      ‖exists_galois_equivariant_injection m (is_semisimple_ad_of_commuting T)‖ ^ 2 by positivity)).trans_eq ?_) <;> ring
  obtain ⟨e, e0, theta_valuation_criterion⟩ := wt H st G.field_tower_polynomial_criterion (θ := is_admissible_matrix.co (g := g) (r := r) M) fun T u x => coeff_none_eq_eval evr_100 u x
  have w := period_function_pow monodromy_univ (d := 0) (Submodule.sum_mem (period_function_space_2 g M _ Set.univ) fun χ x =>
    (exists_nonarchimedean_approximation χ x).elim fun m h => h.analytic_sequence_of_auxiliary_hypotheses trivial) (2 * e)
  have := automorphy_of_proportional_coordinates evr_100 symplectic_comparison_of_auxiliary_bounds G combine_algebra_blocks w fun T u T' u' z hz => by
    obtain ⟨δ, x, rfl⟩ := combine_algebra_blocks.sep T u T' u' ⟨z, fun o => ((combine_algebra_blocks.off T' u').2 none).elim fun c q => q (by simp [hz, o]), hz⟩
    obtain ⟨a, b⟩ := (combine_algebra_blocks.mem δ).1 x
    obtain ⟨γ, m, A⟩ := im.2 δ x
    obtain ⟨μ, h⟩ := P.exists_etale_solution_of_det_transform core_condition_22 u
    obtain ⟨A', h'⟩ := h.arithmeticAction_1 H.exists_square_decomposition_of_quartic H.number_field_polynomial_data_2 A
    obtain ⟨d, y, d1, -, d2, d3⟩ := law T μ _ _ _ h A' h'
    obtain rfl : d = den δ.1 T := period_factor_eq_lower_blocks d1
    simp only [Pi.pow_apply, Finset.sum_apply]
    rw [Finset.sum_congr rfl fun χ q => ((hf χ q).1.inv γ m _ _ (hB _ _ h').1).symm.trans (d3 χ q), ← Finset.mul_sum, mul_pow,
      pow_mul z, theta_valuation_criterion δ a b T u z hz, ← pow_mul y, show k * (2 * e) = 2 * (k * e) by ring, pow_mul y, d2, ← pow_mul, ← pow_mul]
    congr 2; ring
  refine (congrArg (is_admissible_matrix.Closed_1 _ _) (Set.ext fun T => ?_)).mpr this
  simp only [Set.mem_setOf_eq, Pi.pow_apply, Finset.sum_apply, pow_eq_zero_iff (mul_ne_zero two_ne_zero e0.ne')]
  exact ⟨fun ⟨μ, h, z⟩ => ⟨h.1, (hF μ _ (hB T μ h).1).1 z⟩, fun ⟨u, z⟩ =>
    (P.exists_etale_solution_of_det_transform core_condition_22 u).imp fun μ h => ⟨h, (hF μ _ (hB T μ h).1).2 z⟩⟩

end ArithmeticMatrix.matrix_analytic_at

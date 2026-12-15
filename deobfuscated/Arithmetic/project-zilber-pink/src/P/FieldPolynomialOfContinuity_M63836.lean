import P.ValuationPowDegreeLeOfTotalDegreeLe_M39220
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.ExistsUniqueAlgebraicCoordinateData_M58312
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicLieComparison.Q
open Matrix finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.K finite_scale_index.L Filter Topology
open multivariate_polynomial_analytic_hypothesis (CommonFormallyEtaleHypersurfaceChart sum_sq_norm_inner_matrix_mul_vec_eq Ari_100 pairing_condition_of_abs_det_le)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses)
open analytic_on_complex_ball.P (intertwining_condition)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ}
variable [Fact p.Prime] {e : RationalMatrixAlgebraConditions D C p} {P : WittCoordinateLift e}
theorem field_polynomial_of_continuity (alg : alg_of_size_of_invariant_siegel_quot) (symplectic_comparison_of_auxiliary_bounds : bounded_relation_of_valuation_cover) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) : theta_field_polynomial_of_even_theta_integrality := fun red bounded_polynomial_projection _ _ exists_integral_commutator_expansion projective_realization_bound transform_polynomial_pair pr pos nb sum_109 ho pairing_eq_zero_of_weight_sum_ne_zero_1 D C g complexity_select_option => by
  obtain ⟨n₁, h, red⟩ := red D C g complexity_select_option
  obtain ⟨n₂, -, bounded_polynomial_projection⟩ := bounded_polynomial_projection D C g complexity_select_option
  obtain ⟨n₃, -, pos⟩ := pos D C g complexity_select_option
  obtain ⟨n₄, -, nb⟩ := nb D C g complexity_select_option
  obtain ⟨h_le_2987, -, sum_109⟩ := sum_109 D C g complexity_select_option
  obtain ⟨n, -, ho⟩ := ho D C g complexity_select_option
  refine ⟨4 * D.n ^ 2 + (2 + 2 * n) + (4 + n₁ + n₂ + n₃ + n₄ + h_le_2987), by omega,
    fun p _ e o c c₀ c₁ Y U t Λ P b γ ϱ N f h₁ Q Z Δ a c0 c1 adic_matrix_lifting_of_estimates G A B w zero_free_polydisc_iff_ring_bifiltration hb => ?_⟩
  obtain ⟨-, red, -⟩ := red p e o (by omega)
  obtain ⟨-, p1, p2⟩ := pos p e o (by omega)
  replace nb := nb p e o (by omega) Λ
  have h3 : 3 < p := by omega
  obtain ⟨h, m, -, -, mk⟩ := B.2.1
  obtain ⟨h_loc_24364, d⟩ := bounded_polynomial_projection p e o (by omega) Λ P h b 1 mk ⟨_, (inv_mem_and_mul_inv e.hH.1 m).1, (inv_mem_and_mul_inv e.hH.1 m).2.1.symm⟩ (one_mem _) (by
    rwa [inv_one, one_mul, Matrix.map_one _ (map_zero _) (map_one _), mul_one])
  have zero_dependent_over_transport := (nb P h_loc_24364).1
  rw [d, show e.C 1 = 1 from map_one e.K.subtype.mapMatrix] at zero_dependent_over_transport
  obtain ⟨v₁, u₁⟩ := zero_dependent_over_transport (lie_representation_of_analytic_parametrization (by omega) B)
  obtain ⟨V, V', v₂, v₃, g₃, finite_index_system_data, u₃, mv, norm_sq_mul_pow_le_sum_of_squares⟩ := adic_matrix_lifting_of_estimates.valuation_eq_one_and_power_bound N P h b h₁ Q Λ h_loc_24364 Δ mk zero_free_polydisc_iff_ring_bifiltration.y.1 (d.symm ▸ (mem_growth_group_and_core w).2) zero_free_polydisc_iff_ring_bifiltration.y.2
  obtain ⟨k, h_loc_2331, g₄, u₄⟩ := zero_free_polydisc_iff_ring_bifiltration.on
  have p1' : (1 : ℝ) < p := Nat.one_lt_cast.2 prod_vars_is_homogeneous.one_lt
  have p0 := one_pos.trans p1'
  have residue_comparison_coordinate_transform := pow_pos prod_vars_is_homogeneous.pos (N + 1) (M₀ := ℕ) (a := p)
  obtain ⟨r, tendsto_inv_pow_at_top_zero, r1, r2, add_le_mul_add_div⟩ : ∃ r, 0 < r ∧ c₀ * p ^ (N + 1) ≤ r ∧ c₁ ≤ r ∧ r * (a + 1) = c₀ * c₁ * (a + 1) * p ^ (N + 1) :=
    ⟨c₀ * p ^ (N + 1) * c₁, by positivity, Nat.le_mul_of_pos_right _ c1, Nat.le_mul_of_pos_left _ (by positivity), by ring⟩
  have le : ∀ s : ℝ, 0 < s → s ≤ r → (p : ℝ) ^ (-1 / s) ≤ p ^ (-1 / r : ℝ) := fun s a b => Real.rpow_le_rpow_of_exponent_le
    p1'.le (by rw [neg_div, neg_div, neg_le_neg_iff]; exact one_div_le_one_div_of_le a b)
  have on : ∀ {P : WittCoordinateLift e} {Δ : PowerSeriesFrobeniusLift Λ P} {ρ U v g}, Δ.power_series_evaluation_condition ρ U v g → ρ ≤ p ^ (-1 / r : ℝ) → Δ.power_series_evaluation_condition (p ^ (-1 / r : ℝ)) U v g :=
    fun u l => ⟨u.1, u.2.1, fun i => (u.2.2.1 i).trans l, Real.rpow_lt_one_of_one_lt_of_neg p1' (div_neg_of_neg_of_pos
      neg_one_lt_zero (Nat.cast_pos.2 tendsto_inv_pow_at_top_zero)), u.2.2.2.2⟩
  replace u₁ := on u₁ (by positivity)
  replace finite_index_system_data := on finite_index_system_data (le _ (by positivity) (by exact_mod_cast r1))
  replace u₃ := on u₃ (le _ (by positivity) (by exact_mod_cast r1))
  replace u₄ := on u₄ (le _ (by positivity) (by exact_mod_cast r2))
  have ρ := le 1 one_pos (Nat.one_le_cast.2 tendsto_inv_pow_at_top_zero)
  rw [div_one, Real.rpow_neg_one] at ρ
  have a₁ := lie_representation_data_of_decomposition (P := P) (B.1.symm ▸ one_mem_matrix_set)
  rw [B.1] at a₁
  have a₄ := lie_representation_data_of_decomposition k
  have number_field_pair_height := lie_compatible_of_small_range G.1
  obtain ⟨x, x1, ω, β₀, evr_100, blm_100, def_100, par_102⟩ := pairing_eq_zero_of_weight_sum_ne_zero_1 D p U t P.y (2 * N) Z.y _ k h3 G fun M l => by
    have cl := fun U y o => (symplectic_comparison_of_auxiliary_bounds D M _ _ _ l.1 l.2.1 (C.base M l.1 l.2.1).1 _).1
      (alg D M _ _ _ l.1 l.2.1 (C.base M l.1 l.2.1).1 U y o).1.1
    have exists_subst_hom_preserving_constant : ∀ S : Set (complex_coordinate_condition D.n ℝ), S ⊆ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) S := fun S z a => ⟨1, one_mem _, z, a, (analytic_on_complex_ball.P.one_matrix_action z).symm⟩
    obtain ⟨x, F, a₂⟩ := (p1 M _ P _ _ l (a₁ M)).2.1 V finite_index_system_data.1 finite_index_system_data.2.2.2.2.2.2.1
    obtain ⟨x', F', a₃⟩ := (p1 M _ Z _ _ l (a₄ M)).2.1 V' (((red _ _).2 ((red _ _).2 u₄.1).1).2.1 _ (.inl u₃.1))
      u₃.2.2.2.2.2.2.1
    obtain ⟨α, h_loc_8021, rfl, h_arg_8779⟩ := (p1 M _ V x F l a₂).2.2 _ V' _ x' F' mv a₃
    have s₂ := (p2 _ _ ((nb P h_loc_24364).2 _ V v₂ 1 finite_index_system_data).1).1 M _ _ _ a₂
    have q := (sum_109 p e o (by omega) M _ Λ P h_loc_24364 _ P v₁ 1 _ _ V v₂ 1 x F l ρ u₁ (a₁ M) finite_index_system_data a₂).1 _ (cl U _ number_field_pair_height)
    simp only [inv_one, Matrix.one_mul, mul_one] at q s₂ h_loc_8021
    obtain ⟨δ, h_le_8259, directional_and_weierstrass_derivations⟩ := exists_integral_commutator_expansion D _ F x s₂ Λ M U _ number_field_pair_height (q fun Z w l d => d.2.mono fun z a =>
      exists_subst_hom_preserving_constant _ ((transform_polynomial_pair D _ U t _ Λ _ (analytic_condition_of_polynomial_data B G A)).1 ⟨_, polynomial_subspace_smul_1 l z, a⟩))
    have s₃ := zero_free_polydisc_of_transform s₂ h_loc_8021.1 h_arg_8779
    obtain ⟨ist_101, ite_101, -⟩ := lie_compatible_arithmetic_action D D _ U _ (ordered_family_iso_of_weighted_pullback (weighted_pullback_comp h_loc_8021.1 (exists_intertwining_congruence_element h_le_8259))) number_field_pair_height
    obtain ⟨ε, h_loc_22067, z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := ((sum_109 p e o (by omega) M _ Λ Q Δ _ V' v₃ g₃ _ F' Z h_loc_2331 g₄ _ _ l ρ u₃ a₃ u₄ (a₄ M)).1 _ (cl _ _ ist_101)
      (fun W w l' t => (projective_realization_bound D _ F' _ s₃ Λ _ (inv_mem_and_mul_inv e.hH.1 u₃.2.2.2.2.1).1 (automorphism_and_bifiltration_1 s₃ ((p2 _ _ ((nb Q Δ).2 _ V' v₃ g₃ u₃).1).1
        M _ _ _ a₃)).2 W w l' t).mono fun z ⟨W, c, d⟩ => exists_subst_hom_preserving_constant _ (ite_101.le ((directional_and_weierstrass_derivations ⟨W, c, polydisc_transport d (exists_left_inverse_pullback h_loc_8021.1) (by
          rw [← h_arg_8779, Matrix.mul_assoc, ← K.matrix_lift_mul_2, mul_inv_eq_one_of_weighted_pullback h_loc_8021.1, K.transform_single_one, Matrix.mul_one])⟩).imp fun z a => ⟨a.1,
            (action_iff_mul_action _ _ z).trans (by rw [matrix_action_eq_arithmetic_action, a.2, ← action_iff_mul_action, mul_inv_eq_one_of_weighted_pullback h_loc_8021.1, trace_one_ne_zero_of_finite_extension])⟩))) 0 (fun _ => Z.y)
      (fun _ a => (a rfl).elim) ⟨by simp [ad_zero_2], .of_forall fun z => by
        rw [smul_zero]; exact (p2 _ _ ((nb Q Δ).2 _ Z h_loc_2331 g₄ u₄).1).1 M _ _ _ (a₄ M)⟩).self_of_nhds
    obtain ⟨z, unit_equation_ratio_height_le, rfl⟩ := ite_101.ge map_zeta_ratio_inv_action
    exact ⟨z, unit_equation_ratio_height_le, _, mul_mem_finite_place_sum prod_vars_is_homogeneous h_loc_8021 h_loc_22067 h_le_8259, by rw [determinant_product_equations_of_fintype, mul_assoc, action_iff_mul_action, matrix_action_eq_arithmetic_action]; rfl⟩
  have shifted_commutator_sandwich_eq_zero := inv_mul_of_mem_fiber h3 k.1
  refine ⟨x, x1, ω, _, Z.E * intermediate_field_of_polynomial_hypotheses β₀, mul_mem_matrix_set (inv_mem_matrix_set h3 k) (projection_mem_subgroup evr_100.1 (eqv_of_affine_relation three_pos (valuation_condition_iff_cartier_1.2 fun q => by
    rw [endpoint_order_one]; exact (valuation_condition_iff_cartier_1.1 evr_100.2 q).trans (valuation_condition_iff_cartier_1.1 k.2.1 q)))), def_100, ⟨β₀, evr_100.1, blm_100, by
      rw [inv_eq_right_inv (B := skew_adjoint_of_hermitian_contraction p β₀⁻¹ * Z.a) (by rw [mul_assoc, ← mul_assoc (skew_adjoint_of_hermitian_contraction p β₀), matrix_transform_mul_inverse evr_100.1, one_mul, shifted_commutator_sandwich_eq_zero]),
        ← mul_assoc, matrix_transform_mul_inverse evr_100.1, one_mul], rfl⟩, fun M l => ⟨(par_102 M l).1, fun E hE => ?_⟩⟩
  obtain ⟨⟨tez_100, -⟩, β, h_le_6287, h_le_977⟩ := par_102 M l
  have deformed_anticommutator := analytic_on_complex_ball.P.matrix_action_mem_of_maps_le (mem_congruence_image_iff.1 tez_100).1 x1.1
  generalize arithmeticAction_1 (ω M) x = z at h_le_977 deformed_anticommutator
  rw [← add_le_mul_add_div] at hE
  have t1 := Nat.le_mul_of_pos_right r a.succ_pos
  have t2 := (Nat.le_mul_of_pos_left _ c0).trans r1
  have matrix_submodule_bound_combined : ∀ i j, i ≤ (N + 1) * j → p ^ i ≤ (r * (a + 1)) ^ j := fun i j h =>
    (Nat.pow_le_pow_right prod_vars_is_homogeneous.pos h).trans ((pow_mul _ _ _).trans_le (Nat.pow_le_pow_left (t2.trans t1) j))
  have integral_base_of_positive_level := fun i h => (Nat.pow_le_pow_right (i := i) (tendsto_inv_pow_at_top_zero.trans_le t1) h).trans hE
  have e1 := (matrix_submodule_bound_combined (2 * N + 2 * N) 4 (by omega)).trans (integral_base_of_positive_level 4 (by omega))
  have e2 : (2 * (a + 1) : ℝ) ≤ E := by
    exact_mod_cast (Nat.mul_le_mul_right _ ((prod_vars_is_homogeneous.two_le.trans (Nat.le_self_pow N.succ_ne_zero p)).trans t2)).trans
      ((pow_one _).symm.trans_le (integral_base_of_positive_level 1 (by omega)))
  have spe_100 : ∀ i m : ℕ, i ≤ p ^ (2 * (2 * N) * D.n ^ 2) → (m / E * i : ℝ) ≤ m / (r ^ 2 * p ^ (n * (2 * N + 1))) := fun i m h => by
    rw [le_div_iff₀ (by positivity), mul_assoc, div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_of_le_one_right m.cast_nonneg (div_le_one_of_le₀ ?_ E.cast_nonneg)
    exact_mod_cast (Nat.mul_le_mul (h.trans (matrix_submodule_bound_combined _ (4 * D.n ^ 2) (by nlinarith))) (Nat.mul_le_mul (Nat.pow_le_pow_left t1 2)
      (matrix_submodule_bound_combined _ (2 * n) (by nlinarith)))).trans (by rw [← pow_add, ← pow_add]; exact integral_base_of_positive_level _ (by omega))
  have a0 := a.cast_nonneg (α := ℝ)
  refine ⟨fun κ m f F or => ?_, fun κ m f F or => ?_⟩
  · obtain ⟨α, a1, a2, a3, le_one_sub_inv_mul⟩ := mv
    obtain ⟨β', c1, c2⟩ := ho p e o (by omega) M _ _ Λ P Q h_loc_24364 Δ r _ a P V V' Z v₁ v₂ v₃ h_loc_2331 1 1 g₃ g₄ _ _ _ _ l tendsto_inv_pow_at_top_zero hb u₁ finite_index_system_data u₃ u₄
      ⟨α⁻¹, exists_left_inverse_pullback a1, by rw [a2, ← action_iff_mul_action, inv_mul_of_weighted_pullback a1, trace_one_ne_zero_of_finite_extension], by rw [a3, ← mul_assoc, pullback_factor_inv_mul a1, one_mul], by
        rw [← le_one_sub_inv_mul, Matrix.mul_assoc, ← K.matrix_lift_mul_2, mul_inv_eq_one_of_weighted_pullback a1, K.transform_single_one, Matrix.mul_one]⟩
      (fun i j => by rw [inv_one, one_mul]; exact (norm_sq_mul_pow_le_sum_of_squares i j).1) (a₁ M) (a₄ M) κ f m F or
    refine specializes_of_normalized_monomials l c1 h_le_6287 (by rw [one_mul, shifted_commutator_sandwich_eq_zero]) e1 deformed_anticommutator ((h_le_977 ▸ c2 :).trans (Real.rpow_le_rpow_of_exponent_le p1'.le ?_))
    have := spe_100 1 m (pow_pos prod_vars_is_homogeneous.pos _)
    rw [Nat.cast_one, mul_one] at this
    nlinarith [κ.cast_nonneg (α := ℝ)]
  have h_le_4920 : β⁻¹ ∈ finite_place_sum D (2 * N) M Z.a⁻¹ := ⟨exists_left_inverse_pullback h_le_6287.1, valuation_condition_iff_cartier_1.2 fun q => cartier_operator_sub_inverses (valuation_condition_iff_cartier_1.1 h_le_6287.2 q) (norm_nonneg _)
    (pullback_factor_inv_mul h_le_6287.1) (mul_inv_of_mem_fiber h3 k.1) (cartier_of_prime_power_pullback prod_vars_is_homogeneous (exists_left_inverse_pullback h_le_6287.1)) (K.cartier_operator_and_inv (inv_mem_matrix_set h3 k))⟩
  obtain ⟨i, Ψ, i0, ist_101, psi_middle_block, psi_right_coordinate⟩ := pr D C p e.v _ a M κ f _ l hb F ⟨_, h_le_4920⟩
  obtain ⟨β', c1, c2⟩ := ho p e o (by omega) M _ _ Λ Q P Δ h_loc_24364 r _ a Z V' V P h_loc_2331 v₃ v₂ v₁ g₄ g₃ 1 1 _ _ _ _ l tendsto_inv_pow_at_top_zero hb u₄ u₃ finite_index_system_data u₁ mv
    (fun i j => by rw [mul_one]; exact (norm_sq_mul_pow_le_sum_of_squares i j).2) (a₄ M) (a₁ M) _ Ψ m psi_middle_block (((psi_right_coordinate _ (h_le_977 ▸ h_le_6287.1.2.1.2 z deformed_anticommutator)).1 _ h_le_4920).2 m (by
      rwa [h_le_977, ← action_iff_mul_action, inv_mul_of_weighted_pullback h_le_6287.1, trace_one_ne_zero_of_finite_extension]))
  obtain ⟨β'', d1, d2⟩ := (psi_right_coordinate (trdeg_of_independent_coordinate_polynomials β' P.y) (c1.1.2.1.2 _ number_field_pair_height.1)).2
  refine specializes_of_normalized_monomials l d1 c1 (by rw [inv_one, mul_one, shifted_commutator_sandwich_eq_zero]) e1 number_field_pair_height.1 (le_of_pow_le_pow_left₀ i0.ne' (by positivity)
    ((d2.trans (mul_le_mul_of_nonneg_left c2 (by positivity))).trans ?_))
  rw [← Real.rpow_natCast, ← Real.rpow_add p0, ← Real.rpow_mul_natCast p0.le]
  refine Real.rpow_le_rpow_of_exponent_le p1'.le ?_
  push_cast
  nlinarith [spe_100 i m ist_101, mul_le_mul_of_nonneg_right e2 (mul_nonneg κ.cast_nonneg i.cast_nonneg)]
end finite_scale_index.PadicLieComparison.Q

import P.FiniteMatrixCondition_M19929
import P.MatrixFieldConditionHolds_M57956
import P.PolynomialMatrixCriterion_M49751
import P.PowerBasisDifferentBound_M17474

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.finite_place_chordal_distance_properties
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra


theorem matrix_condition_of_trace (count_le_succ_height_mul_pi : lie_trace_nondegeneracy) (lift_of_bounded_product : PolynomialMatrix_4.arithmetic_analytic_condition_1) : finite_matrix_condition_3 := by
  intro g c c0 R₀ hR hκ hcR
  obtain ⟨C, A, evr_100, hA, lift_of_bounded_product⟩ : ∃ (C : ℝ) (A : ℕ), A ≤ PolynomialMatrix_4.E 12 R₀ ∧ C ≤ A ∧ PolynomialMatrix_4.matrix_transform_bounds g c C :=
    ⟨_, _, le_rfl, le_rfl, lift_of_bounded_product g c R₀ hR hκ c0 hcR⟩
  obtain ⟨a, blm_100, map_zeta_ratio_inv_action⟩ := MatrixSubmoduleGeometry.Z.matrix_field_condition_holds_1 (power_series_order_ideal g) _ (hR.E 1) (PolynomialMatrix_4.card_order_ideal_le hR hκ)
  rw [PolynomialMatrix_4.exp_iterate_add] at blm_100
  refine ⟨A + 2 + a, PolynomialMatrix_4.con_101 (k := 12) hR (by have := PolynomialMatrix_4.up (k := 12) blm_100; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | exact PolynomialMatrix_4.abs_le_iterate.exists_sqrt_congr_or_neg (by with_reducible assumption) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters), fun 𝔩 τ h => ⟨fun N hr hd => ?_, fun X first_variable_not_mem_ideal hs => ?_⟩⟩
  · obtain ⟨v, wed_100, complex_coordinate_components⟩ := lift_of_bounded_product 𝔩 τ N hr h hd
    have is_compatible_lie_extension : (N : ℚ) ≠ 0 := by exact_mod_cast hd.1.ne'
    have e : ∀ i j a b, (N : ℚ) * ((N : ℚ)⁻¹ • MatrixSubmoduleGeometry.exists_ball_eventually_regular (MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le v)) (single i j 1) a b = v (a, b) (i, j) := by
      intro i j a b
      simp [MatrixSubmoduleGeometry.exists_ball_eventually_regular, MatrixSubmoduleGeometry.valuation_nat_eq_one_of_comap_eq, MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le, mulVec, dotProduct, Fintype.sum_prod_type, single, ite_and, is_compatible_lie_extension,
        -Fintype.sum_sum_type]
    refine MatrixSubmoduleGeometry.matrix_coordinate_transfer (C := 𝔩.toSubmodule) hd.1 (fun x => Submodule.smul_mem _ _ ?_) (fun x hx => ?_)
      (fun i j a b => ?_) fun i j a b => ⟨_, e i j a b⟩
    · rw [MatrixSubmoduleGeometry.expand_linear_polynomial_difference]
      refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      rw [← MatrixSubmoduleGeometry.map_matrix_unit, ← MatrixSubmoduleGeometry.map_matrix_action]
      exact (complex_coordinate_components _).1
    · obtain ⟨e, z, e0, hz⟩ := MatrixSubmoduleGeometry.exists_common_denominator_of_transcendental x
      have : (N : ℚ) • MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le z = MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le (MatrixSubmoduleGeometry.exists_ball_eventually_regular v z) := sub_eq_zero.1 (eq_zero_of_residue_pairings count_le_succ_height_mul_pi h _
        (sub_mem (𝔩.smul_mem _ (hz ▸ 𝔩.smul_mem _ hx)) (complex_coordinate_components z).1) (complex_coordinate_components z).2)
      rw [MatrixSubmoduleGeometry.map_matrix_action, ← hz, map_smul, smul_comm] at this
      rw [LinearMap.smul_apply, ← smul_right_injective _ (show (e : ℚ) ≠ 0 by positivity) this, inv_smul_smul₀ is_compatible_lie_extension]
    · have p2 : (2 : ℝ) ≤ N + 2 := by simp
      rw [← Nat.abs_cast N, ← abs_mul, Nat.abs_cast, ← Rat.cast_natCast N, ← Rat.cast_mul, e, Rat.cast_intCast,
        Rat.cast_natCast]
      refine (wed_100 _ _).trans (le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _)))
      rw [pow_add]
      exact mul_le_mul (hA.trans (MatrixSubmoduleGeometry.nat_cast_le_pow_of_two_le_1 p2 A)) (by gcongr; linarith) (by positivity) (by positivity)
  · obtain ⟨N, h1, h2⟩ := (map_zeta_ratio_inv_action 𝔩.toSubmodule X first_variable_not_mem_ideal hs).2 (eq_zero_of_residue_pairings count_le_succ_height_mul_pi h)
    exact ⟨N, h1, h2.trans (pow_le_pow_right₀ (by linarith) (by omega))⟩

theorem arithmetic_point_entry_bound (f2 : MatrixSubmoduleGeometry.joint_observable_filtration) {g M R₀ : ℕ} (G : PolynomialMatrix_4.Num_100 g M R₀) : ∃ C : ℝ, C ≤ PolynomialMatrix_4.E 3 R₀ ∧ ∀ (τ : WittCoordinateLift g) k η,
    Med_100 (1 / N.dist_le_of_rare_residue_error g) τ → GeneratedFunctionAlgebra M k τ → arithmetic_point_condition M k τ η → ∀ i j, |complex_of_rooted_direction_system τ i j| ≤ C * ((Module.finrank ℚ k + 1) * η + 1) := by
  obtain ⟨hR, hκ⟩ := PolynomialMatrix_4.prime_power_window_bounds G
  obtain ⟨c, C, δ, aeval_tower_eq_eval_map, c0, hcR, B, -, C0, δ0, evr_100, blm_100, def_100, par_102, de⟩ := PolynomialMatrix_4.exists_bounded_period_parameters G
  rw [← aeval_tower_eq_eval_map]
  obtain ⟨c', auxiliary_height_bound, c1, determinant_product_equations_of_pos⟩ := polynomial_matrix_criterion_2 g c c0 R₀ hR hκ hcR
  refine ⟨1 / c' + (|Real.log C - (4 ^ g : ℕ) * Real.log δ| + (4 ^ g : ℕ)) / δ / c, PolynomialMatrix_4.le_succ_iterate_of_abs_le (k := 2) hR (by
    have := PolynomialMatrix_4.le_iterated_bound 2 evr_100; have := PolynomialMatrix_4.le_iterated_bound 2 blm_100; have := PolynomialMatrix_4.le_iterated_bound 2 def_100; have := PolynomialMatrix_4.le_iterated_bound 2 par_102
    have := PolynomialMatrix_4.le_iterated_bound 2 hcR; have := PolynomialMatrix_4.exists_alg_hom_of_relations 2 hκ; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | exact PolynomialMatrix_4.abs_le_iterate.exists_sqrt_congr_or_neg (by with_reducible assumption) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters),
    fun τ k η hr hk ⟨eta_pos, s, s0, hs⟩ i j => ?_⟩
  clear evr_100 blm_100 def_100 par_102 auxiliary_height_bound hcR hκ hR aeval_tower_eq_eval_map G
  obtain ⟨⟨l, hl⟩, -, de⟩ := de τ hr
  obtain ⟨T, hT, adjoint_relation_of_local_coordinates⟩ := B.exists_bounded_eliminant_of_invariant_family τ hk.1
  have := hk.2.1
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η := by positivity
  have h1 : ∀ i ∈ T, δ * Real.exp (-((Module.finrank ℚ k + 1) * η)) ≤ ‖number_field_evaluation_estimate M τ i‖ := fun i hi => by
    have a := f2 k _ η (hs i).1 (mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 adjoint_relation_of_local_coordinates i hi)) eta_pos (hs i).2.1 (hs i).2.2
    have b : ‖s * number_field_evaluation_estimate M τ l‖ ≤ _ := (hs l).2.2 (RingEquiv.refl ℂ)
    rw [norm_mul] at a b
    rw [add_one_mul, neg_add', Real.exp_sub, ← mul_div_assoc, div_le_iff₀ (Real.exp_pos η)]
    calc _ ≤ ‖number_field_evaluation_estimate M τ l‖ * (‖s‖ * ‖number_field_evaluation_estimate M τ i‖) := mul_le_mul hl a (Real.exp_pos _).le (norm_nonneg _)
      _ = ‖number_field_evaluation_estimate M τ i‖ * (‖s‖ * ‖number_field_evaluation_estimate M τ l‖) := by ring
      _ ≤ _ := by gcongr
  generalize (Module.finrank ℚ k + 1) * η = x at x0 h1 ⊢
  have h2 := (Finset.prod_le_prod₀ (fun _ _ => by positivity) h1).trans ((norm_prod _ _).symm.trans_le (de T hT))
  rw [Finset.prod_const, B.card T hT] at h2
  have C0 : 0 < C := (mul_pos_iff_of_pos_right (Real.exp_pos _)).1 (lt_of_lt_of_le (by positivity) h2)
  replace h2 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow, Real.log_mul δ0.ne' (Real.exp_ne_zero _), Real.log_mul C0.ne' (Real.exp_ne_zero _), Real.log_exp,
    Real.log_exp] at h2
  have frame_residual := fun i (_ : i ∈ Finset.univ) => c0.le.trans (hr.2.1 i)
  have h3 : |aeval_zero_of_universal_vanishing (τ.map im) i j| ≤ (∑ i, (τ i i).im) / c := by
    have := div_nonneg (Finset.sum_nonneg frame_residual) c0.le
    obtain i | i := i <;> obtain j | j := j
    exacts [abs_zero.trans_le this, (le_div_iff₀' c0).2 ((hr.2.2.1 i j).trans
      (Finset.single_le_sum frame_residual (Finset.mem_univ i))), abs_zero.trans_le this, abs_zero.trans_le this]
  have h4 := (le_div_iff₀' c1).2 ((determinant_product_equations_of_pos τ hr).2 i j)
  have h5 := abs_sub (complex_of_rooted_direction_system τ i j + aeval_zero_of_universal_vanishing (τ.map im) i j) (aeval_zero_of_universal_vanishing (τ.map im) i j)
  rw [add_sub_cancel_right] at h5
  rw [add_mul]
  refine h5.trans (add_le_add (h4.trans (le_mul_of_one_le_right (by positivity) (by linarith))) (h3.trans ?_))
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  gcongr
  rw [le_div_iff₀' δ0]
  nlinarith [le_abs_self (Real.log C - (4 ^ g : ℕ) * Real.log δ), Nat.cast_nonneg (α := ℝ) (4 ^ g),
    mul_nonneg (abs_nonneg (Real.log C - (4 ^ g : ℕ) * Real.log δ)) x0]

theorem modular_condition_of_joint_filtration (f2 : MatrixSubmoduleGeometry.joint_observable_filtration) : PolynomialMatrix_4.analytic_height_condition := fun _ _ _ G τ k η h1 h2 h3 i j =>
  let ⟨_, b, H⟩ := arithmetic_point_entry_bound f2 G
  (H τ k η h1 h2 h3 i j).trans (mul_le_mul_of_nonneg_right (PolynomialMatrix_4.le_exp_bound_of_le b) (by have := h3.1; positivity))

theorem nat_le_pow_of_real_bound (a d N : ℕ) (h : (N : ℝ) ≤ (d * Real.log (3 * N) + 2) ^ a) :
    N ≤ (d + 2) ^ ((2 + (2 * (a + 1) + 1) * (a + 1)) * 2) := by
  obtain rfl | is_compatible_lie_extension := N.eq_zero_or_pos
  · exact Nat.zero_le _
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast is_compatible_lie_extension
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, hy⟩ : ∃ y : ℝ, 1 ≤ y ∧ y ^ (2 * (a + 1)) = 3 * N :=
    ⟨_, Real.one_le_rpow (by linarith) (by positivity), Real.rpow_inv_natCast_pow (by positivity) (by omega)⟩
  have analytic_at_of_local_condition := Real.log_nonneg mixed_anticommutator_eq_scaled_delta
  have l1 := Real.log_le_self (zero_le_one.trans mixed_anticommutator_eq_scaled_delta)
  have p2 : (2 : ℝ) ≤ d + 2 := by linarith
  have m1 := MatrixSubmoduleGeometry.nat_cast_le_pow_of_two_le_1 p2 (2 * (a + 1))
  have dot_product_singleton_words : (1 : ℝ) ≤ (2 * (a + 1) : ℕ) := by exact_mod_cast (by omega)
  rw [← hy, Real.log_pow] at h
  have h1 : d * ((2 * (a + 1) : ℕ) * Real.log y) + 2 ≤ (d + 2) ^ (2 * (a + 1) + 1) * y := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m1 (by linarith)) (by linarith))
    generalize ((2 * (a + 1) : ℕ) : ℝ) = m at dot_product_singleton_words
    nlinarith [mul_le_mul_of_nonneg_left l1 (mul_nonneg d0 (zero_le_one.trans dot_product_singleton_words)), one_le_mul_of_one_le_of_one_le dot_product_singleton_words mixed_anticommutator_eq_scaled_delta]
  replace h := h.trans ((pow_le_pow_right₀ (by nlinarith [mul_nonneg d0 (mul_nonneg (zero_le_one.trans dot_product_singleton_words) analytic_at_of_local_condition)])
    a.le_succ).trans (pow_le_pow_left₀ (by positivity) h1 _))
  rw [mul_pow, ← pow_mul] at h
  rw [pow_mul'] at hy
  have h2 : y ^ (a + 1) ≤ (d + 2) ^ (2 + (2 * (a + 1) + 1) * (a + 1)) := by
    refine le_of_mul_le_mul_right ?_ (show 0 < y ^ (a + 1) by positivity)
    rw [← sq, hy, pow_add, mul_assoc]
    exact mul_le_mul (by nlinarith) h (by linarith) (by positivity)
  exact_mod_cast (show (N : ℝ) ≤ _ by linarith).trans (hy.symm.trans_le (pow_le_pow_mul_of_le_pow_1 (by positivity) h2 2))

open MatrixSubmoduleGeometry in
theorem equivariant_coordinate_lift (le_one_sub_inv_mul : height_condition) (d : integral_extension_condition_3) (c2 : MatrixSubmoduleGeometry.automorphic_period_and_dual_lattice_laws) {g M : ℕ} {c' : ℝ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} (hM : 0 < M) (number_field_polynomial_data_2 : 4 ∣ M)
    (B : Base g M c' 𝒯) (a1 : level_action_with_cyclotomic_multiplier g M) (τ : WittCoordinateLift g) (k : Equ_100) (σ : ℂ ≃+* ℂ) (hk : GeneratedFunctionAlgebra M k τ) (hσ : bou_100 k σ) :
    ∃ u, GaloisLevelCompatibility σ τ τ u ∧ (SiegelGeometry.congruent_at_prime 4 (u 4) 1 ∨ SiegelGeometry.congruent_at_prime 4 (u 4) (-1)) := by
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
    obtain ⟨m, hm⟩ := congruent_iff_eq_add_smul.1 u1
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
  have analytic_complexity_bound : 4 ∣ 2 * M ^ 2 := (number_field_polynomial_data_2.pow two_ne_zero).mul_left 2
  have u4 := (congruent_iff_reduction_eq_1.1 (mk.cyclotomic_exponents_compatible 4 _ (by positivity) analytic_complexity_bound)).trans (congruent_iff_reduction_eq_1.1 (congruent_of_dvd analytic_complexity_bound u1))
  refine ⟨_, (le_one_sub_inv_mul g).1 σ _ _ _ _ _ _ mk ((le_one_sub_inv_mul g).2 γ τ' mk.tgt h_loc_13857), ?_⟩
  simpa only [congruent_iff_reduction_eq_1, map_mul, u4, map_one, mul_one] using h_loc_13857

end SiegelGeometry.finite_place_chordal_distance_properties

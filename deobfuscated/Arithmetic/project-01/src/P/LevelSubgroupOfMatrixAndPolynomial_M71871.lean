import P.InverseActionAction_M10726
import P.IntegralPolynomialHypothesisOfAuxCondi_M09995
import P.ComplexStructureFactorIdentities_M98114

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.finite_place_chordal_distance_properties
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem eq_zero_of_residue_pairings (count_le_succ_height_mul_pi : lie_trace_nondegeneracy) {𝔩 : Lie g} {τ : WittCoordinateLift g} (h : lie_subspace_compatible 𝔩 τ) : MatrixSubmoduleGeometry.rational_matrix_set_condition (optional_place_transition 𝔩) := fun x hx H =>
  MatrixSubmoduleGeometry.mul_add_eq_iff_of_lt (((count_le_succ_height_mul_pi g 𝔩 τ h).2.1 _ (Submodule.subset_span ⟨x, hx, rfl⟩) fun Z int_109 =>
    (MatrixSubmoduleGeometry.mem_real_span_of_rational_projections 𝔩.toSubmodule Z).1 int_109 x H).trans MatrixSubmoduleGeometry.rational_matrix_to_real_1.map_zero.symm)

theorem determinant_bounds_of_local_subgroups (count_le_succ_height_mul_pi : lie_trace_nondegeneracy) (lift_of_bounded_product : unlikely_intersection_height_bound) (map_zeta_ratio_inv_action : MatrixSubmoduleGeometry.rational_matrix_subspace_power_bounds) : valuation_normalization_condition := by
  intro g c c0
  obtain ⟨C, lift_of_bounded_product⟩ := lift_of_bounded_product g c c0
  obtain ⟨a, map_zeta_ratio_inv_action⟩ := map_zeta_ratio_inv_action (power_series_order_ideal g)
  obtain ⟨A, hA⟩ := exists_nat_ge C
  refine ⟨A + 2 + a, fun 𝔩 τ h => ⟨fun N hr hd => ?_, fun X first_variable_not_mem_ideal hs => ?_⟩⟩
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

theorem ex_one_div_is_primitive_root {n : ℕ} (h : 0 < n) : IsPrimitiveRoot (ex (1 / n)) n := by
  convert isPrimitiveRoot_exp n h.ne' using 1
  rw [ex, mul_one_div]

theorem exponential_is_primitive_root {M : ℕ} (h : 0 < M) : IsPrimitiveRoot (ex (1 / (8 * M ^ 2))) (8 * M ^ 2) := by
  exact_mod_cast ex_one_div_is_primitive_root (n := 8 * M ^ 2) (by positivity)

theorem root_eq_zero_or_mem {M : ℕ} (h : 0 < M) {k : Equ_100} (hk : ex (1 / (8 * M ^ 2)) ∈ k) {z : ℂ} (hz : z ^ (8 * M ^ 2) = 1) :
    z ∈ k := by
  have : NeZero (8 * M ^ 2) := ⟨by positivity⟩
  obtain ⟨i, -, rfl⟩ := (exponential_is_primitive_root h).eq_pow_of_pow_eq_one hz
  exact pow_mem hk i

theorem exists_block_matrix_preimage (γ : GermExpressionBound g) (Y : upper_half_plane_relation g ℚ) : ∃ A, exists_derivation_over_algebraic_extension γ.1 * A * (exists_derivation_over_algebraic_extension γ.1)⁻¹ = Y := by
  have exists_uniform_adjoint_residual_bound : exists_derivation_over_algebraic_extension γ.1 * exists_derivation_over_algebraic_extension γ⁻¹.1 = 1 := mul_eq_one_comm.1 (inverse_matrix_mul_self γ)
  exact ⟨exists_derivation_over_algebraic_extension γ⁻¹.1 * Y * exists_derivation_over_algebraic_extension γ.1, by
    rw [inv_eq_right_inv exists_uniform_adjoint_residual_bound, ← mul_assoc, ← mul_assoc, exists_uniform_adjoint_residual_bound, one_mul, mul_assoc, exists_uniform_adjoint_residual_bound, mul_one]⟩

theorem local_matrix_data_mul_1 (γ : GermExpressionBound g) (A B : upper_half_plane_relation g ℚ) : exists_derivation_over_algebraic_extension γ.1 * A * (exists_derivation_over_algebraic_extension γ.1)⁻¹ * (exists_derivation_over_algebraic_extension γ.1 * B * (exists_derivation_over_algebraic_extension γ.1)⁻¹) =
    exists_derivation_over_algebraic_extension γ.1 * (A * B) * (exists_derivation_over_algebraic_extension γ.1)⁻¹ := by
  rw [inv_eq_left_inv (inverse_matrix_mul_self γ)]
  simp only [mul_assoc]
  rw [← mul_assoc (exists_derivation_over_algebraic_extension γ⁻¹.1), inverse_matrix_mul_self, one_mul]

theorem level_subgroup_of_matrix_and_polynomial (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (lie_compatible_arithmetic_action : continuous_polynomial_condition_36) : level_subgroup := by
  intro g γ τ
  have sp := ((exists_square_decomposition_of_quartic g).2.1 γ).1
  refine ⟨fun N ⟨𝔥, ⟨a, exists_integral_commutator_expansion⟩, D⟩ => ?_, fun M c 𝒯 k B hM hk => ?_⟩
  · obtain ⟨e1, e2, spe_100⟩ := lie_compatible_arithmetic_action g _ sp
    obtain ⟨h_arg_9587, exists_alg_equiv_of_fixed_values⟩ := e1 𝔥
    rw [(exists_square_decomposition_of_quartic g).1]
    refine ⟨h_arg_9587, ⟨((spe_100 _ _ exists_alg_equiv_of_fixed_values).2.2 τ a.1).2.2.1 a, fun A hA B hB => ?_⟩, (spe_100 _ _ exists_alg_equiv_of_fixed_values).2.1 γ rfl N D⟩
    obtain ⟨A, rfl⟩ := exists_block_matrix_preimage γ A
    obtain ⟨B, rfl⟩ := exists_block_matrix_preimage γ B
    rw [local_matrix_data_mul_1, local_matrix_data_mul_1, ← sub_mul, ← mul_sub]
    exact ((e2 τ a.1).1 _).1 (exists_integral_commutator_expansion A ((exists_alg_equiv_of_fixed_values A).2 hA) B ((exists_alg_equiv_of_fixed_values B).2 hB))
  obtain ⟨π, ζ, map_zeta_ratio_inv_action, -, h⟩ := B.mono γ
  obtain ⟨s, s1, h⟩ := h τ hk.1
  have s0 : s ≠ 0 := by
    rintro rfl
    exact pow_ne_zero _ (((exists_square_decomposition_of_quartic g).2.1 γ).2 τ hk.1).1 (s1.symm.trans (zero_pow (by positivity)))
  have rational_box_approximation_of_definable_1 := fun i => root_eq_zero_or_mem hM hk.2.2.1 (map_zeta_ratio_inv_action i)
  refine ⟨⟨(exists_square_decomposition_of_quartic g).1 _ _ ▸ (((exists_square_decomposition_of_quartic g).2.2.2 _ sp).2 τ hk.1).1, hk.2.1, hk.2.2.1, π.surjective.forall₂.2 fun i j => ?_⟩,
    fun η ⟨eta_pos, t, t0, ht⟩ => ⟨eta_pos, t / s, div_ne_zero t0 s0, π.surjective.forall.2 fun i => ?_⟩⟩
  · rw [tangent_minor_cross_identity, h, h, mul_div_mul_comm, mul_div_mul_left _ _ s0]
    exact mul_mem (div_mem (rational_box_approximation_of_definable_1 j) (rational_box_approximation_of_definable_1 i)) (hk.2.2.2 i j)
  · rw [h, show t / s * (s * ζ i * number_field_evaluation_estimate M τ i) = ζ i * (t * number_field_evaluation_estimate M τ i) by field_simp]
    refine ⟨mul_mem (rational_box_approximation_of_definable_1 i) (ht i).1, (IsIntegral.of_pow (by positivity) (map_zeta_ratio_inv_action i ▸ isIntegral_one)).mul (ht i).2.1,
      fun σ => ?_⟩
    rw [map_mul, norm_mul, norm_eq_one_of_pow_eq_one (n := 8 * M ^ 2) (by rw [← map_pow, map_zeta_ratio_inv_action, map_one])
      (by positivity), one_mul]
    exact (ht i).2.2 σ

theorem polynomial_bound_of_joint_filtration (determinant_product_equations_of_pos : binary_relation_polynomials) (f2 : MatrixSubmoduleGeometry.joint_observable_filtration) : bounded_integral_relation_of_rational := by
  intro g M c 𝒯 B c0
  obtain ⟨c', c1, determinant_product_equations_of_pos⟩ := determinant_product_equations_of_pos g c c0
  obtain ⟨C, δ, δ0, de⟩ := B.decay
  refine ⟨1 / c' + (|Real.log C - (4 ^ g : ℕ) * Real.log δ| + (4 ^ g : ℕ)) / δ / c,
    fun τ k η hr hk ⟨eta_pos, s, s0, hs⟩ i j => ?_⟩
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

open IntermediateField in
theorem local_valuation_bound_holds_2 : valuation_esymm_at_threshold_card := by
  refine ⟨fun g M d τ hM hτ ⟨L, fL, inst_normalized_inverse_data_linear, hL⟩ => ⟨Module.finrank_pos.trans_le inst_normalized_inverse_data_linear, ?_⟩, fun a =>
    ⟨(2 + (2 * (a + 1) + 1) * (a + 1)) * 2, fun d N h => ?_⟩⟩
  · let k : Equ_100 := L.toSubfield.toIntermediateField fun q => SubfieldClass.ratCast_mem _ q
    have e : Module.finrank ℚ k = Module.finrank (⊥ : Subfield ℂ) L := Algebra.finrank_eq_of_equiv_equiv
      (.ofBijective (Rat.castHom (⊥ : Subfield ℂ)) ⟨RingHom.injective _, fun x => by
        obtain ⟨q, hq⟩ := (bot_le (a := (Rat.castHom ℂ).fieldRange)) x.2
        exact ⟨q, Subtype.ext (by simpa using hq)⟩⟩) (.refl _) (Subsingleton.elim _ _)
    have : FiniteDimensional ℚ k := Module.finite_of_finrank_pos (e ▸ Module.finrank_pos)
    have z := exponential_is_primitive_root hM
    have sum_imaginary_smul_eq : IsIntegral ℚ _ := (z.isIntegral (by positivity)).tower_top
    have := adjoin.finiteDimensional sum_imaginary_smul_eq
    refine ⟨ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k, ⟨hτ, inferInstance, le_sup_left (b := k) (mem_adjoin_simple_self _ _),
      fun i j => le_sup_right (b := k) (hL i j)⟩, (finrank_sup_le _ _).trans (Nat.mul_le_mul ?_ (e ▸ inst_normalized_inverse_data_linear))⟩
    rw [adjoin.finrank sum_imaginary_smul_eq, ← Polynomial.cyclotomic_eq_minpoly_rat z (by positivity), Polynomial.natDegree_cyclotomic]
    exact Nat.totient_le _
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

end SiegelGeometry.finite_place_chordal_distance_properties

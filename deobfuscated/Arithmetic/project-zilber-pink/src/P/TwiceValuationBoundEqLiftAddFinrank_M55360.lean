import P.BlockMemLieAlgebraIff_M96101

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.scalar_extension_property
open Matrix Complex SiegelGeometry is_admissible_matrix.period_coordinate_list Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {𝔩 : Lie (g + r)} {𝔥 : Lie g} {B : Submodule ℚ (is_projective_tensor_power g r ℚ)} {L : Sub r} {T T' : WittCoordinateLift (g + r)}
variable (l1 : coefficientNorm_1) (m1 : block_coordinate_linearity_and_recovery) (number_field_polynomial_data_2 : upper_half_plane_action_laws) (hT : T ∈ theta_coordinate_value_pow_four_transform g r)
include l1 m1 number_field_polynomial_data_2 hT

theorem twice_valuation_bound_eq_lift_add_finrank (base_le_threshold : PadicLieComparison) (hd : PairedRepresentationBounds 𝔩 𝔥 B L) (hn : lie_subspace_compatible 𝔩 T) :
    2 * dyadic_quadratic_valuation_bound 𝔩 T = 2 * SiegelGeometry.dyadic_quadratic_valuation_bound 𝔥 (local_component_lifting T) + finrank ℚ B + 2 * finrank ℚ L := by
  have h := compatible_lie_extension_of_subspace l1 m1 number_field_polynomial_data_2 hT hd hn
  have ge := iterated_bracket_identity (number_field_polynomial_data_2 g r T hT).1
  obtain ⟨deriv_eq_sub_base_value, h_arg_8489, -⟩ := (l1 g).1 (local_component_lifting T) hT.2
  have ana_103 : ∀ a, a ∈ dist_le_of_approximates_linear (local_component_lifting T) ↔ complex_of_rooted_direction_system (local_component_lifting T) * a + a * complex_of_rooted_direction_system (local_component_lifting T) = 0 := fun a => .rfl
  have conjugate_projection_add : ∀ a, complex_of_rooted_direction_system (local_component_lifting T) * a - a * complex_of_rooted_direction_system (local_component_lifting T) ∈ dist_le_of_approximates_linear (local_component_lifting T) := fun a => (ana_103 _).2 (by
    rw [mul_sub, sub_mul, ← mul_assoc, deriv_eq_sub_base_value, mul_assoc a, deriv_eq_sub_base_value]; noncomm_ring)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (↥(derivation_residue_set 𝔥 ⊓ dist_le_of_approximates_linear (local_component_lifting T)) × extend_matrix_subspace ℝ B × extend_matrix_subspace ℂ L) →ₗ[ℝ] WittCoordinateLift (g + r),
      ∀ x, Φ x = integral_matrix_of_top_bound T (bounded_aeval_of_common_denominator 0 (exists_nonzero_twisted_power_sum x.1.1) (exists_nonzero_twisted_power_sum x.2.1.1) x.2.2.1) :=
    ⟨⟨⟨fun x => integral_matrix_of_top_bound T (bounded_aeval_of_common_denominator 0 (exists_nonzero_twisted_power_sum x.1.1) (exists_nonzero_twisted_power_sum x.2.1.1) x.2.2.1), fun x y => by
      rw [← map_add, block_matrix_add _ _ _ _ _ _ _ _ m1, add_zero]; congr 2 <;> ext <;> simp [exists_nonzero_twisted_power_sum]⟩, fun t x => by
      rw [RingHom.id_apply, ← Complex.coe_smul, ← map_smul, smul_bounded_aeval _ _ _ _ _ m1, mul_zero]
      refine congrArg (integral_matrix_of_top_bound T) ?_
      congr 1 <;> ext <;> simp [exists_nonzero_twisted_power_sum]⟩, fun _ => rfl⟩
  have inj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun ⟨⟨a, a1, a2⟩, ⟨b, hb⟩, ⟨S, hS⟩⟩ e => by
    have e1 := (ge _).2 ((hΦ _).symm.trans e)
    have uniform_bound_self_adjoint_integral_matrix := specialization_of_upper_half_plane h.1.2.1 a1
    obtain rfl : a = 0 := by
      obtain ⟨X, Y, e2⟩ := complex_scalar_evaluation_estimate l1 m1 number_field_polynomial_data_2 hT 0 uniform_bound_self_adjoint_integral_matrix (exists_nonzero_twisted_power_sum b) S
      obtain ⟨X', Y', spe_100⟩ := complex_scalar_evaluation_estimate l1 m1 number_field_polynomial_data_2 hT 0 (commutator_mem_chart h_arg_8489 uniform_bound_self_adjoint_integral_matrix) X Y
      rw [e2, spe_100, smul_bounded_aeval _ _ _ _ _ m1, parameters_eq_of_evaluation_eq _ _ _ _ _ _ _ _ m1] at e1
      have finite_prime_condition_of_max_valuation_diff : complex_of_rooted_direction_system (local_component_lifting T) * a - a * complex_of_rooted_direction_system (local_component_lifting T) = 0 := by
        ext i j
        simpa [exists_nonzero_twisted_power_sum, -ofReal_sub, -Matrix.sub_apply] using congrArg (fun M => (M i j).im) e1.2.1
      have integral_polynomial_hypothesis_of_aux_conditions : (2 : ℝ) • (complex_of_rooted_direction_system (local_component_lifting T) * (complex_of_rooted_direction_system (local_component_lifting T) * a)) = 0 := by
        rw [two_smul, ← mul_add, ← mul_zero (complex_of_rooted_direction_system (local_component_lifting T)), ← (ana_103 a).1 a2, ← sub_eq_zero.1 finite_prime_condition_of_max_valuation_diff]
      simpa [← mul_assoc, deriv_eq_sub_base_value] using integral_polynomial_hypothesis_of_aux_conditions
    have k : ∀ (b : is_projective_tensor_power g r ℂ) (S : IteratedIdealBounds r ℂ), ⁅transfer_invariant_valuation_predicate T, bounded_aeval_of_common_denominator 0 0 b S⁆ = bounded_aeval_of_common_denominator 0 0 (exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T)) * b - I • b)
        (bilinear_operation_bound (I • exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T) - exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T) * elliptic_quotient_parameter T)) b - (2 * I) • S) := fun b S => by
      rw [(number_field_polynomial_data_2 g r T hT).2.2.1, block_matrix_commutator _ _ _ _ _ _ m1 (a := exists_nonzero_twisted_power_sum _) (finite_span_of_bounded_images ofRealHom h_arg_8489) zero_family_of_tendsto_at_top]; simp
    simp only [complexify_zero_1, k, smul_bounded_aeval _ _ _ _ _ m1, parameters_eq_of_evaluation_eq _ _ _ _ _ _ _ _ m1] at e1
    obtain rfl : b = 0 := by
      have e2 := e1.2.2.1
      rw [Matrix.mul_sub, Matrix.mul_smul, ← real_matrix_map_mul, ← real_matrix_map_mul, ← Matrix.mul_assoc, deriv_eq_sub_base_value] at e2
      ext i j
      have := congrArg (fun M => (M i j).re) e2
      simp [exists_nonzero_twisted_power_sum] at this
      show b i j = 0
      linarith
    obtain rfl : S = 0 := by
      have e2 := e1.2.2.2
      simp only [complexify_zero_1, Matrix.mul_zero, smul_zero, sub_zero, pairing_eq_zero_of_orthogonal, zero_sub] at e2
      ext i j
      have spe_100 : -(2 * I * -(2 * I * S i j)) = 2 * I * -(2 * I * S i j) := congrFun (congrFun e2 i) j
      show S i j = 0
      linear_combination (-1 / 8 : ℂ) * spe_100 + S i j * I_mul_I
    rfl
  have p1 : ∀ a ∈ derivation_residue_set 𝔥, a ∈ dist_le_of_approximates_linear (local_component_lifting T) → ∀ b ∈ extend_matrix_subspace ℝ B, ∀ S ∈ extend_matrix_subspace ℂ L, integral_matrix_of_top_bound T (bounded_aeval_of_common_denominator 0 (exists_nonzero_twisted_power_sum a) (exists_nonzero_twisted_power_sum b) S) ∈ LinearMap.range Φ :=
    fun a a1 a2 b hb S hS => ⟨(⟨a, a1, a2⟩, ⟨b, hb⟩, ⟨S, hS⟩), hΦ _⟩
  have p2 : ∀ a (b : is_projective_tensor_power g r ℂ) (S : IteratedIdealBounds r ℂ), a ∈ dist_le_of_approximates_linear (local_component_lifting T) → bounded_aeval_of_common_denominator 0 (exists_nonzero_twisted_power_sum a) b S ∈ exists_uniform_bound_of_small_sq_integral 𝔩 → integral_matrix_of_top_bound T (bounded_aeval_of_common_denominator 0 (exists_nonzero_twisted_power_sum a) b S) ∈ LinearMap.range Φ :=
    fun a b S a2 hm => by
      obtain ⟨a1, hb, hS⟩ := hd.block_mem_lie_algebra_iff.1 hm
      obtain ⟨evr_100, blm_100⟩ := fixed_real_and_imag hb
      convert sub_mem (p1 a a1 a2 _ evr_100 S hS) (p1 0 (zero_mem _) (zero_mem _) _ (h.mul_mem_of_compatible_extension blm_100) _
        (window_weight_mem_unit_interval.2 ⟨h.bilinear_map_mem_of_compatible blm_100, h.exists_uniform_bound_of_bounded_displacement l1 hT blm_100⟩)) using 1
      have e := (ge (bounded_aeval_of_common_denominator 0 (exists_nonzero_twisted_power_sum 0) (exists_nonzero_twisted_power_sum (b.map im)) 0)).1
      rw [ad_sum_eq_commutator l1 m1 number_field_polynomial_data_2 hT zero_family_of_tendsto_at_top, ← map_smul, smul_bounded_aeval _ _ _ _ _ m1, ← sub_eq_zero, ← map_sub] at e
      rw [← sub_eq_zero, ← e, ← map_sub, ← map_sub]
      simp only [has_complexity_bound_subring _ _ _ _ _ _ _ _ m1, complexify_zero_1, Matrix.mul_zero, Matrix.zero_mul, sub_zero, smul_zero, sub_self,
        mul_zero, sub_sub_cancel]
      clear * -
      congr 2
      ext i j
      simp [exists_nonzero_twisted_power_sum, Complex.ext_iff]
      ring
  have weierstrass_invariants_and_torsion_mem : LinearMap.range Φ = (eval_eq_sum_of_degree_cover 𝔩 T).restrictScalars ℝ := by
    refine le_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨x, rfl⟩
      exact hΦ x ▸ map_mem_of_mem_extend_matrix_subspace (U := 𝔩.toSubmodule) (V := eval_eq_sum_of_degree_cover 𝔩 T) (integral_matrix_of_top_bound T) (fun A hA => Submodule.subset_span ⟨A, hA, rfl⟩)
        (hd.block_mem_lie_algebra_iff.2 ⟨x.1.2.1, mem_extended_matrix_subspace x.2.1.2, x.2.2.2⟩)
    refine one_smul ℂ x ▸ (?_ : ∀ t : ℂ, t • x ∈ LinearMap.range Φ) 1
    induction hx using Submodule.span_induction with
    | zero => simp
    | add x y _ _ a b => exact fun t => smul_add t x y ▸ add_mem (a t) (b t)
    | smul s x _ a => exact fun t => smul_smul t s x ▸ a (t * s)
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      have c1 : ⁅transfer_invariant_valuation_predicate T, toC A⁆ ∈ exists_uniform_bound_of_small_sq_integral 𝔩 := hn.2.2 A hA
      have c2 : ⁅transfer_invariant_valuation_predicate T, ⁅transfer_invariant_valuation_predicate T, toC A⁆⁆ ∈ exists_uniform_bound_of_small_sq_integral 𝔩 := map_mem_of_mem_extend_matrix_subspace (U := 𝔩.toSubmodule) (LieAlgebra.ad ℂ _ (transfer_invariant_valuation_predicate T)) hn.2.2 c1
      have e1 := (ge (toC A)).1
      have e2 := (ge ⁅transfer_invariant_valuation_predicate T, toC A⁆).1
      rw [e1] at e2
      obtain ⟨c, a, v, S, uniform_bound_self_adjoint_integral_matrix, -, eA⟩ := (theta_elimination_iff m1).1 (hn.2.1 A hA)
      obtain ⟨X, Y, spe_100⟩ := complex_scalar_evaluation_estimate l1 m1 number_field_polynomial_data_2 hT c (a := toR a) (finite_span_of_bounded_images (Rat.castHom ℝ) uniform_bound_self_adjoint_integral_matrix) (exists_nonzero_twisted_power_sum (exists_positive_trace_ratio v)) (exists_nonzero_twisted_power_sum (exists_positive_trace_ratio S))
      obtain ⟨X', Y', finite_prime_condition_of_max_valuation_diff⟩ := complex_scalar_evaluation_estimate l1 m1 number_field_polynomial_data_2 hT 0 (commutator_mem_chart h_arg_8489 (b := toR a) (finite_span_of_bounded_images (Rat.castHom ℝ) uniform_bound_self_adjoint_integral_matrix)) X Y
      rw [← complexify_block_matrix_2, ← eA] at spe_100
      rw [spe_100] at c1 c2 e1 e2
      rw [finite_prime_condition_of_max_valuation_diff] at c2 e2
      intro t
      convert add_mem (Submodule.smul_mem _ (-t.im / 2) (p2 _ _ _ (conjugate_projection_add _) c1))
        (Submodule.smul_mem _ (-t.re / 4) (p2 _ _ _ (conjugate_projection_add _) c2)) using 1
      rw [e1, e2, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul, smul_smul, ← add_smul]
      congr 1
      push_cast
      linear_combination (t.re : ℂ) * I_mul_I - re_add_im t
  have f := LinearMap.finrank_range_of_inj inj
  have f2 : ∀ {k : Type} [Fintype k] (W : Submodule ℂ (Matrix k k ℂ)), finrank ℝ W = 2 * finrank ℂ W :=
    fun W => by rw [← finrank_mul_finrank ℝ ℂ W, finrank_real_complex]
  rw [weierstrass_invariants_and_torsion_mem, finrank_prod, finrank_prod, f2 (extend_matrix_subspace ℂ L), finrank_extend_matrix_subspace, finrank_extend_matrix_subspace, ((base_le_threshold g (local_component_lifting T) hT.2).2.2.2 𝔥 h.1).2.2.2] at f
  exact ((f2 (eval_eq_sum_of_degree_cover 𝔩 T)).symm.trans f).trans (add_assoc _ _ _).symm

omit hT in
theorem analytic_continuation_of_linear_independence (exists_affine_fourth_power_repr : exponential_coordinate_list) (base_le_threshold : PadicLieComparison) (dot_product_singleton_words : matrix_translation_half_bound) (core_condition_22 : analytic_continuity_condition_1) (linear_independence_eq : analytic_continuity_condition_11) : analytic_continuation_condition_5 := by
  intro g r T hT
  obtain ⟨ad, least, -⟩ := (core_condition_22 g r).2.2 T hT
  have analytic_coordinates_of_denominator_ne_zero : ∀ 𝔩 : Lie (g + r), (∀ A ∈ 𝔩, rational_block_condition A) → quotient_curve_label g r ∈ 𝔩.normalizer → PairedRepresentationBounds 𝔩 (ad_sq_sub_two_i_smul_ad_eq_zero 𝔩) (analytic_composition_bound 𝔩) (ana_101 𝔩) ∧
      IndicatorDecomposition (ad_sq_sub_two_i_smul_ad_eq_zero 𝔩) (analytic_composition_bound 𝔩) (ana_101 𝔩) ∧ mk false (ad_sq_sub_two_i_smul_ad_eq_zero 𝔩) (analytic_composition_bound 𝔩) (ana_101 𝔩) ≤ 𝔩 ∧
      (quotient_curve_label g r ∈ 𝔩 → 𝔩 = mk true (ad_sq_sub_two_i_smul_ad_eq_zero 𝔩) (analytic_composition_bound 𝔩) (ana_101 𝔩)) := fun 𝔩 hp hw => by
    have hd : PairedRepresentationBounds 𝔩 (ad_sq_sub_two_i_smul_ad_eq_zero 𝔩) (analytic_composition_bound 𝔩) (ana_101 𝔩) := fun a v S => ⟨fun h => (eventually_filtration_succ_eq m1 hp hw h).imp_left (lie_membership_iff m1 hp).2,
      fun h => denominator_mem_bounded_indices m1 ((lie_membership_iff m1 hp).1 h.1) h.2.1 h.2.2⟩
    have sp : upper_half_plane_condition_1 (ad_sq_sub_two_i_smul_ad_eq_zero 𝔩) := fun a ha => (exists_specialization_decomposition m1 (hp _ ((lie_membership_iff m1 hp).1 ha))).1
    have k := fun a (ha : a ∈ ad_sq_sub_two_i_smul_ad_eq_zero 𝔩) v (wed_100 : v ∈ analytic_composition_bound 𝔩) v' (hv' : v' ∈ analytic_composition_bound 𝔩) => (hd _ _ _).1
      (block_matrix_commutator _ _ _ _ _ _ m1 (sp a ha) zero_family_of_tendsto_at_top ▸ 𝔩.lie_mem ((hd a v 0).2 ⟨ha, wed_100, zero_mem _⟩) ((mem_coordinate_subspace_iff m1).1 hv'))
    have ht : IndicatorDecomposition (ad_sq_sub_two_i_smul_ad_eq_zero 𝔩) (analytic_composition_bound 𝔩) (ana_101 𝔩) := ⟨sp, fun S hS => (exists_specialization_decomposition m1 (hp _ ((mem_iff_zero_block_mem m1).1 hS))).2,
      fun a ha v wed_100 => by simpa using (k a ha 0 (zero_mem _) v wed_100).2.1,
      fun v wed_100 v' hv' => by simpa using (k 0 (zero_mem _) v wed_100 v' hv').2.2⟩
    refine ⟨hd, ht, fun A hA => ?_, fun w => LieSubalgebra.ext _ _ fun A => ?_⟩
    · obtain ⟨c, hc, a, ha, v, wed_100, S, hS, rfl⟩ := (((m1 g r).2.2.2 _ _ _ _ ht).1 A).1 hA
      exact hc rfl ▸ (hd a v S).2 ⟨ha, wed_100, hS⟩
    have sh : ∀ c a v S, bounded_aeval_of_common_denominator c a v S ∈ 𝔩 ↔ bounded_aeval_of_common_denominator 0 a v S ∈ 𝔩 := fun c a v S => by
      have := 𝔩.toSubmodule.sub_mem_iff_left (x := bounded_aeval_of_common_denominator c a v S) (𝔩.smul_mem c w)
      rw [quotient_curve_label, smul_bounded_aeval _ _ _ _ _ m1, has_complexity_bound_subring _ _ _ _ _ _ _ _ m1] at this
      simpa using this.symm
    rw [((m1 g r).2.2.2 _ _ _ _ ht).1]
    refine ⟨fun hA => ?_, fun ⟨c, _, a, ha, v, wed_100, S, hS, e⟩ => e ▸ (sh c a v S).2 ((hd a v S).2 ⟨ha, wed_100, hS⟩)⟩
    obtain ⟨c, a, v, S, -, -, rfl⟩ := (theta_elimination_iff m1).1 (hp A hA)
    obtain ⟨ha, wed_100, hS⟩ := (hd a v S).1 ((sh c a v S).1 hA)
    exact ⟨c, nofun, a, ha, v, wed_100, S, hS, rfl⟩
  refine ⟨?_, fun 𝔥 B L ht => ⟨estimate_of_small_range_sequence m1 number_field_polynomial_data_2 hT ht, compatible_lie_extension_of_subspace l1 m1 number_field_polynomial_data_2 hT (paired_bounds_and_rationality m1 _ ht).1, lie_subspace_compatible_of_extension l1 m1 number_field_polynomial_data_2 hT ht⟩,
    fun 𝔩 hp hw => ?_, fun w => ?_⟩
  · obtain ⟨ψ, hψ⟩ := (LinearMap.toSpanSingleton ℚ ℝ 1).exists_leftInverse_of_injective
      (LinearMap.ker_toSpanSingleton ℚ one_ne_zero)
    have psi_middle_block : ψ 1 = 1 := by simpa using LinearMap.congr_fun hψ 1
    obtain ⟨v, S, h⟩ : ∃ v S, bounded_aeval_of_common_denominator 1 0 v S ∈ subobject_of_weighted_submodule T := by
      have h := (mem_extend_matrix_subspace_iff (U := (subobject_of_weighted_submodule T).toSubmodule)).1 ad.2.2 (ψ ∘ₗ imLm.restrictScalars ℚ)
      rw [(number_field_polynomial_data_2 g r T hT).2.2.1] at h
      have h' := (congrArg (· ∈ subobject_of_weighted_submodule T) (map_block_construction_1 (ψ ∘ₗ imLm.restrictScalars ℚ).toAddMonoidHom _ _ _ _)).mp h
      rw [show (ψ ∘ₗ imLm.restrictScalars ℚ).toAddMonoidHom I = 1 from psi_middle_block,
        show (exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T))).map (ψ ∘ₗ imLm.restrictScalars ℚ).toAddMonoidHom = 0 from
          Matrix.ext fun _ _ => map_zero ψ] at h'
      exact ⟨_, _, h'⟩
    have hs := (exists_specialization_decomposition m1 (ad.2.1 _ h)).2.smul (-(2 : ℚ)⁻¹)
    have u : ∀ T : WittCoordinateLift (g + r), witt_lie_lift ⊥ T = subobject_of_weighted_submodule T := fun T => sup_eq_left.2 fun A hA => by
      obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 ⊥ A).1 hA
      rw [(Submodule.mem_bot ℚ).1 hS, denominator_at_zero m1]
      exact zero_mem _
    have exists_alg_equiv_of_fixed_values := (linear_independence_eq g r _ (group_condition_of_symmetric dot_product_singleton_words (one_mem _) (-v) hs)).2.2.1 ⊥ T hT
    rw [u, u] at exists_alg_equiv_of_fixed_values
    refine ⟨-v, _, hs, ?_⟩
    convert (exists_alg_equiv_of_fixed_values _).1 h using 1
    rw [affine_matrix_action_formula dot_product_singleton_words (one_mem _) (-v) hs, quotient_curve_label]
    clear * -
    simp [block_sum_eq_reindex_1, bilinear_self_eq_zero, smul_smul]
  · obtain ⟨hd, ht, h1, h2⟩ := analytic_coordinates_of_denominator_ne_zero 𝔩 hp hw
    refine ⟨ht, h1, h2, fun hn => ?_⟩
    have h := compatible_lie_extension_of_subspace l1 m1 number_field_polynomial_data_2 hT hd hn
    exact ⟨lie_subspace_compatible_of_extension l1 m1 number_field_polynomial_data_2 hT ht h, Set.ext fun T' => and_congr_right (elliptic_parameter_difference_mem l1 m1 number_field_polynomial_data_2 hT hd ht h),
      twice_valuation_bound_eq_lift_add_finrank l1 m1 number_field_polynomial_data_2 hT base_le_threshold hd hn⟩
  · obtain ⟨hd, ht, -, h2⟩ := analytic_coordinates_of_denominator_ne_zero (subobject_of_weighted_submodule T) ad.2.1 ((subobject_of_weighted_submodule T).le_normalizer w)
    obtain ⟨a, b⟩ := (estimate_of_small_range_sequence m1 number_field_polynomial_data_2 hT ht).1 (h2 w ▸ ad)
    obtain ⟨c, d⟩ := (exists_affine_fourth_power_repr g).2.2.2.2 (local_component_lifting T) hT.2
    have le := d _ a.2.2
    have ht' : IndicatorDecomposition (SiegelGeometry.subobject_of_weighted_submodule (local_component_lifting T)) (analytic_composition_bound (subobject_of_weighted_submodule T)) (ana_101 (subobject_of_weighted_submodule T)) := ⟨c.2.1, ht.2.1, fun x hx => ht.2.2.1 x (le hx), ht.2.2.2⟩
    exact le_antisymm (fun x hx => (((paired_bounds_and_rationality m1 _ ht').1 x 0 0).1 (least _ ((estimate_of_small_range_sequence m1 number_field_polynomial_data_2 hT ht').2 ⟨c, b⟩).2.2
      ((hd x 0 0).2 ⟨hx, zero_mem _, zero_mem _⟩))).1) le

end is_admissible_matrix.scalar_extension_property

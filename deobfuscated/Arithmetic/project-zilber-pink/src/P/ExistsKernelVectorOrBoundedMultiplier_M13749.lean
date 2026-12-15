import P.ExistsBoundedCounterexampleCondition_M67839
import P.SymplecticSimilitudeProductTransport_M23189

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.cross_ratios_in_subfield
open Matrix Set finite_scale_index.RationalBoxApproximation finite_scale_index.fib_100 finite_scale_index.fib_100.BoundedMatrixComparison finite_scale_index.WeightedAutomorphyFactor
open SiegelGeometry (HomogeneousEliminationData)
open finite_scale_index.analytic_on_complex_ball (local_parameter)

variable {D D' : IsHypersurfacePresentation} {ι ι' : Type} {Γ : Subgroup (matrix_transformation_group D.n)} {Γ' : Subgroup (matrix_transformation_group D'.n)} {u : complex_coordinate_condition D.n ℝ → ι → ℂ} {u' : complex_coordinate_condition D'.n ℝ → ι' → ℂ} {k : ℕ}
theorem exists_veronese_factorization (c : SeparatingLiftFamily D Γ k u) (r : ℕ) : SeparatingLiftFamily D Γ (k + r * k) fun y (p : ι × ι) => u y p.1 * u y p.2 ^ r := by
  refine ⟨fun p => ⟨mul_mem (show _ ∈ dyadic_quadratic_valuation_bound D from (c.dyadic_quadratic_valuation_bound p.1).1) (pow_mem (c.dyadic_quadratic_valuation_bound p.2).1 r), adic_lifting_mul (c.dyadic_quadratic_valuation_bound p.1).2 (adic_lifting_conditions_pow (c.dyadic_quadratic_valuation_bound p.2).2 r)⟩,
    fun y m z => (Function.ne_iff.1 (c.ne y m)).elim fun i a => mul_ne_zero a (pow_ne_zero r a) (congrFun z (i, i)),
    fun x m y m' ⟨s, _, e⟩ => c.sep x m y m' (homogeneous_relation_of_cross_products_eq (c.ne x m) (c.ne y m') fun i j => ?_)⟩
  obtain ⟨l, a⟩ := Function.ne_iff.1 (c.ne y m')
  have o : ∀ i, u y i * u y l ^ r = s * (u x i * u x l ^ r) := fun i => congrFun e (i, l)
  exact mul_right_cancel₀ (pow_ne_zero r a) (by linear_combination u x i * o j - u x j * o i)
theorem exists_separating_lift_family {κ : Type} [Fintype κ] {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {𝒯} (B : D.Base 3 θ 𝒯) : ∃ k, SeparatingLiftFamily D (D.norm_kronecker_eq_mul 3) (k + 1) θ := by
  obtain ⟨k, com_109, f⟩ := B.full
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 com_109
  exact ⟨k, fun i => ⟨B.integral_of_derivation_valuation_bounds i, mul_one (k + 1) ▸ ((f 1 fun y => θ y i).2 ⟨.X i, MvPolynomial.isHomogeneous_X ℂ i, by simp⟩).2⟩, B.model.ne,
    fun x m y m' p => ((B.sep x m y m').1 p).imp fun _ t => ⟨t.1, x, rfl, t.2⟩⟩
variable (v : RationalMatrixAlgebraConditions)
include v
theorem separating_lift_of_generators {E : IsHypersurfacePresentation} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : analytic_polynomial_principle e) {Δ} (g : subgroup_correspondence e Γ Γ' Δ) (c : SeparatingLiftFamily D Γ k u) (c' : SeparatingLiftFamily D' Γ' k u') :
    SeparatingLiftFamily E Δ k (exists_generators_with_coordinate_ratios e u u') := by
  refine ⟨fun p => ⟨mul_mem (show _ ∈ dyadic_quadratic_valuation_bound E from left_coordinate_pullback_mem h v.ch (c.dyadic_quadratic_valuation_bound p.1).1) (right_coordinate_pullback_mem h v.ch (c'.dyadic_quadratic_valuation_bound p.2).1),
    fun γ m z a => ?_⟩, fun z a o => ?_, fun z a z' a' ⟨s, s0, o⟩ => ?_⟩ <;> obtain ⟨x, y, rfl⟩ := exists_split_fin_vector e z <;>
    obtain ⟨a, b⟩ := (mem_product_domain_iff h x y).1 a
  · obtain ⟨α, i, β, j, rfl⟩ := (g γ).1 m
    simp only [arithmetic_action_block_sum, product_coordinate_apply, local_parameter, integral_matrix_pair_condition_2, automorphy_factor_prod_eq_mul h v.ch a b]
    exact (congrArg₂ _ ((c.dyadic_quadratic_valuation_bound p.1).2 α i x a) ((c'.dyadic_quadratic_valuation_bound p.2).2 β j y b)).trans (by rw [mul_pow, mul_mul_mul_comm]; rfl)
  · obtain ⟨i, p⟩ := Function.ne_iff.1 (c.ne x a)
    obtain ⟨j, q⟩ := Function.ne_iff.1 (c'.ne y b)
    exact mul_ne_zero p q ((product_coordinate_apply u u' (i, j)).symm.trans (congrFun o _))
  · obtain ⟨x', y', rfl⟩ := exists_split_fin_vector e z'
    obtain ⟨a', b'⟩ := (mem_product_domain_iff h x' y').1 a'
    have o : ∀ i j, u x' i * u' y' j = s * (u x i * u' y j) := fun i j => by
      simpa only [product_coordinate_apply, Pi.smul_apply, smul_eq_mul] using congrFun o (i, j)
    obtain ⟨i₀, p⟩ := Function.ne_iff.1 (c.ne x' a')
    obtain ⟨j₀, q⟩ := Function.ne_iff.1 (c'.ne y' b')
    obtain ⟨α, i, _, rfl, rfl⟩ := c.sep x a x' a' (homogeneous_relation_of_cross_products_eq (c.ne x a) (c.ne x' a') fun i j => mul_right_cancel₀ q (by
      linear_combination u x i * o j j₀ - u x j * o i j₀))
    obtain ⟨β, j, _, rfl, rfl⟩ := c'.sep y b y' b' (homogeneous_relation_of_cross_products_eq (c'.ne y b) (c'.ne y' b') fun i j => mul_right_cancel₀ p (by
      linear_combination u' y i * o i₀ j - u' y j * o i₀ i))
    exact ⟨_, (g _).2 ⟨α, i, β, j, rfl⟩, _, rfl, (arithmetic_action_block_sum _ _ _ _).symm⟩
theorem den (invariant_eq_prod_one_sub_sq : graded_vanishing_filtration_bound_1) {E : IsHypersurfacePresentation} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : analytic_polynomial_principle e) (Y : ℕ) : ∃ N : ℕ, 0 < N ∧ ∀ x ∈ D.X, ∀ φ, D.Hom D' φ →
    ∀ γ ∈ E.norm_kronecker_eq_mul 3, finite_index_span_condition (E.subobject_of_weighted_submodule (arithmeticAction_1 γ (bound_succ_of_transfer e x (exists_positive_trace_ratio φ *ᵥ x)))) Y → ∀ a, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ D.subobject_of_weighted_submodule x → ∃ b, (N : ℚ) • φ *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b := by
  obtain ⟨l, invariant_eq_prod_one_sub_sq⟩ := invariant_eq_prod_one_sub_sq D D' E e h
  refine ⟨((Y + 2) ^ l).factorial, Nat.factorial_pos _, fun x i φ p γ o t a w => ?_⟩
  have z := (mem_product_domain_iff h _ _).2 ⟨i, p.2 x i⟩
  rw [small_range_action v (mem_unit_bound_of_transformation v.lv (algebraic_adjoin_of_dimension_gap v.lv o)) (y := bound_succ_of_transfer e x (exists_positive_trace_ratio φ *ᵥ x)) z] at t
  obtain ⟨α, -, β, -, rfl⟩ := (level_three_submodule_compatibility h v γ).1 o
  have shifted_commutator_sandwich_eq_zero : E.subobject_of_weighted_submodule (bound_succ_of_transfer e x (exists_positive_trace_ratio φ *ᵥ x)) ≤ LinearMap.range ((append_linear_map ℚ e).comp (LinearMap.id.prod φ.mulVecLin)) := transform_subobject_le_lie ⟨z, by
    rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩
    exact ⟨_, (congrArg (bound_succ_of_transfer e _) ((mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ a') (p.1 a)).trans (mulVec_mulVec _ _ _).symm))).trans
      (ad_pair_apply h _ _ _ _).symm⟩, L.mem_real_span_of_rational_duals.2 fun ψ => ⟨_, (congrArg (bound_succ_of_transfer e _) (L.linear_map_comp_rat_mul_vec ψ φ x).symm).trans (linear_map_transfer ψ).symm⟩⟩
  have mul_106 : ∀ a b, inv_height_bound_iff_mul_mem (exi_114 e α β) *ᵥ bound_succ_of_transfer e a b = bound_succ_of_transfer e (inv_height_bound_iff_mul_mem α *ᵥ a) (inv_height_bound_iff_mul_mem β *ᵥ b) := fun a b => by rw [inv_height_bound_iff_mul_mem, integral_matrix_pair_condition_2, block_mul_vec_pair]; rfl
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ∀ {n} (γ : matrix_transformation_group n) a, inv_height_bound_iff_mul_mem γ⁻¹ *ᵥ inv_height_bound_iff_mul_mem γ *ᵥ a = a := fun γ a =>
    (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ a) (L.lift_mul_inv_and_inv_mul γ).2).trans (one_mulVec a))
  have scaled_product_le_scaled_sq : ∀ b, thi_100 e 0 b ∈ (E.subobject_of_weighted_submodule (bound_succ_of_transfer e x (exists_positive_trace_ratio φ *ᵥ x))).map (inv_height_bound_iff_mul_mem (exi_114 e α β)).mulVecLin → b = 0 := fun b ⟨w, tez_100, twm_100⟩ => by
    obtain ⟨a, rfl⟩ := shifted_commutator_sandwich_eq_zero tez_100
    obtain ⟨mixed_anticommutator_eq_scaled_delta, y2⟩ := (pair_eq_pair_iff_1 _ _ _ _).1 ((mul_106 a (φ *ᵥ a)).symm.trans twm_100)
    rw [← y2, ← ad_mul_vec_eq_inclusion_mul_ad_mul_projection α a, mixed_anticommutator_eq_scaled_delta, mulVec_zero, mulVec_zero, mulVec_zero]
  obtain ⟨N, n0, n1, power_growth_estimate_of_le_pow⟩ := invariant_eq_prod_one_sub_sq _ _ t fun b w _ => scaled_product_le_scaled_sq b w
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta⟩ := mem_place_image_iff.1 (transform_subobject_le_lie (small_range_sequence_restrict h (L.small_range_sequence_of_det z)) w)
  obtain ⟨a', y2⟩ := shifted_commutator_sandwich_eq_zero mixed_anticommutator_eq_scaled_delta
  obtain ⟨rfl, rfl⟩ : a' = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∧ φ *ᵥ a' = y := (pair_eq_pair_iff_1 _ _ _ _).1 y2
  obtain ⟨f, h_le_4472⟩ := power_growth_estimate_of_le_pow (α.1 *ᵥ a) (inv_height_bound_iff_mul_mem β *ᵥ φ *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) ⟨_, mixed_anticommutator_eq_scaled_delta, (mul_106 _ _).trans (congrArg (bound_succ_of_transfer e · _) (local_approximation_bound.int_mul_vec_cast_rat _ a).symm)⟩
    fun b w => by simp [scaled_product_le_scaled_sq b w, killing_pairing_ne_zero]
  obtain ⟨c, r⟩ := Nat.dvd_factorial n0 n1
  refine ⟨(c : ℤ) • β⁻¹.1 *ᵥ f, ?_⟩
  rw [r, Nat.cast_mul, mul_comm, mul_smul, ← ad_mul_vec_eq_inclusion_mul_ad_mul_projection β (φ *ᵥ _), ← mulVec_smul, h_le_4472]
  exact (congrArg _ (local_approximation_bound.int_mul_vec_cast_rat _ f).symm).trans (funext fun _ => by simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero])
theorem exists_kernel_vector_or_bounded_multiplier (hk : siegel_uniformization_of_galois_compatibility) (pc : joint_weight_filtration) (galois_valuation_estimate : matrix_descent_1) (ms : finite_index_condition) (invariant_eq_prod_one_sub_sq : graded_vanishing_filtration_bound_1) {S : DerivationEmbeddingInvariance} (complex_of_rooted_direction_system : theta_relations_field_condition S) : filtration_even_theta_condition S := fun D y m s L' J j => by
  classical
  obtain ⟨E, e, h⟩ := deriv_eval_eq_sum_linear_coeff_mul_deriv D ⟨_, L', J, j⟩
  have B' := ((S.C ⟨_, L', J, j⟩).base 3 three_pos dvd_rfl).1
  obtain ⟨k, c⟩ := exists_separating_lift_family ((S.C D).base 3 three_pos dvd_rfl).1
  obtain ⟨k', c'⟩ := exists_separating_lift_family B'
  obtain ⟨T, t1, t2⟩ := exists_theta_addition_numerator ((v.reindex_sigma_of_admissible ⟨_, L', J, j⟩).1 3 three_pos).2
  obtain ⟨r, ga⟩ := exists_independent_descent v galois_valuation_estimate (exists_uniform_integral_span_bound v.lv ((v.reindex_sigma_of_admissible E).1 3 three_pos)) (separating_lift_of_generators v h (level_three_submodule_compatibility h v) (exists_veronese_factorization c k')
    ((show k' + 1 + k * (k' + 1) = k + 1 + k' * (k + 1) by ring) ▸ exists_veronese_factorization c' k)) ms complex_of_rooted_direction_system
      (insert ((S.C D).ζ 3) (insert ((S.C ⟨_, L', J, j⟩).ζ 3) s))
  refine (den v invariant_eq_prod_one_sub_sq h ((T.card + 2) ^ r)).imp fun N o => ⟨o.1, fun d A A' α d0 i a a' f => ?_⟩
  have z : exists_positive_trace_ratio α *ᵥ y ∈ IsHypersurfacePresentation.X ⟨_, L', J, j⟩ := i.2.2.2 y m
  obtain ⟨γ, g, t⟩ := ga _ _ ((mem_product_domain_iff h _ _).2 ⟨m, z⟩) ⟨T.image fun t p => (S.C D).θ 3 y p.1.1 * (S.C D).θ 3 y p.1.2 ^ k' *
    ((S.C ⟨_, L', J, j⟩).θ 3 (arithmeticAction_1 t (exists_positive_trace_ratio α *ᵥ y)) p.2.1 * (S.C ⟨_, L', J, j⟩).θ 3 (arithmeticAction_1 t (exists_positive_trace_ratio α *ᵥ y)) p.2.2 ^ k), Finset.card_image_le,
    fun σ fx => by
    obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := f σ fun z w => fx z (by simp [w])
    obtain ⟨x1, deformed_anticommutator⟩ := (S.C ⟨_, L', J, j⟩).ex 3 σ three_pos dvd_rfl (fx _ (by simp))
    obtain ⟨_, w, tez_100, twm_100⟩ := x1 _ z
    obtain ⟨β, evr_100, blm_100, rfl, -⟩ := hk D ⟨_, L', J, j⟩ (graded_matrix_ring (S.C D)) (graded_matrix_ring (S.C ⟨_, L', J, j⟩)) σ α y y _ u w (pc _ _ _ _) i u1 tez_100
    obtain ⟨w', analytic_tensor_entry, invariant_period_coefficient⟩ := (S.C ⟨_, L', J, j⟩).inv _ _ _ _ tez_100
    obtain ⟨-, -, triple_sub_one_mul_eq_zero, eventually_one_le_weighted_norm_sq, -⟩ := (S.C D).wf _ _ _ _ u1
    have bounded_weighted_family_estimate : representation_sequence_condition w := ((S.C ⟨_, L', J, j⟩).wf _ _ _ _ tez_100).2.2.2.1
    have h_loc_20631 : representation_sequence_condition w' := ((S.C ⟨_, L', J, j⟩).wf _ _ _ _ analytic_tensor_entry).2.2.2.1
    have valuation_int_eq_one_of_not_dvd_1 : ∀ {α : transform_compatible D.n ℚ}, D.OrderedFamilyIso ⟨_, L', J, j⟩ α → IsUnit α.det := fun i => abs_val_eq_one_of_valuation_eq_one i.1
    rw [scaled_compatibility_iff_intertwines eventually_one_le_weighted_norm_sq bounded_weighted_family_estimate] at blm_100
    have cc := (((representation_sequence_condition.const A).mul eventually_one_le_weighted_norm_sq).mul (.const A')).mul h_loc_20631
    have q : rational_matrix_bound_base (fun N => A * u N * A' * w' N) = map_mod_principal (((d ^ 2 : ℕ) : ℚ) • (α * β⁻¹)) := by
      have : rational_matrix_bound_base u = map_mod_principal β⁻¹ * (rational_matrix_bound_base w * map_mod_principal α) := by rw [blm_100, ← mul_assoc, ← map_mod_principal_mul, nonsing_inv_mul _ (valuation_int_eq_one_of_not_dvd_1 evr_100), map_rat_matrix_one, one_mul]
      rw [surjective_intertwiner_comp_automorphism, surjective_intertwiner_comp_automorphism, surjective_intertwiner_comp_automorphism, parabolic_lie_automorphism_transform, parabolic_lie_automorphism_transform, pairing_condition_of_abs_det_le, pairing_condition_of_abs_det_le, a, a', this]
      simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
      rw [← mul_assoc (map_mod_principal α) (map_mod_principal α⁻¹), ← map_mod_principal_mul, mul_nonsing_inv _ (valuation_int_eq_one_of_not_dvd_1 i), map_rat_matrix_one, one_mul, ← surjective_intertwiner_comp_automorphism,
        map_ad_mul_transform fun N p => reverse_mul_congruent_one (invariant_period_coefficient N p), assemble_one_eq_one, mul_one, map_mod_principal_mul, Nat.cast_pow, sq]
    obtain ⟨Z, map_zeta_ratio_inv_action⟩ := exists_integral_matrix_lift cc q
    choose G determinant_product_equations_of_fintype using conjugate_period_lattice_trans (is_symm_congr ((conjugate_period_lattice_iff_local cc (.const Z)).2 (q.trans (map_zeta_ratio_inv_action ▸ (parabolic_lie_automorphism_transform Z).symm)) _ (pow_pos d0 2))) (conjugate_period_lattice_mul mem_subfield_of_algebraic_sequence conjugate_period_lattice_refl)
    have unit_equation_ratio_height_le : pairing_condition_of_abs_det_le (of G) = α * β⁻¹ := (analytic_growth_of_local_bounds (pow_pos d0 2)).1 (map_zeta_ratio_inv_action ▸ Matrix.ext fun i l => by
      simpa using congrArg (Int.cast : ℤ → ℚ) (determinant_product_equations_of_fintype i l).symm)
    have four_tuple_coordinates : exists_positive_trace_ratio (pairing_condition_of_abs_det_le (of G)) *ᵥ exists_positive_trace_ratio β *ᵥ y = exists_positive_trace_ratio α *ᵥ y := by
      rw [mulVec_mulVec, ← matrix_transform_mul_1, unit_equation_ratio_height_le, nonsing_inv_mul_cancel_right _ _ (valuation_int_eq_one_of_not_dvd_1 evr_100)]
    obtain ⟨γ, g1, g2⟩ := (integer_bound_of_canonical_heights v.lv ⟨_, L', J, j⟩).1 (of G) (show InvariantTensorStabilizer L' (pairing_condition_of_abs_det_le (of G)) from unit_equation_ratio_height_le ▸ ⟨((isUnit_iff_isUnit_det _).2 (valuation_int_eq_one_of_not_dvd_1 i)).mul
      (isUnit_nonsing_inv_iff.2 ((isUnit_iff_isUnit_det _).2 (valuation_int_eq_one_of_not_dvd_1 evr_100))), fun x => by
        have := evr_100.2.2.1 (β⁻¹ *ᵥ x)
        rw [mulVec_mulVec, mul_nonsing_inv _ (valuation_int_eq_one_of_not_dvd_1 evr_100), one_mulVec] at this
        rw [← mulVec_mulVec, ← mul_assoc, ← i.2.2.1, mul_assoc, mul_assoc, ← mul_nonsing_inv_cancel_right β (ad L' ℚ x) (valuation_int_eq_one_of_not_dvd_1 evr_100), ← this,
          mul_assoc β, nonsing_inv_mul_cancel_left _ _ (valuation_int_eq_one_of_not_dvd_1 evr_100)]⟩) _ (evr_100.2.2.2 y m) (four_tuple_coordinates.symm ▸ z)
    obtain ⟨t, mixed_anticommutator_eq_scaled_delta, δ, y2, h_le_4472⟩ := t2 _ (inv_mem g1)
    obtain ⟨s, s0, s1⟩ := ((((S.C D).ex 3 σ three_pos dvd_rfl (fx _ (by simp))).2 _ _ _ u1 triple_sub_one_mul_eq_zero)).2.2
    obtain ⟨s', s2, mul_vec_eq_zero_of_det_ne_zero⟩ := div_eq_of_homogeneous_elimination_1 (deformed_anticommutator _ _ _ tez_100 twm_100).2.2 (polarization_symm ((B'.sep _ (matrix_action_mem_of_maps_le v.lv (t1 t mixed_anticommutator_eq_scaled_delta) z) _ (evr_100.2.2.2 y m)).2 ⟨δ, y2, by
      rw [← matrix_mul_action_eq_comp_apply, ← h_le_4472]
      exact (RationalBoxApproximation.inverse_action_action γ _).symm.trans (congrArg _ ((congrFun (local_approximation_bound.action_matrix_mul_vec γ) _).symm.trans (by rw [inv_height_bound_iff_mul_mem, g2]; exact four_tuple_coordinates)))⟩))
    refine ⟨_, Finset.mem_image_of_mem _ mixed_anticommutator_eq_scaled_delta, s * s ^ k' * (s' * s' ^ k), by simp [s0, s2], funext fun p => ?_⟩
    have determinant_product_equations_of_pos : ∀ i, (S.C D).θ 3 y i = s * σ ((S.C D).θ 3 y i) := congrFun s1
    have det_102 : ∀ i, (S.C ⟨_, L', J, j⟩).θ 3 (arithmeticAction_1 t (exists_positive_trace_ratio α *ᵥ y)) i = s' * σ ((S.C ⟨_, L', J, j⟩).θ 3 (exists_positive_trace_ratio α *ᵥ y) i) := congrFun mul_vec_eq_zero_of_det_ne_zero
    simp only [product_coordinate_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_pow, det_102]
    conv_lhs => rw [determinant_product_equations_of_pos p.1.1, determinant_product_equations_of_pos p.1.2]
    ring⟩
  exact o.2 y m α i.2.2 γ g t

end finite_scale_index.cross_ratios_in_subfield

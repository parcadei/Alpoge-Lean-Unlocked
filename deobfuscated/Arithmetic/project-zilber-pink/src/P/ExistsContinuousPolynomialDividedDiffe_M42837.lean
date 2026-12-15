import P.FiniteReductionBounds_M39514
import P.BlockMatrixCommutatorEq_M17472
import P.AevalPreservesCongruence_M29335
import P.HeightGrowthBoundsMono_M77963
import P.TrdegOfIndependentCoordinatePolynomial_M93026
import P.EvalEqZeroOfMappedThetaVanishing_M81562
import P.PairingRadicalEqZero_M95035
import P.FieldRangeLeOfRatiosGenerate_M62253
import P.ExistsRationalShiftDiagonal_M64376
import P.ExistsKernelVectorOrBoundedMultiplier_M24816
import P.PowMulMemOfSpanMulLe_M64728
import P.MapExpSubOfIntertwines_M53171

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PolynomialMethods.Q
open finite_scale_index finite_scale_index.L finite_scale_index.fib_100 finite_scale_index.fib_100.MatrixNorm_1 finite_scale_index.Top.IntegralMatrices_2 Matrix MvPolynomial PolynomialMethods.K prime_finset_condition_6
variable {D H : IsHypersurfacePresentation} {U : RootCorootAxioms D.n} {y z : complex_coordinate_condition D.n ℝ} {α : Matrix (Fin D.n) (Fin H.n) ℚ} {R : ℕ}

theorem has_deriv_at_ad_apply {x x'} (a : x ∈ U) (b : x' ∈ U) : ad D.L ℚ x *ᵥ x' ∈ D.aev_100 U := Submodule.subset_span ⟨x, a, x', b, rfl⟩
theorem norm_map_det_le_factorial_mul_pow (h : D.Sub U) : D.aev_100 U ≤ U := Submodule.span_le.2 (by rintro _ ⟨x, a, x', b, rfl⟩; exact h x a x' b)
theorem representation_commutator_formula : ∀ x ∈ derivation_residue_set U, ∀ x' ∈ derivation_residue_set U, ad D.L ℝ x *ᵥ x' ∈ derivation_residue_set (D.aev_100 U) := ad_mem_of_rational_generators fun _ a _ b => rational_cast_mem_real_span (has_deriv_at_ad_apply a b)
theorem lie_compatible_of_range_sequence (h : D.SmallRangeSequence U y) : D.lie_subspace_compatible (D.aev_100 U) y :=
  ⟨h.1, fun _ a _ b => has_deriv_at_ad_apply (norm_map_det_le_factorial_mul_pow h.2.1 a) (norm_map_det_le_factorial_mul_pow h.2.1 b), fun _ a => representation_commutator_formula y h.2.2 _ (rational_cast_mem_real_span (norm_map_det_le_factorial_mul_pow h.2.1 a))⟩
theorem exists_approx_of_decomposition_invariant (h : D.SmallRangeSequence U y) {x} (a : x ∈ U) : ∃ v ∈ D.aev_100 U, ∀ u ∈ U, ad D.L ℚ u *ᵥ x = ad D.L ℚ u *ᵥ v := by
  obtain ⟨v, v1, v2⟩ := exists_orthogonal_projection_1 (D.aev_100 U) (fun w => local_approximation_bound.eq_zero_of_residue_pairings (lie_compatible_of_range_sequence h)) x
  refine ⟨v, v1, fun u b => sub_eq_zero.1 ((mulVec_sub _ _ _).symm.trans (local_approximation_bound.eq_zero_of_residue_pairings (lie_compatible_of_small_range h)
    (h.2.1 u b _ (sub_mem a (norm_map_det_le_factorial_mul_pow h.2.1 v1))) fun c q => ?_))⟩
  rw [ad_skew_adjoint, v2 _ (has_deriv_at_ad_apply b q), neg_zero]
theorem exists_continuous_polynomial_divided_difference (h : D.SmallRangeSequence U y) : D.aev_100 (D.aev_100 U) = D.aev_100 U := (norm_map_det_le_factorial_mul_pow (lie_compatible_of_range_sequence h).2.1).antisymm (Submodule.span_le.2 (by
  rintro _ ⟨x, a, x', b, rfl⟩
  obtain ⟨v, v1, v2⟩ := exists_approx_of_decomposition_invariant h a
  obtain ⟨w, tez_100, twm_100⟩ := exists_approx_of_decomposition_invariant h b
  rw [twm_100 x a, ad_mul_vec_eq_neg_swap, v2 w (norm_map_det_le_factorial_mul_pow h.2.1 tez_100)]
  exact neg_mem (has_deriv_at_ad_apply tez_100 v1)))
theorem prime_degree_bounds_map_cast_int_matrix (h : D.SmallRangeSequence U y) (hq : ∀ x, α * ad H.L ℚ x = ad D.L ℚ (α *ᵥ x) * α) (hr : ∀ x, exists_positive_trace_ratio α * ad H.L ℝ x = ad D.L ℝ (exists_positive_trace_ratio α *ᵥ x) * exists_positive_trace_ratio α)
    (e : D.aev_100 U = Submodule.map α.mulVecLin ⊤) (z : ad D.L ℝ (y - exists_positive_trace_ratio α *ᵥ H.y₀) * exists_positive_trace_ratio α = 0) :
    ThetaOrbitSeparation H D α (y - exists_positive_trace_ratio α *ᵥ H.y₀) ∧ exists_uniform_specialization_bounds D.L D.y₀ U = (exists_positive_trace_ratio α *ᵥ · + (y - exists_positive_trace_ratio α *ᵥ H.y₀)) '' H.X := by
  have x0 : H.y₀ ∈ H.X := mem_connectedComponentIn H.mem
  have exists_uniform_power_eq : ∀ x, x ∈ derivation_residue_set (D.aev_100 U) ↔ ∃ z, exists_positive_trace_ratio α *ᵥ z = x := fun x => by
    rw [e, map_mem_of_generators_mem]; exact exists_congr fun z => and_iff_right mem_derivation_residue_set_top
  have le : ∀ x, exists_positive_trace_ratio α *ᵥ x ∈ derivation_residue_set U := fun x => derivation_residue_set_le_iff.2 (norm_map_det_le_factorial_mul_pow h.2.1) ((exists_uniform_power_eq _).2 ⟨x, rfl⟩)
  have k : ∀ Y, exists_positive_trace_ratio α *ᵥ NormedSpace.exp (ad H.L ℝ Y) *ᵥ H.y₀ + (y - exists_positive_trace_ratio α *ᵥ H.y₀) = NormedSpace.exp (ad D.L ℝ (exists_positive_trace_ratio α *ᵥ Y)) *ᵥ y := fun Y => by
    have := map_exp_sub_of_intertwines (V := ⊤) (A := ad H.L ℝ Y) (y := H.y₀) (α := exists_positive_trace_ratio α) (A' := ad D.L ℝ (exists_positive_trace_ratio α *ᵥ Y)) (y' := y) (fun _ _ => trivial) trivial
      (fun v _ => by rw [mulVec_mulVec, hr, mulVec_mulVec]) (by
        rw [ad_sub_1, Matrix.sub_mul, sub_eq_zero, ← hr] at z
        rw [ad_mul_vec_eq_neg_swap, ad_mul_vec_eq_neg_swap (exists_positive_trace_ratio α *ᵥ Y), mulVec_neg, mulVec_mulVec, mulVec_mulVec, z])
    rw [mulVec_sub, eq_sub_iff_add_eq] at this
    rw [← this]; abel
  have mem : ∀ x ∈ H.X, exists_positive_trace_ratio α *ᵥ x + (y - exists_positive_trace_ratio α *ᵥ H.y₀) ∈ D.X := fun x p => by
    obtain ⟨Y, -, -, rfl⟩ := exists_adjoint_exponential (V := ⊤) x0 (fun _ _ _ _ => trivial) (fun _ _ => trivial) p trivial
    exact k Y ▸ exp_ad_mem _ h.1
  refine ⟨⟨hq, ⟨z, Top.U.weighted_submodule_bot_iff.2 fun φ ψ => ?_⟩, mem⟩, Set.Subset.antisymm (fun x p => ?_)
    (Set.image_subset_iff.2 fun x p => ⟨mem x p, add_mem (le x) (sub_mem h.2.2 (le _))⟩)⟩
  · have m := mem_real_span_of_rational_duals.1 (sub_mem h.2.2 (le H.y₀))
    obtain ⟨v, v1, v2⟩ := exists_approx_of_decomposition_invariant h (m ψ)
    obtain ⟨w, o⟩ := (exists_uniform_power_eq _).1 (rational_cast_mem_real_span v1)
    rw [v2 _ (m φ), ← linear_map_ad_mul_vec, ← o, mulVec_mulVec, z, zero_mulVec]
    exact funext fun _ => map_zero φ
  · obtain ⟨Y, a, b, rfl⟩ := exists_adjoint_exponential h.1 (lie_sub_of_sub h.2.1) (lie_sub_of_sub h.2.1 y h.2.2) p.1 (sub_mem p.2 h.2.2)
    obtain ⟨Y, rfl⟩ := (exists_uniform_power_eq Y).1 (neg_mem_iff.1 (adjoint_condition_iff.1 b ▸ representation_commutator_formula y h.2.2 _ (lie_sub_of_sub h.2.1 y h.2.2 Y a)))
    exact ⟨_, exp_ad_mem Y x0, k Y⟩
theorem affine_lie_morphism_of_torsion_fixed (count_le_succ_height_mul_pi : finite_scale_index.F.lie_trace_nondegeneracy) (sp : tagged_matrix_inverse_separation_condition) : intermediate_field_polynomial_condition_108 := fun F g is_semisimple_ad_of_commuting sub D R U sd u s ⟨y, mixed_anticommutator_eq_scaled_delta⟩ => by
  have sl := (height_growth_bounds_iff.1 sd).1
  obtain ⟨-, -, u1, -, -, m, φ, p1, p2, projection_eq_of_bracket_eq_zero⟩ := (is_semisimple_ad_of_commuting D R U U sl).2.2.2 u
  have exists_uniform_power_eq : ∀ x, x ∈ derivation_residue_set U ↔ ∃ z, φ.map (Int.cast : ℤ → ℝ) *ᵥ z = x := fun x => by
    rw [map_frobenius_matrix_equation projection_eq_of_bracket_eq_zero, map_mem_of_generators_mem, representation_cast_eq]; exact exists_congr fun z => and_iff_right mem_derivation_residue_set_top
  have := box_parametrization_principle.local_height_condition_holds_3.product_coordinate_model_of_automorphic_norm g sd.1
  have : DomainScaleBound (product_coordinate_model_of_automorphic_norm g sd.1) D 0 := ⟨sd⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g sd.1) D.n 0 := ⟨sd.2.1.1⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g sd.1) m 0 := ⟨p1.ge.trans (φ.rank_le_height.trans sd.2.1.1)⟩
  have : BoundedProjectionData ℝ (product_coordinate_model_of_automorphic_norm g sd.1) (φ.map (Int.cast : ℤ → ℝ)) 1 := ⟨fun j => dependent_map (Int.castRingHom ℝ) (p2 j.1 j.2.1)⟩
  obtain ⟨y, ⟨mixed_anticommutator_eq_scaled_delta, y2⟩, h_le_4472⟩ := (multivariate_polynomial_condition_29.exists_bounded_witness_and_card_bound (S := fun x => x ∈ D.X ∧ ∃ z, φ.map (Int.cast : ℤ → ℝ) *ᵥ z = x) (contains_special_linear_iterate g sd.1 60)
    (o097893 (product_coordinate_model_of_automorphic_norm g sd.1) _ 60) (unary_relation_complexity_bound (product_coordinate_model_of_automorphic_norm g sd.1) 60) ⟨mixed_anticommutator_eq_scaled_delta.1, (exists_uniform_power_eq y).1 mixed_anticommutator_eq_scaled_delta.2⟩).1
  have h : D.SmallRangeSequence U y := ⟨mixed_anticommutator_eq_scaled_delta, s, (exists_uniform_power_eq y).2 y2⟩
  replace h_le_4472 : valuation_tuple_equivalent (F^[61] R) y := (valuation_parameter_iff.1 h_le_4472).mono ((graded_fraction_bound_1 g _).trans (Function.iterate_succ_apply' F 60 R).ge)
  obtain ⟨H, φ, inj, hom, la, z⟩ := exists_injective_intertwiner count_le_succ_height_mul_pi sp (lie_compatible_of_range_sequence h) (exists_continuous_polynomial_divided_difference h)
  have e : D.aev_100 U = LinearMap.range (φ.map (Int.cast : ℤ → ℚ)).mulVecLin := (map_frobenius_matrix_equation la).trans (Submodule.map_top _)
  have hq := map_mul_ad_eq_ad_mul hom ℚ
  rw [← representation_cast_eq] at z
  obtain ⟨H', β, β', ψ, evr_100, -, -, -, par_102, auxiliary_height_bound, polynomial_matrix_data_1, ideal_polynomial_data, hlo_149⟩ := sub D H _ (φ.map Int.cast) y (sl.mono (up g R 0 61)) (FieldMatrixSubspaces.exi_111 (ker_mul_vec_eq_bot inj)) hq
    (e ▸ u1.mono (up g R 1 61)) h_le_4472 z
  rw [← e] at hlo_149
  have hom' : ∀ x, ψ.map (Int.cast : ℤ → ℚ) * ad H'.L ℚ x = ad D.L ℚ (ψ.map (Int.cast : ℤ → ℚ) *ᵥ x) * ψ.map (Int.cast : ℤ → ℚ) := fun x => by
    rw [ideal_polynomial_data, Matrix.mul_assoc, evr_100.2.2.1, ← Matrix.mul_assoc, hq, mulVec_mulVec, Matrix.mul_assoc]
  have l : ∀ k, k ≤ 38 → F^[k] (F^[61] R) ≤ mem_succ_of_bounded_iteration F R := fun k l => (Function.iterate_add_apply F k 61 R).ge.trans (up g R _ 99)
  obtain ⟨s1, s2⟩ := height_growth_bounds_iff.1 auxiliary_height_bound
  refine ⟨H', ψ.map Int.cast, _, height_growth_bounds_mono_2 (l 1 (by omega)) auxiliary_height_bound, (polynomial_matrix_data_1.map (Int.castRingHom ℚ)).mono (l 1 (by omega)), valuation_parameter_iff.2 fun k =>
    AckermannBounds_1.is_dependent_over_set_mono_1 (dependence_sub g (definable_vector_combination g s1.1) (h_le_4472.mono (up g _ 0 2) k) (valuation_tuple_equivalent_mul_vec g s1.1 ((Fintype.card_fin _).trans_le s1.2.1)
      ((polynomial_matrix_data_1.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ)) s2 k)) (l 3 (by omega)), prime_degree_bounds_map_cast_int_matrix h hom' (fun x => ?_) (map_frobenius_matrix_equation hlo_149) ?_⟩
  · induction (mem_derivation_residue_set_top : x ∈ derivation_residue_set ⊤) using Submodule.span_induction with
    | mem _ h => obtain ⟨x, -, rfl⟩ := h; rw [lifted_matrix_mul_vec, ad_rat_cast_2, ad_rat_cast_2, ← matrix_transform_mul_1, ← matrix_transform_mul_1, hom']
    | zero => simp [ad_zero_2]
    | add x y _ _ a b => rw [ad_add_3, mulVec_add, ad_add_3, Matrix.mul_add, Matrix.add_mul, a, b]
    | smul c x _ a => rw [ad_smul_of_comm_ring, mulVec_smul, ad_smul_of_comm_ring, Matrix.mul_smul, Matrix.smul_mul, a]
  · rw [ideal_polynomial_data, matrix_transform_mul_1, ← mulVec_mulVec, ← Matrix.mul_assoc, show exists_positive_trace_ratio β *ᵥ _ = _ from par_102]
    exact (congrArg (· * exists_positive_trace_ratio β) z).trans (Matrix.zero_mul _)

theorem arithmetic_action_affine_shift {t : matrix_transformation_group D.n} (a : real_matrix_condition D.L D.y₀ t) (h : ThetaOrbitSeparation H D α z) :
    ThetaOrbitSeparation H D (exists_congruent_lift_of_small_coordinates ℚ t * α) (arithmeticAction_1 t z) ∧ ∀ x, exists_positive_trace_ratio (exists_congruent_lift_of_small_coordinates ℚ t * α) *ᵥ x + arithmeticAction_1 t z = arithmeticAction_1 t (exists_positive_trace_ratio α *ᵥ x + z) := by
  have e : exists_positive_trace_ratio (exists_congruent_lift_of_small_coordinates ℚ t) = exists_congruent_lift_of_small_coordinates ℝ t := Matrix.ext fun _ _ => Rat.cast_intCast _
  have k : ∀ x, exists_positive_trace_ratio (exists_congruent_lift_of_small_coordinates ℚ t * α) *ᵥ x + arithmeticAction_1 t z = arithmeticAction_1 t (exists_positive_trace_ratio α *ᵥ x + z) := fun x => by
    rw [matrix_transform_mul_1, e, ← mulVec_mulVec]; exact (mulVec_add _ _ _).symm
  refine ⟨⟨fun x => by rw [Matrix.mul_assoc, h.lie, ← Matrix.mul_assoc, mul_ad_eq_ad_mul a, mulVec_mulVec, Matrix.mul_assoc], ⟨?_, Top.U.weighted_submodule_bot_iff.2 fun φ ψ => ?_⟩,
    fun x u => k x ▸ a.2.le ⟨_, h.mem x u, rfl⟩⟩, k⟩
  · rw [matrix_transform_mul_1, e, ← Matrix.mul_assoc, show ad D.L ℝ (arithmeticAction_1 t z) * exists_congruent_lift_of_small_coordinates ℝ t = _ from (mul_ad_eq_ad_mul a z).symm, Matrix.mul_assoc, h.exists_common_valuation_denominator.1, Matrix.mul_zero]
  · rw [show arithmeticAction_1 t z = exists_positive_trace_ratio (exists_congruent_lift_of_small_coordinates ℚ t) *ᵥ z from e ▸ rfl, linear_map_comp_rat_mul_vec, linear_map_comp_rat_mul_vec, mulVec_mulVec, ← mul_ad_eq_ad_mul a, ← mulVec_mulVec, Top.U.weighted_submodule_bot_iff.1 h.exists_common_valuation_denominator.2,
      mulVec_zero]
variable (lv : finite_scale_index.F.CanonicalHeights_1) (exists_valuation_comparison_family : RationalBoxApproximation.dehomogenization_coeff_spec_1) (exists_bezout_on_zero_locus : B.finite_encoding_bound)
include lv
theorem exists_uniform_integral_span_bound {M Γ} (M0 : 0 < M) (u : D.norm_kronecker_eq_mul M ≤ Γ) (v : Γ ≤ D.norm_kronecker_eq_mul 1) : is_arithmetic_subgroup D.L D.y₀ Γ := let ⟨_, T, _, h⟩ := PolynomialMethods.F.index (D := D) lv M0
  ⟨fun _ g => RationalBoxApproximation.algebraic_adjoin_of_dimension_gap lv (v g), T, T.finite_toSet, fun γ g => (h γ g).imp fun _ a => ⟨a.1, u a.2⟩⟩
include exists_valuation_comparison_family exists_bezout_on_zero_locus
theorem power_series_map_of_derivations (n1 : SiegelGeometry.F.exists_symplectic_action_with_shift) : general_type_finite_sup_condition := fun D M Γ M0 u v S V W o l => by
  obtain ⟨n, -⟩ := exists_bezout_on_zero_locus D Γ (exists_uniform_integral_span_bound lv M0 u v)
  obtain ⟨-, -, -, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := n1 _ _ _ n
  refine ⟨⟨o.1, Set.subset_inter o.2.1 l.1.2⟩, fun Y ⟨a, b⟩ c => by_contra fun d => ?_⟩
  have := o.2.2 Y a ⟨c, d⟩ (b.trans Set.inter_subset_left)
  have e : matrix_domain_condition D.L D.y₀ Γ = SiegelGeometry.F.matrix_domain_condition D.X (RationalBoxApproximation.finite_closure_of_mul_sub_mul D Γ) := by
    unfold matrix_domain_condition; rw [show Closed_1 D.L D.y₀ Γ = _ from funext fun W => propext (exists_valuation_comparison_family D Γ v W)]; rfl
  have e' : dim D.L D.y₀ Γ = SiegelGeometry.F.dim D.X (RationalBoxApproximation.finite_closure_of_mul_sub_mul D Γ) := by unfold dim exists_convex_interpolation_data; rw [e]; rfl
  have p := (polynomial_bound_by_sixth_power W (e ▸ o.1)).2 Y (e ▸ a) ⟨c, d⟩
  have q := Nat.sInf_le (s := {m | ∃ S, dyadic_derivation_condition D.L D.y₀ Γ S ∧ Y ⊆ S ∧ dim D.L D.y₀ Γ S = m}) ⟨S, l.1.1, b.trans Set.inter_subset_right, rfl⟩
  obtain ⟨S', r1, r2, r⟩ := Nat.sInf_mem (s := {m | ∃ S, dyadic_derivation_condition D.L D.y₀ Γ S ∧ W ⊆ S ∧ dim D.L D.y₀ Γ S = m}) ⟨_, S, l.1.1, l.1.2, rfl⟩
  have := power_growth_estimate_of_le_pow _ _ (l.2 ⟨r1, r2⟩)
  rw [← e'] at p this
  unfold local_derivation_defect at *
  omega
theorem exists_polynomial_relations_of_integral (symplectic_comparison_of_auxiliary_bounds : bounded_relation_of_valuation_cover) (zero_free_polydisc_iff_ring_bifiltration : RationalBoxApproximation.analytic_differential_condition_15) : polynomial_extension_condition_42 := fun F g re affine_lie_morphism_of_torsion_fixed D C M R sd not_countable_image_ball l Γ u v S ⟨B, evr_100, blm_100, e⟩ => by
  obtain ⟨Y, nm, rfl, -⟩ := not_countable_image_ball.exists_bounded_rational_witness not_countable_image_ball
  have g' := g.toGradedFractionGenerators
  have exists_injective_matrix_extension : InvariantLieSubalgebra R (Submodule.span ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero '' B)) := Submodule.span_mono (Set.forall_mem_image.2 fun a h => ⟨Submodule.subset_span ⟨a, h, rfl⟩,
    fun i => AckermannBounds_1.exists_int_eq_coordinate (by exact_mod_cast evr_100 a h i) (prime_finset_condition_6.blm_100 sd.1)⟩)
  change D.Sub (Submodule.span ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero '' B)) at blm_100
  change S = mem_of_iterate_smul_relation Γ (exists_uniform_specialization_bounds D.L D.y₀ (Submodule.span ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero '' B))) at e
  generalize Submodule.span ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero '' B) = U at *
  subst e
  have b := contains_special_linear_iterate g' sd.1
  rcases (exists_uniform_specialization_bounds D.L D.y₀ U).eq_empty_or_nonempty with o | o
  · refine ⟨{1}, fun P p => p ▸ ⟨totalDegree_one.le.trans (Nat.zero_le _), fun m => ?_⟩, by simp [o, mem_of_iterate_smul_relation]⟩
    classical
    rw [coeff_one]
    split_ifs
    exacts [eq_one_iff_eventually_eq_one (b 99), AckermannBounds_1.zero_is_dependent (prime_finset_condition_6.blm_100 (b 99))]
  have c := (symplectic_comparison_of_auxiliary_bounds D M _ _ _ l.1 l.2.1 ((Y.C D).base M l.1 l.2.1).1 _).2 (And.imp_right (fun e => RationalBoxApproximation.saturation_eq_self_iff.2 fun γ h => RationalBoxApproximation.saturation_eq_self_iff.1 e γ (u h))
    (((zero_free_polydisc_iff_ring_bifiltration D Γ v).2.1 _).1 ((exists_valuation_comparison_family D Γ v _).1 ((exists_bezout_on_zero_locus D Γ (exists_uniform_integral_span_bound lv l.1 u v)).2.2.1 _ ⟨U, blm_100, o, rfl⟩).1)))
  obtain ⟨H, α, z, h1, h2, h3, h4, h5⟩ := affine_lie_morphism_of_torsion_fixed D R U sd exists_injective_matrix_extension blm_100 o
  have n := (Fintype.card_fin _).trans_le (sd.2.1.1.trans (diagonal_exponent_le_add_one g' R))
  have exists_square_decomposition_of_quartic : Ari_100 M (F^[2] R) := ⟨l.1, l.2.1, l.2.2.trans (up g' R 0 2)⟩
  have plane_curve_valuation_transfer := height_growth_bounds_mono_2 (up g' R 0 2) sd
  have monomial_product_adds_weights := height_growth_bounds_mono_2 (up g' R 1 2) h1
  have r1 := (nm.nm D M _ plane_curve_valuation_transfer exists_square_decomposition_of_quartic).r.trans (g.pair_eq_code_of_equality _)
  have d : bounded_automorphy_condition (A 30 (F^[3] R)) (joint_value_condition (mem_of_iterate_smul_relation Γ (exists_uniform_specialization_bounds D.L D.y₀ U)) ((Y.C D).θ M) ((Y.C D).θ M)) := by
    rintro _ _ _ q w ⟨_, ⟨γ, a, x, m, rfl⟩, s, s', s0, s1, rfl⟩
    obtain ⟨t, t1, t2, matrix_submodule_bound_combined⟩ := ((re D R sd).2.2 M l.1 l.2.2).2 γ (v a)
    obtain ⟨x, x1, rfl⟩ := h5.le m
    obtain ⟨p1, p2⟩ := arithmetic_action_affine_shift (RationalBoxApproximation.algebraic_adjoin_of_dimension_gap lv t2) h4
    have sg : WeightedIrreducibilityBounds (F R) t.1 := fun i j => AckermannBounds_1.exists_int_eq_coordinate (t1 i j).1 (prime_finset_condition_6.blm_100 (b 1))
    have := box_parametrization_principle.number_field_valuation_condition_holds_6.coordinate_row_pairing (b 3)
    have : ScaleDominates (coordinate_row_pairing (b 3)) ((Y.C D).r M) 0 := ⟨r1⟩
    have : ScaleDominates (coordinate_row_pairing (b 3)) ((Y.C H).r M) 0 := ⟨(nm.nm H M _ monomial_product_adds_weights exists_square_decomposition_of_quartic).r.trans (g.pair_eq_code_of_equality _)⟩
    have : ScaleDominates (coordinate_row_pairing (b 3)) (F (F^[2] R)) 0 := ⟨le_rfl⟩
    have dg := PolynomialMethods.F.expression_bound_mono (nm.transfer_invariant_valuation_predicate H D (exists_congruent_lift_of_small_coordinates ℚ t * α) (arithmeticAction_1 t z) M M _ monomial_product_adds_weights plane_curve_valuation_transfer exists_square_decomposition_of_quartic exists_square_decomposition_of_quartic (weighted_bounds_mul g' (b 1) n (sg.map (Int.castRingHom ℚ)) h2)
      (valuation_parameter_iff.2 (valuation_tuple_equivalent_mul_vec g' (b 1) n (sg.map (Int.castRingHom ℝ)) (valuation_parameter_iff.1 h3))) p1) (g.pair_eq_code_of_equality _)
    simp only [p2] at dg
    have := (HasBoundedRelationComplexity.reindex_bounded_family (s := coordinate_row_pairing (b 3)) dg).comp
    obtain ⟨k, com_109, shifted_commutator_sandwich_eq_zero⟩ := (((Y.C D).base M l.1 l.2.1).1.sep _ (RationalBoxApproximation.matrix_action_mem_of_maps_le lv t2 m.1) _ (RationalBoxApproximation.matrix_action_mem_of_maps_le lv (v a) m.1)).2
      ⟨_, PolynomialMethods.F.isi_100 lv t t2 _ matrix_submodule_bound_combined, by rw [← RationalBoxApproximation.matrix_mul_action_eq_comp_apply, inv_mul_cancel_right, mul_inv_cancel_left]⟩
    obtain ⟨_, ⟨x', deformed_anticommutator, _, j, -, eventually_eq_of_equal_invariants, i⟩, c, c0, i'⟩ := (quotient_mem_of_not_exceptional (coordinate_row_pairing (b 3)) 30 : bounded_automorphy_condition _ fun p : (_ → ℂ) × (_ → ℂ) => ∃ a, joint_value_condition H.X ((Y.C H).θ M)
      (fun x => (Y.C D).θ M (arithmeticAction_1 t (exists_positive_trace_ratio α *ᵥ x + z))) (a, p.1) ∧ ∃ c : ℂ, ¬ c = 0 ∧ p.2 = c • p.1) _ _ _ q w
      ⟨_, ⟨x, x1, 1, s * k, one_ne_zero, mul_ne_zero s0 com_109, Prod.ext rfl (by rw [mul_smul, ← shifted_commutator_sandwich_eq_zero])⟩, s' / s, div_ne_zero s1 s0, by
        rw [smul_smul, div_mul_cancel₀ _ s0]⟩
    replace i := congrArg Prod.snd i
    exact ⟨_, ⟨t, by simpa using mul_mem a (inv_mem (u matrix_submodule_bound_combined)), _, h5.ge ⟨x', deformed_anticommutator, rfl⟩, rfl⟩, j, c * j, eventually_eq_of_equal_invariants, mul_ne_zero c0 eventually_eq_of_equal_invariants,
      Prod.ext i (i'.trans (by rw [mul_smul]; exact congrArg _ i))⟩
  obtain ⟨T, t, e⟩ := c
  refine ⟨{G | ZeroFreePolydisc (A 11 (A 30 (F^[3] R))) G ∧ ∀ y ∈ mem_of_iterate_smul_relation Γ (exists_uniform_specialization_bounds D.L D.y₀ U), ∀ s : ℂ, s ≠ 0 → eval (s • (Y.C D).θ M y) G = 0},
    fun P p => PadicComplexRealization.zero_free_polydisc_mono p.1 ?_, Set.Subset.antisymm (fun y a => ⟨(e.le a).1, fun P p => PadicComplexRealization.eval_smul_eq_zero_of_ne_zero (p.2 y a)⟩) fun y a => e.ge ⟨a.1, fun f o => ?_⟩⟩
  · rw [NumberFieldPolynomials_5.iterate_bound_add]
    exact (generated_subring_le g' (n := 5) (by omega) _).trans ((Function.iterate_add_apply F 5 3 R).ge.trans (up g' R 8 99))
  · obtain ⟨j, P, p, -, rfl⟩ := t o
    exact PolynomialMethods.F.zero_free_polydisc_estimate (box_parametrization_principle.cont_diff_and_polynomial_of_linear_generators ℂ) box_parametrization_principle.eval_eq_zero_of_mapped_theta_vanishing (NumberFieldPolynomials_5.exi_138 (b 3)) le_rfl (NumberFieldPolynomials_5.polynomial_sum_range_bound r1) d _ (fun G x w => one_smul ℂ ((Y.C D).θ M y) ▸ a.2 G ⟨x, w⟩ 1) j P p
      fun y w => (e.le w).2 _ o

end PolynomialMethods.Q

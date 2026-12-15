import P.ExistsCommonExceptionalInteger_M22570
import P.BasePointIdeal_M66504
import P.IsIntegralOfPrimeLocalTests_M52667

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PolynomialMethods.U.CoordinateComplexityBounds
open finite_scale_index finite_scale_index.RationalBoxApproximation Matrix MvPolynomial PolynomialMethods.K Set
open PolynomialMatrix_4 (is_relative_polynomial_zero_locus CommonFormallyEtaleHypersurfaceChart)
open SiegelGeometry (HomogeneousEliminationData)
open SiegelGeometry.F (exists_valuation_comparison_family FilteredMatrixExpansion)
variable {D E : IsHypersurfacePresentation} {j R R' : ℕ} {e : Fin j × Fin D.n ≃ Fin E.n}

theorem dependent_mono_1 {K : Type} [CommRing K] {z : K} (h : is_dependent_over_set R z) (l : R ≤ R') : is_dependent_over_set R' z :=
  h.imp fun _ p => ⟨p.1, p.2.1.trans l, fun i => (p.2.2.1 i).trans (Int.ofNat_le.2 l), p.2.2.2⟩
theorem height_growth_bounds_mono_1 (h : HeightGrowthBounds D R) (l : R ≤ R') : HeightGrowthBounds D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun i => dependent_mono_1 (h.2.2 i) l⟩
theorem dependent_of_idempotent {K : Type} [CommRing K] (b : ContainsSpecialLinear_1 R) {z : K} (h : z * z = z) : is_dependent_over_set R z := by
  have : (2 : ℤ) ≤ R := by exact_mod_cast le_trans (by decide) b
  refine ⟨.X ^ 2 - .X, fun e => by simpa [Polynomial.coeff_X] using congrArg (·.coeff 2) e,
    le_trans (by compute_degree) (Int.ofNat_le.1 this), fun i => ?_, by simp [sq, h]⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X, abs_le]
  split_ifs <;> omega
theorem le_fixed_subfield (R : ℕ) : R ≤ fixed_subfield R := (lt_ack_right _ R).le
theorem exists_bounded_orbit {α : Type} (z : complex_coordinate_condition E.n α) : (block_diagonal_adjoint e fun i a => z (e (i, a))) = z := funext fun k => congrArg z (e.apply_symm_apply k)
theorem block_diagonal_adjoint_apply_2 {α : Type} (p : Fin j → complex_coordinate_condition D.n α) (i) : (fun a => block_diagonal_adjoint e p (e (i, a))) = p i := funext fun a => by
  simp only [block_diagonal_adjoint, Equiv.symm_apply_apply]
variable (e) in
def weighted_derivative_sequence (i : Fin j) : Matrix (Fin D.n) (Fin E.n) ℚ := of fun a k => if e (i, a) = k then 1 else 0
theorem weighted_projection_mul_vec (h : TupleClosureAxioms e) (i) : ThetaOrbitSeparation E D (weighted_derivative_sequence e i) 0 ∧ ∀ z, exists_positive_trace_ratio (weighted_derivative_sequence e i) *ᵥ z + 0 = fun a => z (e (i, a)) := by
  have k : ∀ z, weighted_derivative_sequence e i *ᵥ z = fun a => z (e (i, a)) := fun z => funext fun a => by simp [weighted_derivative_sequence, mulVec, dotProduct]
  have k' : ∀ z, exists_positive_trace_ratio (weighted_derivative_sequence e i) *ᵥ z + 0 = fun a => z (e (i, a)) := fun z => funext fun a => by
    simp [weighted_derivative_sequence, exists_positive_trace_ratio, mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ)]
  refine ⟨⟨fun x => ext_iff_mulVec.2 fun y => ?_, ⟨by simp [ad], ?_⟩, fun z u => k' z ▸ (h.2.1 _).1 ((exists_bounded_orbit z).symm ▸ u) i⟩, k'⟩
  · have := h.1 ℚ (fun i a => x (e (i, a))) fun i a => y (e (i, a))
    rw [exists_bounded_orbit, exists_bounded_orbit] at this
    rw [← mulVec_mulVec, ← mulVec_mulVec, this, k, k, k, block_diagonal_adjoint_apply_2]
  · refine Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => ?_
    rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨(local_approximation_bound.bot_lie_subspace_properties (exists_valuation_adapted_coordinates D)).2.1, zero_mem _⟩ : D.subobject_of_weighted_submodule 0 ≤ ⊥) u), mulVec_zero]
theorem theta_height_comparison (finite_closure_of_mul_sub_mul : number_field_valuation_condition_21) (h_loc_10991 : combined_theta_image_and_orbit_condition) {S : DerivationEmbeddingInvariance} (N : ExplicitInequalities_1 fixed_subfield S) (h : TupleClosureAxioms e) (d : HeightGrowthBounds D R) (d' : HeightGrowthBounds E R) (eventually_eq_of_equal_invariants : 0 < j) (l : j ≤ fixed_subfield R) :
    bounded_automorphy_condition (A 27 (fixed_subfield R)) (joint_value_condition E.X ((S.C E).θ 3) (exists_combined_theta_data e ((S.C D).θ 3))) := by
  have lv : Ari_100 3 R := ⟨three_pos, dvd_rfl, le_trans (by decide) d.1⟩
  have B := ((S.C D).base 3 three_pos dvd_rfl).1
  have B' := ((S.C E).base 3 three_pos dvd_rfl).1
  have := existential_polynomial_image_bound (d.1.trans (le_fixed_subfield R)) ((Fintype.card_fin _).trans_le (N.nm E 3 R d' lv).r)
    ((Fintype.card_fin _).trans_le (N.nm D 3 R d lv).r) finite_closure_of_mul_sub_mul l fun i => N.transfer_invariant_valuation_predicate E D (weighted_derivative_sequence e i) 0 3 3 R d' d lv lv
      (fun a k => dependent_of_idempotent d.1 (by simp only [weighted_derivative_sequence, of_apply]; split_ifs <;> simp)) (fun _ => dependent_of_idempotent d.1 (mul_zero (0 : ℝ))) (weighted_projection_mul_vec h i).1
  simp only [(weighted_projection_mul_vec h _).2] at this
  refine (congrArg (bounded_automorphy_condition _) (funext fun p => propext ?_)).mpr this
  refine ⟨fun ⟨y, u, s, t, s0, t0, o⟩ => ⟨t, t0, _, fun i => ⟨y, u, s, 1, s0, one_ne_zero, Prod.ext (congrArg Prod.fst o :)
    (one_smul _ _).symm⟩, congrFun (congrArg Prod.snd o :)⟩, fun ⟨t, t0, u, g, o⟩ => ?_⟩
  choose y m s s' s0 t' q using g
  have x := fun i => (h.2.1 _).1 ((exists_bounded_orbit (y i)).symm ▸ m i)
  choose a a0 r using fun i => show HomogeneousEliminationData ((S.C D).θ 3 fun a => y ⟨0, eventually_eq_of_equal_invariants⟩ (e (i, a))) ((S.C D).θ 3 fun a => y i (e (i, a))) from
    let ⟨γ, g, k⟩ := (B'.sep _ (m ⟨0, eventually_eq_of_equal_invariants⟩) _ (m i)).1 ⟨(s i)⁻¹ * s ⟨0, eventually_eq_of_equal_invariants⟩, mul_ne_zero (inv_ne_zero (s0 i)) (s0 _), by
      rw [mul_smul, eq_inv_smul_iff₀ (s0 i)]
      exact (congrArg Prod.fst (q i) :).symm.trans (congrArg Prod.fst (q ⟨0, eventually_eq_of_equal_invariants⟩) :)⟩
    let ⟨β, c, _, w, z⟩ := ((h_loc_10991 D E j e (S.C D) h).2.2.2 _ _).1 ⟨γ, g, _, (exists_bounded_orbit _).symm, (exists_bounded_orbit _).trans k⟩ i
    (B.sep _ (x _ i) _ (x i i)).2 ⟨β, c, w ▸ z⟩
  refine ⟨_, m ⟨0, eventually_eq_of_equal_invariants⟩, _, t * ∏ i, s' i * a i, s0 ⟨0, eventually_eq_of_equal_invariants⟩, mul_ne_zero t0 (Finset.prod_ne_zero_iff.2 fun i _ =>
    mul_ne_zero (t' i) (a0 i)), Prod.ext (congrArg Prod.fst (q ⟨0, eventually_eq_of_equal_invariants⟩) :) (funext fun c => (o c).trans ?_)⟩
  simp only [show ∀ i, u i = _ from fun i => (congrArg Prod.snd (q i) :), r, exists_combined_theta_data, Pi.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib, mul_assoc]
theorem specializes_of_normalized_monomials {F : ℕ → ℕ} (g : GradedFractionGenerators F) (b : ContainsSpecialLinear_1 R) (i n : ℕ) {k x : ℕ} (h : x ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining i) (l : k ≤ 9 * n := by omega) :
    A k x ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining (n + i) :=
  (generated_subring_le g l x).trans ((g.mono.iterate n h).trans_eq (Function.iterate_add_apply F n i R).symm)

theorem valuation_approximation_degree_bound {F : ℕ → ℕ} (g : GradedFractionGenerators F) (b : ContainsSpecialLinear_1 R) (k x i j : ℕ) [ScaleDominates (product_coordinate_model_of_automorphic_norm g b) k i] [ScaleDominates (product_coordinate_model_of_automorphic_norm g b) x j] :
    ScaleDominates (product_coordinate_model_of_automorphic_norm g b) (exists_ring_maps_with_nilpotent_images k x) (1 + (max j i + 1)) :=
  ⟨(norm_word_sum_le k x).trans ((ack_le_ack (by omega) le_rfl).trans (specializes_of_normalized_monomials g b _ 1 (k := 1) (o097893 _ _ _ le_rfl)))⟩
theorem scale_dominates_iterate_1 {F : ℕ → ℕ} (g : GradedFractionGenerators F) (b : ContainsSpecialLinear_1 R) (n x i : ℕ) [ScaleDominates (product_coordinate_model_of_automorphic_norm g b) x i] : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) (F^[n] x) (n + i) :=
  ⟨(g.mono.iterate n (o097893 (product_coordinate_model_of_automorphic_norm g b) x i le_rfl)).trans_eq (Function.iterate_add_apply F n i R).symm⟩
def is_degree_bound (F : ℕ → ℕ) : Prop := local_section_map_property fun D C M R => ∃ c k, PolynomialMethods.F.complex_matrix_bound_1 D M (C.θ M) (C.ζ M) c k ∧ k ≤ F^[9] R ∧
  ∀ δ, c δ 1 ≤ F^[19] (δ + R)
theorem uniform_arithmetic_bounds (submodule_bound_of_analytic_estimates : PolynomialMethods.F.field_matrix_condition) (exists_homogeneous_of_bounded_polynomial : PolynomialMethods.F.projective_image_growth_condition_1) {F : ℕ → ℕ} (ok : EffectiveMatrixTransfer F) : is_degree_bound F := fun D C M R sd not_countable_image_ball l => by
  obtain ⟨S, N, rfl, -⟩ := not_countable_image_ball.exists_bounded_rational_witness not_countable_image_ball
  obtain ⟨B, al⟩ := (S.C D).base M l.1 l.2.1
  have g := ok.transfer_invariant_valuation_predicate.1.toGradedFractionGenerators
  refine ⟨_, _, exists_homogeneous_of_bounded_polynomial D M _ _ _ l.1 l.2.1 B _ _ _ al (submodule_bound_of_analytic_estimates S D M l.1 l.2.1 _ (IntermediateField.mem_adjoin_simple_self ℚ _))
    (ok.exists_limit_polynomial_system D _ M R sd not_countable_image_ball l) (ok.complex_of_rooted_direction_system D _ M R sd not_countable_image_ball l) (le_trans (by decide) ((product_coordinate_model_of_automorphic_norm g sd.1).definable_vector_combination 1))
    ((Fintype.card_fin _).trans_le ((N.nm D M R sd l).r.trans (ok.transfer_invariant_valuation_predicate.1.pair_eq_code_of_equality R))), ?_, fun δ => ?_⟩
  · have : ScaleDominates (product_coordinate_model_of_automorphic_norm g sd.1) (F R) 1 := ⟨le_rfl⟩
    exact o097893 (product_coordinate_model_of_automorphic_norm g sd.1) _ 9
  · have b : ContainsSpecialLinear_1 (δ + R) := sd.1.trans le_add_self
    have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) (F R) 1 := ⟨g.mono le_add_self⟩
    have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) δ 0 := ⟨le_self_add⟩
    have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) D.n 0 := ⟨sd.2.1.1.trans le_add_self⟩
    have := valuation_approximation_degree_bound g b
    simp only [exists_auxiliary_polynomial_degree_bound]
    exact o097893 (product_coordinate_model_of_automorphic_norm g b) _ 19

theorem theta_auxiliary_polynomial_bound (fx : PolynomialMatrix_4.ThetaLevelHypotheses) (dq : SiegelGeometry.weighted_degree_sequence_condition.valuation_extension_condition_22) (lv : F.CanonicalHeights_1) (symplectic_comparison_of_auxiliary_bounds : bounded_relation_of_valuation_cover) (zero_free_polydisc_iff_ring_bifiltration : analytic_differential_condition_15) (fr : dehomogenization_coeff_spec_1) (eval_eq_zero_of_mapped_theta_vanishing : minimal_prime_count_and_generator_bounds) (finite_closure_of_mul_sub_mul : number_field_valuation_condition_21) (fl : power_series_valuation_hypothesis)
    (exists_uniform_valuation_bound_of_is_algebraic : auxiliary_coefficient_polynomial) (h_loc_10991 : combined_theta_image_and_orbit_condition) (par : bounded_homogeneous_relation) (key : arithmetic_family_specialization_condition) {F : ℕ → ℕ} (g1 : FixedFieldGeneratorBounds F) (uniform_arithmetic_bounds : is_degree_bound F) (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) (R : ℕ) (sd : HeightGrowthBounds D R)
    (not_countable_image_ball : UnitRatioConditions C) : polynomial_vanishing_on_lower_defect_sets D (C.θ 3) fun d => mem_succ_of_bounded_iteration F (d + R) := fun d V v dg => by
  classical
  obtain ⟨dyadic_quadratic_valuation_bound, rfl⟩ := not_countable_image_ball
  have N := dyadic_quadratic_valuation_bound.choose_spec
  have not_countable_image_ball : ∀ E, UnitRatioConditions (dyadic_quadratic_valuation_bound.choose.C E) := fun E => ⟨dyadic_quadratic_valuation_bound, rfl⟩
  generalize dyadic_quadratic_valuation_bound.choose = S at *
  have g := g1.toGradedFractionGenerators
  have b : ContainsSpecialLinear_1 (d + R) := sd.1.trans le_add_self
  have up : ∀ i {x}, x ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining i → fixed_subfield x ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining (i + 1) := fun i x l =>
    (g1.pair_eq_code_of_equality x).trans ((g.mono l).trans ((product_coordinate_model_of_automorphic_norm g b).resolution_step_of_smooth i).ge)
  have exi_119 : ∀ i, Ari_100 3 ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining i) := fun i => ⟨three_pos, dvd_rfl, le_trans (by decide) ((product_coordinate_model_of_automorphic_norm g b).definable_vector_combination i)⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) d 0 := ⟨le_self_add⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) R 0 := ⟨le_add_self⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) D.n 0 := ⟨sd.2.1.1.trans le_add_self⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) ((S.C D).r 3) 1 := ⟨(N.nm D 3 _ (height_growth_bounds_mono_1 sd le_add_self) (exi_119 0)).r.trans (up 0 le_rfl)⟩
  have := scale_dominates_iterate_1 g b
  obtain ⟨j, hj⟩ : ∃ j, j = exists_bounded_conjugate_cocharacter (Fintype.card (Fin ((S.C D).r 3))) d + D.n + 1 := ⟨_, rfl⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) j 8 := ⟨by rw [hj, exists_bounded_conjugate_cocharacter]; exact o097893 _ _ _⟩
  obtain ⟨E, e, h, matrix_transform_bound_mono_1⟩ := exists_uniform_valuation_bound_of_is_algebraic D j
  replace matrix_transform_bound_mono_1 := height_growth_bounds_mono_1 (matrix_transform_bound_mono_1 _ (height_growth_bounds_mono_1 sd (o097893 (product_coordinate_model_of_automorphic_norm g b) R 8)) (o097893 _ _ _)) (o097893 (product_coordinate_model_of_automorphic_norm g b) _ 9)
  have ne := N.nm E 3 _ matrix_transform_bound_mono_1 (exi_119 9)
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) ((S.C E).r 3) 10 := ⟨ne.r.trans (up 9 le_rfl)⟩
  have G : ∀ i, 14 ≤ i → bounded_automorphy_condition ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining i) (joint_value_condition E.X ((S.C E).θ 3) (exists_combined_theta_data e ((S.C D).θ 3))) := fun i l => P.expression_bound_condition_mono
    (theta_height_comparison finite_closure_of_mul_sub_mul h_loc_10991 N h (height_growth_bounds_mono_1 sd (o097893 _ _ _)) matrix_transform_bound_mono_1 (by omega) ((o097893 (product_coordinate_model_of_automorphic_norm g b) j 9).trans (le_fixed_subfield _)))
      ((specializes_of_normalized_monomials g b 10 3 (up 9 le_rfl)).trans ((product_coordinate_model_of_automorphic_norm g b).up (by omega)))
  obtain ⟨⟨𝒯, m⟩, -, cl, -⟩ := h_loc_10991 D E j e (S.C D) h
  have B := ((S.C E).base 3 three_pos dvd_rfl).1
  have c1 := fun W => (symplectic_comparison_of_auxiliary_bounds E 3 _ _ _ three_pos dvd_rfl B W).trans (cl W)
  have spe_100 : E.norm_kronecker_eq_mul 3 ≤ E.norm_kronecker_eq_mul 1 := fun _ u => mem_unit_bound_of_transformation lv (algebraic_adjoin_of_dimension_gap lv u)
  have c2 : Closed_1 E.L E.y₀ (E.norm_kronecker_eq_mul 3) = SiegelGeometry.F.Closed_1 E.X (exists_valuation_comparison_family (exists_combined_theta_data e ((S.C D).θ 3))) := funext fun W => propext
    ((fr E _ spe_100 W).trans (((zero_free_polydisc_iff_ring_bifiltration E _ spe_100).2.1 W).trans (cl W)))
  choose P k p0 shifted_commutator_sandwich_eq_zero mul_106 p1 p2 using par (Fin ((S.C D).r 3)) (mollify_support_and_fderiv D ((S.C D).θ 3) V) d j _ ((product_coordinate_model_of_automorphic_norm g b).definable_vector_combination 8) (o097893 _ _ _) (o097893 _ _ _) (o097893 _ _ _)
  have map_zeta_ratio_inv_action : is_relative_polynomial_zero_locus E.X (exists_combined_theta_data e ((S.C D).θ 3)) univ ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 15) {z ∈ E.X | ∀ c, eval (exists_combined_theta_data e ((S.C D).θ 3) z ∘ c) (P c) = 0} :=
    ⟨range fun c => rename c (P c), forall_mem_range.2 fun c => ⟨⟨k c, (shifted_commutator_sandwich_eq_zero c).trans (specializes_of_normalized_monomials g b 10 5 (o097893 _ _ _)),
      (mul_106 c).rename_isHomogeneous⟩, fun _ => trivial⟩, by simp only [forall_mem_range, eval_rename]⟩
  obtain ⟨K, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := exists_countable_field_of_dependents fl ((product_coordinate_model_of_automorphic_norm g b).definable_vector_combination 14)
  have determinant_product_equations_of_fintype := bounded_family_of_filtered_expansion dq f2 (fraction_field_evaluation ((product_coordinate_model_of_automorphic_norm g b).definable_vector_combination 15) (o097893 _ _ _) (o097893 _ _ _) eval_eq_zero_of_mapped_theta_vanishing finite_closure_of_mul_sub_mul (PolynomialMethods.K.P.expression_bound_condition_mono (bounded_joint_values_symm ((product_coordinate_model_of_automorphic_norm g b).definable_vector_combination 14) (o097893 _ _ _)
    (o097893 _ _ _) (G 14 le_rfl)) (specializes_of_normalized_monomials g b 14 1 le_rfl)) map_zeta_ratio_inv_action ((c1 _).2 (closed_and_bounded_of_bounded_family map_zeta_ratio_inv_action).1)) fun σ f y u => by
    obtain ⟨y', a, -, -, t, -, o⟩ := exists_common_filtered_expansion (G 14 le_rfl) (fun z w => f z (map_ring_bifiltration_exp_mul_exp z w)) u.1
    refine ⟨y', u, ⟨a.2.1, fun c => ?_⟩, a.2.2⟩
    have := (map_eval σ.toRingHom _ (P c)).symm.trans ((congrArg _ (u.2 c)).trans (map_zero _))
    rw [show map σ.toRingHom (P c) = P c from MvPolynomial.ext _ _ fun n => (coeff_map _ _ _).trans
      (p1 c σ (fun z w => f z (map_ring_bifiltration_exp_mul_exp z (dependent_mono_1 w (specializes_of_normalized_monomials g b 9 5 (o097893 _ _ _))))) n)] at this
    rw [o]
    exact (ev_algebra_map_mul (mul_106 c) t _).trans (mul_eq_zero_of_right _ this)
  obtain ⟨c, _, uniform_arithmetic_bounds, -, deformed_anticommutator⟩ := uniform_arithmetic_bounds E _ 3 _ matrix_transform_bound_mono_1 (not_countable_image_ball E) (exi_119 9)
  obtain ⟨tez_100, ω, twm_100, analytic_tensor_entry, invariant_period_coefficient⟩ := (uniform_arithmetic_bounds _ le_rfl spe_100 _ (c2 ▸ (closed_and_bounded_of_bounded_family map_zeta_ratio_inv_action).1)).2 _ _ 1 K one_pos f1
    (map_ring_bifiltration_exp_mul_exp _ (dependent_mono_1 ne.ζ ((up 9 le_rfl).trans (product_coordinate_model_of_automorphic_norm g b).up))) determinant_product_equations_of_fintype
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) (A 27 ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 15)) 18 := ⟨specializes_of_normalized_monomials g b 15 3 le_rfl⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) (A 1 ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 14)) 15 := ⟨specializes_of_normalized_monomials g b 14 1 le_rfl⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) (A 27 ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 40)) 43 := ⟨specializes_of_normalized_monomials g b 40 3 le_rfl⟩
  simp only [Nat.cast_one, div_one, Real.rpow_one, ← Nat.cast_mul, Nat.cast_le] at twm_100
  replace twm_100 := twm_100.trans ((Nat.mul_le_mul_right _ (deformed_anticommutator _)).trans (o097893 (product_coordinate_model_of_automorphic_norm g b) _ 40))
  unfold ValuationExtensionWithFrame domain_pair_condition local_derivation_defect dim exists_convex_interpolation_data matrix_domain_condition at invariant_period_coefficient
  unfold domain_pair_condition local_derivation_defect dim exists_convex_interpolation_data matrix_domain_condition at tez_100 analytic_tensor_entry
  rw [c2] at tez_100 analytic_tensor_entry invariant_period_coefficient
  obtain ⟨Θ, t1, t2⟩ := key D E j e (S.C D) h _ ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 55) V _ ((product_coordinate_model_of_automorphic_norm g b).definable_vector_combination 55) (o097893 _ _ _) (hj ▸ Nat.lt_succ_self _) v (closed_and_bounded_of_bounded_family map_zeta_ratio_inv_action).1
    (fun q u => ⟨(h.2.1 q).2 fun i => differential_continuity_condition.ControlledDifferentialFactorization.closed_subset_cone v.1 (u i), fun c => by
      simpa only [exists_combined_theta_data, block_diagonal_adjoint_apply_2, Function.comp_def] using
        p2 c _ _ _ _ V ((S.C D).base 3 three_pos dvd_rfl).1.model v rfl dg q u⟩)
    (fun W l w => PolynomialMethods.F.homogeneous_relation_of_integral_extension ⟨fx.siegel_algebra_condition, fx.siegel_algebra_condition_1, fx.complex_norm_data, fx.siegel_field, fx.level_subgroup_1, fx.siegel_finiteness, fx.symplectic_shift, fx.binary_polynomial_1, fx.finite_place_chordal_laws, fx.siegel_dedekind_data, fx.siegel_field_condition⟩ m w
      fun c => ⟨P c, k c, p0 c, mul_106 c, fun y u => (l u).2 c⟩)
    ⟨tez_100, Nat.cast_le.2 (analytic_tensor_entry.trans (twm_100.trans (product_coordinate_model_of_automorphic_norm g b).up)), fun W w c => by
      obtain ⟨⟨Z, mixed_anticommutator_eq_scaled_delta, y2⟩, -⟩ := invariant_period_coefficient W w
      obtain ⟨Q, q⟩ := (differentiable_function_integral_estimate.A.component_count_le fx m (δ := (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 45) (exists_polynomial_relations_of_integral ((product_coordinate_model_of_automorphic_norm g b).definable_vector_combination 15) (o097893 _ _ _) (o097893 _ _ _) eval_eq_zero_of_mapped_theta_vanishing finite_closure_of_mul_sub_mul (G 15 (by omega)) m)
        (o097893 _ _ _) (o097893 _ _ _) (differentiable_function_integral_estimate.A.local_mean_square_mono (fraction_field_evaluation ((product_coordinate_model_of_automorphic_norm g b).definable_vector_combination 40) (o097893 _ _ _) (o097893 _ _ _) eval_eq_zero_of_mapped_theta_vanishing finite_closure_of_mul_sub_mul (G 40 (by omega))
          (differentiable_function_integral_estimate.A.local_mean_square_mono (closed_and_bounded_of_bounded_family mixed_anticommutator_eq_scaled_delta).2 twm_100) ((c1 Z).1 (closed_and_bounded_of_bounded_family mixed_anticommutator_eq_scaled_delta).1)) (o097893 _ _ _))).2 W y2 c
      exact ⟨_, Q, Nat.cast_le.2 (by rw [differentiable_function_integral_estimate.A.transfer_of_algebraic_independent_images]; exact o097893 _ _ _), q⟩⟩
  exact ⟨Θ, singular_etale_chart_mono_1 t1 (specializes_of_normalized_monomials g b 55 44 le_rfl), t2⟩
theorem rational_submodule_coefficient_relation (fx : PolynomialMatrix_4.ThetaLevelHypotheses) (dq : SiegelGeometry.weighted_degree_sequence_condition.valuation_extension_condition_22) (lv : F.CanonicalHeights_1) (symplectic_comparison_of_auxiliary_bounds : bounded_relation_of_valuation_cover) (zero_free_polydisc_iff_ring_bifiltration : analytic_differential_condition_15) (fr : dehomogenization_coeff_spec_1) (eval_eq_zero_of_mapped_theta_vanishing : minimal_prime_count_and_generator_bounds) (finite_closure_of_mul_sub_mul : number_field_valuation_condition_21) (fl : power_series_valuation_hypothesis) :
    auxiliary_polynomial_criterion := fun exists_uniform_valuation_bound_of_is_algebraic h_loc_10991 par key submodule_bound_of_analytic_estimates exists_homogeneous_of_bounded_polynomial _ ok => theta_auxiliary_polynomial_bound fx dq lv symplectic_comparison_of_auxiliary_bounds zero_free_polydisc_iff_ring_bifiltration fr eval_eq_zero_of_mapped_theta_vanishing finite_closure_of_mul_sub_mul fl exists_uniform_valuation_bound_of_is_algebraic h_loc_10991 (polynomial_bound_of_identity par) key ok.transfer_invariant_valuation_predicate.1 (uniform_arithmetic_bounds submodule_bound_of_analytic_estimates exists_homogeneous_of_bounded_polynomial ok)

end PolynomialMethods.U.CoordinateComplexityBounds

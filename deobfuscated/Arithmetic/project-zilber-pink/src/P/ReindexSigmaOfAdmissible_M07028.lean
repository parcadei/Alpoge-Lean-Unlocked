import P.PolynomialBoundOfHeightData_M79389
import P.StageBoundMono_M44305
import P.UniformMatrixEstimateOfArithmetic_M83979
import P.ExistsUniformValuationBoundOfIsAlgebra_M31104
import P.FiniteIndexSpanOfCoordinateMap_M49224

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra
open ArithmeticMatrix finite_scale_index finite_scale_index.L ArithmeticMatrix.PeriodDomainRepresentation SiegelGeometry.F ArithmeticMatrix.IndexedLocus MvPolynomial Module Matrix
open SiegelGeometry (HomogeneousEliminationData)
open PolynomialMethods (ContainsSpecialLinear_1 is_dependent_over_set HeightGrowthBounds mem_succ_of_bounded_iteration)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem subalgebra_compatibility_bound (x : LieHeightHypotheses) (weighted_monomial_mem : fib_100.tagged_matrix_inverse_separation_condition) {D : IsHypersurfacePresentation} {c N' : ℕ} (hN : ∀ (U V : RootCorootAxioms D.n) y, D.lie_subspace_compatible U y → D.lie_subspace_compatible V y → D.lie_subspace_compatible (U ⊔ V) y →
    (∃ n ≤ c, D.subalgebra_compatibility U n) → (∃ n ≤ c, D.subalgebra_compatibility V n) → ∃ n ≤ N', D.subalgebra_compatibility (U ⊔ V) n) {U : RootCorootAxioms D.n} {y y' t} (h : D.lie_subspace_compatible U y)
    (s : D.analytic_sequence_of_auxiliary_hypotheses U y ⊆ D.analytic_sequence_of_auxiliary_hypotheses (D.subobject_of_weighted_submodule y) y) (w : y' ∈ D.analytic_sequence_of_auxiliary_hypotheses U y) (p : fib_100.ComplexVectorPairData D U t y') (exi_145 : ∃ n ≤ c, D.subalgebra_compatibility U n) (cont_diff_at_smul_fderiv_apply : H.projective_point_field_condition D y' c) :
    ∃ V, D.lie_subspace_compatible V y ∧ D.analytic_sequence_of_auxiliary_hypotheses V y ⊆ D.analytic_sequence_of_auxiliary_hypotheses (D.subobject_of_weighted_submodule y) y ∧ D.dyadic_quadratic_valuation_bound U y < D.dyadic_quadratic_valuation_bound V y ∧ ∃ n ≤ N', D.subalgebra_compatibility V n := by
  obtain ⟨V, m, v0, v1, v2, v3, le_mul_pow_succ_of_div_le⟩ := cont_diff_at_smul_fderiv_apply
  have h' := lie_subspace_compatibility_transfer h w
  have nm := lie_compatible_of_small_range (small_range_sequence_of_det h.1)
  have am := ((x.polynomial_matrix_data_5 D _ y).1 (small_range_sequence_of_det h.1)).1 y' (s w)
  have homogeneous_eval_ne_zero_and_place : V ≤ D.subobject_of_weighted_submodule y := v2.trans (sInf_le ⟨am.2.1, am.2.2⟩)
  have k : D.lie_subspace_compatible (U ⊔ V) y' := by
    refine ⟨w.1, fun a ha b hb => ?_, fun a ha => ?_⟩
    · obtain ⟨a, a1, a', a2, rfl⟩ := Submodule.mem_sup.1 ha
      obtain ⟨b, evr_100, b', blm_100, rfl⟩ := Submodule.mem_sup.1 hb
      rw [ad_add_3, add_mulVec, mulVec_add, mulVec_add, ad_mul_vec_eq_neg_swap a b']
      exact add_mem (Submodule.mem_sup_left (add_mem (h.2.1 a a1 b evr_100) (neg_mem (ad_mem_of_lie_compatible_1 h' b' (v2 blm_100) a a1))))
        (add_mem (Submodule.mem_sup_left (ad_mem_of_lie_compatible_1 h' a' (v2 a2) b evr_100)) (Submodule.mem_sup_right (v1.1.2.1 a' a2 b' blm_100)))
    · obtain ⟨a, a1, a', a2, rfl⟩ := Submodule.mem_sup.1 ha
      rw [perfect_field_map_add, mulVec_add, derivation_residue_sup]
      exact Submodule.add_mem_sup (h'.2.2 a a1) (v1.1.2.2 a' a2)
  have k' : D.lie_subspace_compatible (U ⊔ V) y := lie_subspace_compatibility_transfer k ⟨h.1, derivation_residue_set_le_iff.2 le_sup_left (by simpa using neg_mem w.2)⟩
  refine ⟨_, k', analytic_sequence_mono x.hc x.coe k' nm fun z hz => ?_, not_le.1 fun le => v0 ?_,
    hN U V y' h' v1.1 k exi_145 ⟨m, by exact_mod_cast le_mul_pow_succ_of_div_le, v3⟩⟩
  · obtain ⟨a, a1, b, evr_100, rfl⟩ := Submodule.mem_sup.1 (derivation_residue_sup.le hz.1)
    rw [← neg_mem_iff, ← ad_sq_eq_neg h.1 hz.2, mulVec_add, mulVec_add]
    exact add_mem (exists_factorial_weight_bound h nm (dyadic_bound_le_inf x h nm s) ⟨ad_mem_of_mem_derivation_residue h.2.2 _ (ad_mem_of_mem_derivation_residue h.2.2 a a1), _, rfl⟩)
      (ad_mem_of_mem_derivation_residue nm.2.2 _ (ad_mem_of_mem_derivation_residue nm.2.2 b (derivation_residue_set_le_iff.2 homogeneous_eval_ne_zero_and_place evr_100)))
  · have e := ((x.polynomial_continuity_2 D U y' h').2.1 _ k (analytic_locus_mono le_sup_left)).2 (((valuation_bound_le_of_compatible k' w.1).trans le).trans (valuation_bound_le_of_compatible h' h.1))
    have valuation_eq_one_iff_mem_and_inv := ((x.lie_normalizer_reduction_1 D V y').2 v1).2.2 U y' h' ((analytic_locus_mono le_sup_right).trans e.ge)
    have scaled_matrix_product_expansion := mem_matrix_centralizer_iff.1 ((((weighted_monomial_mem D).2 y' w.1).1 _).2 (p.2 _ p.1 (ad_mul_vec_self_1 _)))
    refine le_bot_iff.1 (v1.2 ⊥ (fun a _ b hb => by rw [show b = 0 from hb, mulVec_zero]; exact zero_mem _) fun z hz => ?_)
    have : ad D.L ℝ y' *ᵥ z = 0 := ad_mem_of_mem_derivation_residue (W := ⊥) (fun a ha => p.2 a (valuation_eq_one_iff_mem_and_inv ha) (scaled_matrix_product_expansion a (v2 ha))) z hz.1
    rw [← neg_mem_iff, ← ad_sq_eq_neg w.1 hz.2, this, mulVec_zero]; exact zero_mem _
theorem height_growth_bounds_mono_1 {D : IsHypersurfacePresentation} {R R' : ℕ} (h : HeightGrowthBounds D R) (l : R ≤ R') : HeightGrowthBounds D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun j =>
    let ⟨P, a, b, c, d⟩ := h.2.2 j; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩⟩
theorem valuative_approximation_mono {g : ℕ} {B : PeriodDomainRepresentation g} {R R' : ℕ} (h : valuative_approximation B R) (l : R ≤ R') : valuative_approximation B R' :=
  ⟨height_growth_bounds_mono_1 h.1 l, height_growth_bounds_mono_1 h.2.1 l, height_growth_bounds_mono_1 h.2.2.1 l, fun i j k =>
    let ⟨P, a, b, c, d⟩ := h.2.2.2 i j k; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩⟩
theorem representation_bound_mono_1 {g M : ℕ} {a : FiniteRelationWitnesses g M} {R R' : ℕ} (h : rep_top_eq_smul a R) (l : R ≤ R') : rep_top_eq_smul a R' := ⟨differentiable_function_integral_estimate.P.encoding_size_mono h.1 l, valuative_approximation_mono h.2 l⟩
theorem dependent_exp_reciprocal {n : ℕ} (h : 0 < n) : is_dependent_over_set n (SiegelGeometry.ex (1 / n)) := by
  have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  refine ⟨Polynomial.X ^ n - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero h 1, Polynomial.natDegree_X_pow_sub_C.le, fun i => ?_, ?_⟩
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    split_ifs <;> simp <;> omega
  · rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, SiegelGeometry.ex, ← Complex.exp_nat_mul, sub_eq_zero]
    exact (congrArg Complex.exp (by field_simp)).trans Complex.exp_two_pi_mul_I
theorem radius_degree_condition_mono (h0 : is_admissible_matrix.galois_equivariant_correspondence_growth.integral_differential_tensor_lattice) {S : IndexedLocus} {R c c' : ℕ} (h : radius_degree_condition S R c) (l : c ≤ c') (m : ∀ p, S.Id c p → S.Id c' p) : radius_degree_condition S R c' :=
  fun μ hμ 𝒢 g a d H t p hp a1 a2 off_diagonal_entry_eq_zero => (h μ hμ 𝒢 g a d H t p hp a1 a2 off_diagonal_entry_eq_zero).imp (fun ⟨k, n, y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ => ⟨k, n, y, mixed_anticommutator_eq_scaled_delta, y2,
    h_le_4472.trans (pow_le_pow_right₀ (by linarith [(differentiable_function_integral_estimate.P.conjugate_integral_order_spec h0 a1).2.2, Nat.cast_nonneg (α := ℝ) d]) l)⟩)
      fun ⟨σ, q, evr_100, blm_100, def_100⟩ => ⟨σ, q, evr_100, blm_100, m q def_100⟩

structure ExtendedLieSubalgebraData {g M : ℕ} (b : FiniteRelationWitnesses g M) {E' E₂ : IsHypersurfacePresentation} {e' : Fin b.B.LieDirectSumDecomposition.n ⊕ Fin b.B.E.n ≃ Fin E'.n} (h : fib_100.analytic_polynomial_principle e')
    (e₂ : Fin b.B.E.n ⊕ Fin E'.n ≃ Fin E₂.n) (R : ℕ) where
  l : b.B.L b.r
  (n c : ℕ)
  (𝔮 h_arg_4013 : SiegelGeometry.Lie (g + b.r))
  admissible_subobject : is_admissible_matrix.Sub b.r
  analytic_matrix_bounds : is_admissible_matrix.dist_le_of_observable_family_close g b.r M admissible_subobject
  t : complex_coordinate_condition b.B.E.n ℤ
  x : b.B.P b.r
  le : R ≤ c
  lie_representation_subquotient : differentiable_function_integral_estimate.EncodingSizeBounds analytic_matrix_bounds c
  sc : Sc h e₂ l 𝔮 h_arg_4013 admissible_subobject t c
  g_of_lefschetz_and_symmetric_operators : PairedRepresentationBounds b.𝔲 n l x
  q : is_admissible_matrix.SmallRangeSequence 𝔮 x.1
abbrev ExtendedLieSubalgebraData.reindex_sigma_of_admissible {g M : ℕ} {b : FiniteRelationWitnesses g M} {E' E₂ : IsHypersurfacePresentation} {e'} (h : fib_100.analytic_polynomial_principle (E := E') e') {e₂ : _ ≃ Fin E₂.n} {R : ℕ} (j : ExtendedLieSubalgebraData b h e₂ R) : FiniteRelationWitnesses g M :=
  ⟨b.r, j.admissible_subobject, j.analytic_matrix_bounds, b.B.up h⟩

set_option maxHeartbeats 800000 in
theorem arithmetic_degree_reduction (a : EmbeddingWeightHypotheses) (x₀ : LieHeightHypotheses) (y₀ : FiberAnalyticHypotheses) (proj_comp_smul_add : lie_matrix_subgroup.modular_matrix_condition_3) (polynomial_bound_of_canonical_heights : form_zero_locus_characterization) (height_bound_of_valuation_bounds : hypersurface_action_compatibility) (l1 : analytic_regularity_hypothesis_3) (exi_136 : uniform_second_coordinate_uniqueness) (sg : segment_estimate_of_transverse_separation) (level_compatibility_of_galois_comparison : analytic_polynomial_hypothesis_9)
    (local_congruence_of_intertwining : AlgebraicPolynomials.arithmetic_degree_compatibility 9) (rel : AlgebraicPolynomials.theta_uniformity 9) (wei_121 : AlgebraicPolynomials.infinite_place_bound_condition_2 9) (al : AlgebraicPolynomials.arithmetic_polynomial_degree_condition_2 9) (am : is_admissible_matrix.indexed_infinite_place_condition 9) (arithmetic_family_of_base : ∀ g M, differentiable_function_integral_estimate.Ari_100 9 g M → 3 ∣ M) : matrix_ring_condition_5 := by
  rintro uniform_points_of_dehomogenization_2 Φ S base_bound_of_witness ⟨pd, mk, matrix_property_of_graded_generators, matrix_property_of_valuation_reduction, matrix_property_of_prime_relations, arithmetic_matrix_of_galois_extension, fac, exists_uniform_integral_span_bound⟩ g M lv b fb R₀ h_arg_1846
  have transfer_invariant_valuation_predicate := base_bound_of_witness.transfer_invariant_valuation_predicate.toGradedFractionGenerators
  have exists_alg_equiv_of_fixed_values := y₀.conj
  have h3 := arithmetic_family_of_base g M lv
  have M0 := lv.1
  have lF := fun x => (lt_growth_function transfer_invariant_valuation_predicate x).le
  obtain ⟨E', e', h, affine_product_remainder_le⟩ := pd _ _ R₀ h_arg_1846.2.2.1 h_arg_1846.2.2.2.1
  obtain ⟨E₂, e₂, h₂, h_arg_11494⟩ := pd _ _ _ (height_growth_bounds_mono_1 h_arg_1846.2.2.2.1 (lF _)) affine_product_remainder_le
  obtain ⟨R, hR⟩ : ∃ R, R = Φ (Φ R₀) := ⟨_, rfl⟩
  rw [← hR] at h_arg_11494
  replace affine_product_remainder_le := height_growth_bounds_mono_1 affine_product_remainder_le ((lF _).trans hR.ge)
  have exists_common_period_mod_ideal := representation_bound_mono_1 h_arg_1846 (((lF _).trans (lF _)).trans hR.ge)
  obtain ⟨exi_138, conjugate_orbit_condition⟩ := differentiable_function_integral_estimate.P.contains_special_linear_and_level_le lv exists_common_period_mod_ideal.1.1
  replace mk := mk g M (lv.mono (by norm_num) le_rfl) b fb R exists_common_period_mod_ideal
  replace am := am g M lv
  choose f hf using fac g M lv
  have fj : ∀ j : ExtendedLieSubalgebraData b h e₂ R, rep_top_eq_smul (j.reindex_sigma_of_admissible h) j.c := fun j => ⟨j.lie_representation_subquotient, valuative_approximation_mono (B := b.B.up h) ⟨exists_common_period_mod_ideal.2.2.2.1, exists_common_period_mod_ideal.2.2.1, affine_product_remainder_le, exists_common_period_mod_ideal.2.2.2.2⟩ j.le⟩
  choose s2 CanonicalAnticommutationRelations mul_vec_eq_zero_of_det_ne_zero determinant_product_equations_of_pos using fun j : ExtendedLieSubalgebraData b h e₂ R =>
    polynomial_bound_of_height_data a x₀ polynomial_bound_of_canonical_heights height_bound_of_valuation_bounds l1 exi_136 sg level_compatibility_of_galois_comparison local_congruence_of_intertwining rel wei_121 al lv h3 h₂ fb (f (j.reindex_sigma_of_admissible h)) j.g_of_lefschetz_and_symmetric_operators.1 j.q j.g_of_lefschetz_and_symmetric_operators.2.1 j.sc
  replace local_congruence_of_intertwining := local_congruence_of_intertwining g M lv
  replace al := al g M lv
  have bs := fun D => (S.C D).base M M0 h3
  have L := (l1 g b.r b.B).2
  have ad := fun (b : FiniteRelationWitnesses g M) x hx => ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm x hx).1
  have h_loc_16484 : ∀ (b : FiniteRelationWitnesses g M) (φ : IsQuasiperiodicLift S b), ∀ x ∈ b.B.X b.r, φ.map_aeval_eq_zero_of_ker_le.sd x + finrank ℚ b.𝔲 = dyadic_quadratic_valuation_bound (witt_lie_lift b.𝔲 x) x := fun b _ x hx =>
    (al b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _).1 _ x (((l1 g b.r b.B).2 _ x).1 (ad b x hx)).1 le_sup_right).2
  have inv : ∀ (b : FiniteRelationWitnesses g M), ∀ p ∈ b.B.X b.r, ∀ x ∈ mem_of_iterate_smul_relation M {p}, x ∈ b.B.X b.r ∧ dyadic_quadratic_valuation_bound (witt_lie_lift b.𝔲 x) x = dyadic_quadratic_valuation_bound (witt_lie_lift b.𝔲 p) p ∧
      is_admissible_matrix.dyadic_quadratic_valuation_bound (is_admissible_matrix.witt_lie_lift b.𝔲 x.1) x.1 = is_admissible_matrix.dyadic_quadratic_valuation_bound (is_admissible_matrix.witt_lie_lift b.𝔲 p.1) p.1 ∧ b.B.E.sd (b.B.image_kernel_factorizations x) = b.B.E.sd (b.B.image_kernel_factorizations p) ∧
      b.B.D.sd x.2 = b.B.D.sd p.2 ∧ ∀ c, b.OrthogonalIdempotentDecomposition c p → b.OrthogonalIdempotentDecomposition c x := by
    rintro b p hp _ ⟨γ, u, δ, v, p₀, e, rfl⟩
    rw [show p₀ = p from e]
    have i := is_admissible_matrix.germ_computable_of_mem a.l u
    have d := generated_le_of_subset x₀.lv _ h3 v
    have t := (trdeg_quotient_ker_of_independent_vars (𝔲 := b.𝔲) a x₀ height_bound_of_valuation_bounds i d).1 p hp
    exact ⟨t.1, (congruence_preserves_membership height_bound_of_valuation_bounds l1 b.𝒟.symm i d hp).2.2, ((is_admissible_matrix.transfer_lie_bounds a.G a.l i (is_admissible_matrix.witt_lift_action_compatible a.G a.l i _ hp.1)).2.2 _ hp.1).2.2.2, t.2,
      degree_arithmetic_action x₀ (((x₀.lv _ 3).1 δ).1 d).1 hp.2, fun c => Or.imp (bounded_period_arithmetic_action a b.𝒟.symm i) (projective_point_field_arithmetic_action_1 x₀ proj_comp_smul_add d)⟩
  have commuting_span_involution_bound : ∀ (b : FiniteRelationWitnesses g M) (σ : ℂ ≃+* ℂ) p p₁, σ (SiegelGeometry.ex (1 / (2 * M ^ 2))) = SiegelGeometry.ex (1 / (2 * M ^ 2)) → σ ((S.C b.B.D).ζ M) = (S.C b.B.D).ζ M →
      FilteredMatrixExpansion (b.B.X b.r) (b.θ S) σ p p₁ → is_admissible_matrix.dyadic_quadratic_valuation_bound (is_admissible_matrix.witt_lie_lift b.𝔲 p₁.1) p₁.1 = is_admissible_matrix.dyadic_quadratic_valuation_bound (is_admissible_matrix.witt_lie_lift b.𝔲 p.1) p.1 ∧ b.B.D.sd p₁.2 = b.B.D.sd p.2 := by
    rintro b σ p p₁ map_zeta_ratio_inv_action determinant_product_equations_of_fintype ⟨h1, h2, h⟩
    obtain ⟨u, v⟩ := homogeneous_elimination_comp (u := fun i => σ (b.𝒟.θ p.1 i)) (v := fun i => σ ((S.C b.B.D).θ M p.2 i))
      (by simp only [exists_generators_with_coordinate_ratios, map_mul] at h; exact h) (b.𝒟.eval_ne_zero_iff_eventually h2.1) ((bs _).1.model.ne _ h2.2)
    have e1 := (((a.G.f.finite_place_chordal_laws _ _ _ _ _ _ _ _ _ b.𝒟.model (am _ _ b.𝒟).1).2.2 σ map_zeta_ratio_inv_action).2 _ _ ⟨h1.1, h2.1, u⟩).1
    have e2 := is_admissible_matrix.dist_le_of_observable_family_close.finrank_eq_lift_bound a.l (D := b.𝒟) (am _ _ _) h1.1
    have spe_100 := is_admissible_matrix.dist_le_of_observable_family_close.finrank_eq_lift_bound a.l (D := b.𝒟) (am _ _ _) h2.1
    obtain ⟨x1, deformed_anticommutator⟩ := (S.C b.B.D).ex M σ M0 h3 determinant_product_equations_of_fintype
    obtain ⟨y, w, m1, dot_product_singleton_words⟩ := x1 _ h1.2
    obtain ⟨-, mixed_anticommutator_eq_scaled_delta, s, s0, y2⟩ := deformed_anticommutator _ _ _ m1 dot_product_singleton_words
    obtain ⟨s', h_loc_22890, h_le_4472⟩ := v
    obtain ⟨δ, d, e⟩ := ((bs _).1.sep y mixed_anticommutator_eq_scaled_delta _ h2.2).1 ⟨s' * s⁻¹, mul_ne_zero h_loc_22890 (inv_ne_zero s0), by
      rw [y2, h_le_4472, mul_smul, inv_smul_smul₀ s0]⟩
    exact ⟨spe_100.symm.trans ((congrArg (· + _) e1).trans e2), by rw [e, degree_arithmetic_action x₀ (((x₀.lv _ M).1 δ).1 d).1 mixed_anticommutator_eq_scaled_delta, (exists_alg_equiv_of_fixed_values S _ σ _ _ _ m1).1]⟩
  let G := fun (j : ExtendedLieSubalgebraData b h e₂ R) (p : b.B.P b.r) (p' : (b.B.up h).P b.r) => p ∈ b.B.X b.r ∧ p' ∈ (b.B.up h).X b.r ∧
    ∃ x ∈ mem_of_iterate_smul_relation M {p}, ∃ x' ∈ mem_of_iterate_smul_relation (B := b.B.up h) M {p'}, is_admissible_matrix.SmallRangeSequence j.𝔮 x.1 ∧ EvenHeightInequalities j.l j.h_arg_4013 j.t x x' ∧ PairedRepresentationBounds b.𝔲 j.n j.l x
  have bounded_coefficient_congr : ∀ c n l, R ≤ c → PolynomialExpressionBound l c → ∀ p ∈ b.B.X b.r, ∀ x ∈ mem_of_iterate_smul_relation M {p}, PairedRepresentationBounds b.𝔲 n l x → ∃ j p', j.n = n ∧ j.c = Φ c ∧ G j p p' := by
    rintro c n l lc sz p hp x u ⟨g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration⟩
    obtain ⟨𝔟, 𝔮, h_arg_4013, admissible_subobject, analytic_matrix_bounds, t, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data, normal_level_polynomial_bound⟩ := matrix_property_of_prime_relations g M (lv.mono (by norm_num) le_rfl) b fb c (representation_bound_mono_1 exists_common_period_mod_ideal lc) E' E₂ e' h e₂ h₂
      (height_growth_bounds_mono_1 affine_product_remainder_le lc) (height_growth_bounds_mono_1 h_arg_11494 lc) l x g1 g2 sz
    have nb : is_admissible_matrix.lie_subspace_compatible 𝔟 x.1 := (((a.l.module_condition_1 g b.r).2.2 _ bracket_quadratic_form_le.1).2.2.2.1 𝔟 fun A h => bracket_quadratic_form_le.2.1 A (normal_level_polynomial_bound.sl.le.1 h)).2 ((bracket_quadratic_form_le.transform_subobject_le_lie a.l).trans normal_level_polynomial_bound.sl.le.2.1)
    have g_of_lefschetz_and_symmetric_operators : PairedRepresentationBounds b.𝔲 n (𝔟, l.2) x := ⟨⟨nb, g1.2⟩, definable_formula_exists_arrays, eva_104.le.trans lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, by
      rw [← polynomial_bound_of_joint_filtration, le_antisymm ((is_admissible_matrix.compatible_lie_subspaces a.l g1.1 nb eva_104.ge).trans (is_admissible_matrix.dyadic_bound_mono inf_le_right _))
        ((is_admissible_matrix.compatible_lie_subspaces a.l nb g1.1 eva_104.le).trans (is_admissible_matrix.dyadic_bound_mono inf_le_right _))]⟩
    let j : ExtendedLieSubalgebraData b h e₂ R := ⟨_, n, _, 𝔮, h_arg_4013, admissible_subobject, analytic_matrix_bounds, t, x, lc.trans (lF c), definable_exists_finite_coefficient_data, normal_level_polynomial_bound, g_of_lefschetz_and_symmetric_operators, bracket_quadratic_form_le⟩
    obtain ⟨x', w⟩ := (s2 j x g_of_lefschetz_and_symmetric_operators.1 bracket_quadratic_form_le).2
    exact ⟨j, x', rfl, rfl, hp, ⟨w.2.1.1, w.2.2.2.1.1⟩, x, u, x', mem_orbit_closure_of_mem rfl, bracket_quadratic_form_le, w, g_of_lefschetz_and_symmetric_operators⟩
  have symmetric_shear_conjugation : ∀ p ∈ b.B.X b.r, PairedRepresentationBounds b.𝔲 (finrank ℚ b.𝔲) (is_admissible_matrix.bounded_doubled_coordinates g b.𝔲, ⊥) p := fun p hp => by
    have n := ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm p hp).2.1
    have e := finrank_residue_inf_plane n.2
    have z : finrank ℝ ↥(derivation_residue_set (⊥ : RootCorootAxioms b.B.E.n) ⊓ b.B.E.pp (b.B.image_kernel_factorizations p)) ≤ 0 :=
      (Submodule.finrank_mono inf_le_left).trans (real_span_finrank_eq_rational.trans (finrank_bot _ _)).le
    have m := (((a.l.module_condition_1 g b.r).2.2 _ hp.1).2.2.2.2.2 _ b.𝒟.symm).2.2.1
    exact ⟨n, le_rfl, is_admissible_matrix.auxiliary_set_mono le_sup_right _, analytic_locus_mono bot_le, by dsimp only at e ⊢; omega⟩
  have cl : ∀ j p p' q q', (CanonicalAnticommutationRelations j).R p p' → q ∈ b.B.X b.r → q' ∈ (b.B.up h).X b.r → HomogeneousEliminationData (b.θ S p) (b.θ S q) →
      HomogeneousEliminationData ((j.reindex_sigma_of_admissible h).θ S p') ((j.reindex_sigma_of_admissible h).θ S q') → (CanonicalAnticommutationRelations j).R q q' := by
    rintro j p p' q q' r m m' ⟨s, s0, e⟩ ⟨s', h_loc_22890, e'⟩
    obtain ⟨𝓡, -, r2⟩ := (CanonicalAnticommutationRelations j).cl
    refine (r2 q m q' m' 1 1 one_ne_zero one_ne_zero).1 fun P u => ?_
    rw [one_smul, one_smul]
    exact (congrArg₂ (fun v v' => eval (Sum.elim v v') P) e e').trans
      ((r2 p ((CanonicalAnticommutationRelations j).mem _ _ r).1 p' ((CanonicalAnticommutationRelations j).mem _ _ r).2.1 s s' s0 h_loc_22890).2 r P u)
  have chart_linear_comp_eq_transition : ∀ (b : FiniteRelationWitnesses g M), ∀ p ∈ b.B.X b.r, ∀ x ∈ mem_of_iterate_smul_relation M {p}, HomogeneousEliminationData (b.θ S p) (b.θ S x) := fun b p hp x u =>
    ((local_congruence_of_intertwining b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _).1).2 p hp x (inv b p hp x u).1).2 (orbit_locus_mono (Set.singleton_subset_iff.2
      (((l1 g b.r b.B).2 _ p).2 ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm p hp).2.1).1) u)
  have ptr : ∀ {κ : Type} {x y z : κ → ℂ}, HomogeneousEliminationData x y → HomogeneousEliminationData x z → HomogeneousEliminationData y z := by
    rintro κ x _ _ ⟨s, s0, rfl⟩ ⟨s', h_loc_22890, rfl⟩
    exact ⟨s' * s⁻¹, mul_ne_zero h_loc_22890 (inv_ne_zero s0), by rw [mul_smul, inv_smul_smul₀ s0]⟩
  have weighted_product_pos_and_bound : ∀ j, GradedDomain (CanonicalAnticommutationRelations j) (Φ j.c) := fun j => by
    obtain ⟨𝔥, G₂, t1, t2, matrix_submodule_bound_combined, exists_ring_maps_with_nilpotent_images⟩ := j.sc.two
    have := arithmetic_matrix_of_galois_extension g M lv b fb j.c (representation_bound_mono_1 exists_common_period_mod_ideal j.le) _ j.analytic_matrix_bounds (b.B.up h) E₂ e₂ 𝔥 G₂ (fj j) h₂ (height_growth_bounds_mono_1 h_arg_11494 j.le) t1 t2
      fun Y u => let ⟨T, T', e, _⟩ := (matrix_submodule_bound_combined Y).1 u; ⟨T, T', e⟩
    refine fun w v w' v' e ⟨p, p', r, c1, c2⟩ => ?_
    obtain ⟨hp, hp', x, u, x', u', q⟩ := (determinant_product_equations_of_pos j p p').1 r
    obtain ⟨z, z', k, d⟩ := this w v w' v' e ⟨x, x', (exists_ring_maps_with_nilpotent_images x x').2 q, ptr (chart_linear_comp_eq_transition b p hp x u) c1, ptr (chart_linear_comp_eq_transition (j.reindex_sigma_of_admissible h) p' hp' x' u') c2⟩
    have k' := (exists_ring_maps_with_nilpotent_images z z').1 k
    exact ⟨z, z', (determinant_product_equations_of_pos j z z').2 ⟨((L _ z).2 k'.2.1).2.1 ((L _ z).2 k'.2.1).1, ⟨k'.2.2.1.1, k'.2.2.2.2.1.1⟩, z, mem_orbit_closure_of_mem rfl, z', mem_orbit_closure_of_mem rfl, k'⟩, d⟩
  have it : ∀ {x y}, x ≤ Φ (Φ (Φ (Φ (Φ y)))) → x ≤ mem_succ_of_bounded_iteration Φ y := fun u => u.trans (iterate_le_iterate_of_le_1 (m := 5) (n := 99) transfer_invariant_valuation_predicate (by norm_num) _)
  refine ⟨ExtendedLieSubalgebraData b h e₂ R, fun j => (f (j.reindex_sigma_of_admissible h)).map_aeval_eq_zero_of_ker_le, CanonicalAnticommutationRelations, G, ExtendedLieSubalgebraData.n, fun j => Φ j.c, fun p hp => ?_, fun j => ⟨?_, hf _ _ (fj j), weighted_product_pos_and_bound j,
    fun R' l => radius_degree_condition_mono a.h0 (exists_uniform_integral_span_bound g M (lv.mono (by norm_num) le_rfl) _ _ R' (representation_bound_mono_1 (fj j) ((lF _).trans l)))
      (it ((((lF _).trans (lF _)).trans (lF _)).trans (lF _))) fun p => ?_, ?_, ?_, fun c zc => ?_⟩⟩
  · obtain ⟨j, p', -, e, k⟩ := bounded_coefficient_congr R _ (is_admissible_matrix.bounded_doubled_coordinates g b.𝔲, ⊥) le_rfl ⟨is_admissible_matrix.MultivariatePolynomialRelations.expression_bound_of_finite_index_span a.l g exists_common_period_mod_ideal.1.2.2.2, 1, le_trans (by norm_num) exi_138, one_pos,
      fun _ => ⟨0, funext fun _ => Int.cast_zero, fun x u => by rw [show x = 0 from u, mulVec_zero, dotProduct_zero]⟩⟩ p hp p (mem_orbit_closure_of_mem rfl) (symmetric_shear_conjugation p hp)
    exact ⟨j, p', it ((congrArg Φ (e.trans (congrArg Φ hR))).le.trans (lF _)), k⟩
  · refine j.g_of_lefschetz_and_symmetric_operators.2.2.2.2.ge.trans ((add_le_add (Submodule.finrank_le _) ((Nat.div_le_self _ _).trans (Submodule.finrank_le _))).trans
      (it (le_trans (b := PolynomialMatrix_4.E 1 R) ?_ ((special_linear_of_iterate (m := 0) transfer_invariant_valuation_predicate exi_138 le_rfl).trans ((congrArg Φ hR).le.trans ((lF _).trans (lF _)))))))
    rw [finrank_matrix, finrank_self, mul_one, finrank_fintype_fun_eq_card]
    simp only [Fintype.card_fin]
    exact PolynomialMatrix_4.valuation_comparison_of_relations exi_138 (PolynomialMatrix_4.Le.mono (j := 2) (PolynomialMatrix_4.Le.add (PolynomialMatrix_4.Le.mul (PolynomialMatrix_4.Le.measure_singleton_eq_zero exists_common_period_mod_ideal.1.1.2) (PolynomialMatrix_4.Le.measure_singleton_eq_zero exists_common_period_mod_ideal.1.1.2)) (PolynomialMatrix_4.Le.measure_singleton_eq_zero exists_common_period_mod_ideal.2.2.2.1.2.1.1)))
  · have l' := it (y := R') ((((lF (Φ R')).trans (lF _)).trans (lF _)).trans (lF _))
    exact Or.imp (fun ⟨𝔫, a1, a2, a3, le_one_sub_inv_mul⟩ => ⟨𝔫, a1, a2, a3, is_admissible_matrix.homogeneous_bound_prod_pow le_one_sub_inv_mul l'⟩)
      fun ⟨U, Y, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ => ⟨U, Y, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack.trans (Nat.cast_le.2 l')⟩
  · rintro p p' ⟨hp, hp', x, u, x', v, q, w, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, -⟩
    refine ⟨(determinant_product_equations_of_pos j p p').2 ⟨hp, hp', x, u, x', v, q, w⟩, ?_⟩
    obtain ⟨frame_residual, mixed_anticommutator_eq_scaled_delta, -⟩ := inv b p hp x u
    exact (by omega : ∀ s' la s u u₁ m m' m₁ m₁' k o o' : ℕ, m = m' → m₁ = m₁' → s' + u₁ = m₁' → s + u = m' → m₁ + k = m + u₁ → o ≤ k →
      o = o' → la + u = o' → s' + la ≤ s) _ _ _ _ _ _ _ _ _ _ _ _ mixed_anticommutator_eq_scaled_delta (inv (j.reindex_sigma_of_admissible h) p' hp' x' v).2.1 (h_loc_16484 (j.reindex_sigma_of_admissible h) _ p' hp') (h_loc_16484 b fb p hp)
      (exi_136 g b.r b.B _ _ h _ _ _ b.𝔲 _ _ x x' j.sc.sl g2 q w).1
      ((((L _ x).2 g1).2.2.2 _ ((L _ x).1 (ad b x frame_residual)).1).2.2.2.1 fun z q => ⟨lift_compatibility_of_intertwining q.1, level_subgroup_of_matrix_and_polynomial q.2⟩) (s2 j x g1 q).1 (mul_vec_eq_zero_of_det_ne_zero j)
  · rintro σ hσ p p' p₁ p₁' ⟨hp, hp', x, u, x', v, q, w, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration⟩ c1 c2
    have irreducibility_scalar := le_refl (Φ j.c)
    have h_loc_17138 : σ (SiegelGeometry.ex (1 / (2 * M ^ 2))) = SiegelGeometry.ex (1 / (2 * M ^ 2)) := by
      have := hσ _ (dependent_mono_1 (dependent_exp_reciprocal (n := 2 * M ^ 2) (by positivity)) (((PolynomialMatrix_4.valuation_comparison_of_relations exi_138 (PolynomialMatrix_4.Le.mono (j := 3) (PolynomialMatrix_4.Le.mul PolynomialMatrix_4.Le.exists_exponential_counting_parameters
        (PolynomialMatrix_4.Le.pow (PolynomialMatrix_4.Le.measure_singleton_eq_zero conjugate_orbit_condition) PolynomialMatrix_4.Le.exists_exponential_counting_parameters)))).trans (special_linear_of_iterate (m := 0) transfer_invariant_valuation_predicate exi_138 le_rfl)).trans (transfer_invariant_valuation_predicate.mono j.le)))
      exact_mod_cast this
    have h_loc_19342 := hσ _ (dependent_mono_1 (base_bound_of_witness.nm.nm _ M R exists_common_period_mod_ideal.2.1 ⟨M0, h3, conjugate_orbit_condition⟩).ζ (transfer_invariant_valuation_predicate.mono j.le))
    have h_le_5733 := hσ _ (dependent_mono_1 (base_bound_of_witness.nm.nm _ M R exists_common_period_mod_ideal.2.2.2.1 ⟨M0, h3, conjugate_orbit_condition⟩).ζ (transfer_invariant_valuation_predicate.mono j.le))
    obtain ⟨-, -, y, u', y', v', q', w'⟩ := (determinant_product_equations_of_pos j p₁ p₁').1 (by
      obtain ⟨T, T', r, d1, d2⟩ := weighted_product_pos_and_bound j () (b.θ S p, (j.reindex_sigma_of_admissible h).θ S p') () (σ ∘ b.θ S p, σ ∘ (j.reindex_sigma_of_admissible h).θ S p') (fun P Q u1 mem_subfield_of_algebraic_sequence => by
        have ev : ∀ P, PolynomialMethods.ZeroFreePolydisc (Φ j.c) P → PolynomialMethods.ev (K := ℂ) (σ ∘ b.θ S p, σ ∘ (j.reindex_sigma_of_admissible h).θ S p') P = σ (PolynomialMethods.ev (b.θ S p, (j.reindex_sigma_of_admissible h).θ S p') P) :=
          fun P u => by
            rw [PolynomialMethods.ev, PolynomialMethods.ev, eval_eq, eval_eq, map_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [map_mul, hσ _ (u.2 m), map_prod]
            exact congrArg _ (Finset.prod_congr rfl fun i _ => by rw [map_pow]; rcases i with i | i <;> rfl)
        exact σ.apply_eq_iff_eq.symm.trans (Eq.congr (ev P u1) (ev Q mem_subfield_of_algebraic_sequence)).symm) ⟨p, p', (determinant_product_equations_of_pos j p p').2 ⟨hp, hp', x, u, x', v, q, w⟩,
          ⟨1, one_ne_zero, (one_smul _ _).symm⟩, 1, one_ne_zero, (one_smul _ _).symm⟩
      have cusp_norm_bounds : ∀ {κ : Type} (x : κ → ℂ), HomogeneousEliminationData x x := fun x => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
      exact cl j T T' _ _ r c1.2.1 c2.2.1 (ptr (ptr d1 (cusp_norm_bounds _)) c1.2.2) (ptr (ptr d2 (cusp_norm_bounds _)) c2.2.2))
    refine ⟨c1.2.1, c2.2.1, y, u', y', v', q', w', w'.1, g2, ?_⟩
    obtain ⟨a0, -, a1, a2, -⟩ := inv b p hp x u
    obtain ⟨exi_122, -, evr_100, blm_100, -⟩ := inv b p₁ c1.2.1 y u'
    obtain ⟨-, -, a3 : is_admissible_matrix.dyadic_quadratic_valuation_bound (is_admissible_matrix.witt_lie_lift j.admissible_subobject x'.1) x'.1 = is_admissible_matrix.dyadic_quadratic_valuation_bound (is_admissible_matrix.witt_lie_lift j.admissible_subobject p'.1) p'.1, -, le_one_sub_inv_mul : b.B.E.sd x'.2 = b.B.E.sd p'.2, -⟩ :=
      inv (j.reindex_sigma_of_admissible h) p' hp' x' v
    obtain ⟨-, -, def_100 : is_admissible_matrix.dyadic_quadratic_valuation_bound (is_admissible_matrix.witt_lie_lift j.admissible_subobject y'.1) y'.1 = is_admissible_matrix.dyadic_quadratic_valuation_bound (is_admissible_matrix.witt_lie_lift j.admissible_subobject p₁'.1) p₁'.1, -, par_102 : b.B.E.sd y'.2 = b.B.E.sd p₁'.2, -⟩ :=
      inv (j.reindex_sigma_of_admissible h) p₁' c2.2.1 y' v'
    have d1 := (commuting_span_involution_bound b σ _ _ h_loc_17138 h_loc_19342 c1).1
    obtain ⟨d2 : is_admissible_matrix.dyadic_quadratic_valuation_bound (is_admissible_matrix.witt_lie_lift j.admissible_subobject p₁'.1) p₁'.1 = is_admissible_matrix.dyadic_quadratic_valuation_bound (is_admissible_matrix.witt_lie_lift j.admissible_subobject p'.1) p'.1, d3 : b.B.E.sd p₁'.2 = b.B.E.sd p'.2⟩ :=
      commuting_span_involution_bound (j.reindex_sigma_of_admissible h) σ _ _ h_loc_17138 h_le_5733 c2
    obtain ⟨m, hm⟩ := mk σ (fun z u => hσ z (dependent_mono_1 u ((transfer_invariant_valuation_predicate.mono j.le).trans irreducibility_scalar))) _ _ c1
    have analytic_complexity_bound := (exists_alg_equiv_of_fixed_values S _ σ _ _ _ hm).1
    obtain ⟨e1, e2, -⟩ := a.l.modular_compatibility_1 g b.r _ _ _ b.𝔲 _ _ _ j.sc.sl g2 q w.2.1 w.2.2.1
    obtain ⟨spe_100, finite_prime_condition_of_max_valuation_diff, -⟩ := a.l.modular_compatibility_1 g b.r _ _ _ b.𝔲 _ _ _ j.sc.sl g2 q' w'.2.1 w'.2.2.1
    have integral_polynomial_hypothesis_of_aux_conditions := q.twice_valuation_bound_eq_lift_add_finrank a.l q'
    have eval_zero_combination_eq_sq := w.2.2.1.twice_valuation_bound_eq_lift_add_finrank a.l w'.2.2.1
    have h_loc_14860 : _ ≤ is_admissible_matrix.dyadic_quadratic_valuation_bound (_ ⊓ is_admissible_matrix.witt_lie_lift b.𝔲 x.1) x.1 := is_admissible_matrix.compatible_lie_subspaces a.l g1.1 ((ad b x a0).1.exists_spanning_field_generators a.l) lift_compatibility_of_intertwining
    have f1 := (exi_136 g b.r b.B _ _ h _ _ _ b.𝔲 _ _ x x' j.sc.sl g2 q w).2.1
    have f2 := (exi_136 g b.r b.B _ _ h _ _ _ b.𝔲 _ _ y y' j.sc.sl g2 q' w').2.1
    have map_ring_bifiltration_exp_mul_exp := dyadic_bound_le_inf x₀ g1.2 (lie_compatible_of_small_range (small_range_sequence_of_det g1.2.1)) level_subgroup_of_matrix_and_polynomial
    have lie_bracket_matrix_intertwine := valuation_bound_le_of_compatible g1.2 w'.1.2.1
    have bracket_eq_zero_of_fixed := valuation_bound_le_of_compatible w'.1.2 g1.2.1
    exact ⟨((a.l.analytic_continuity_2 g b.r _ _ w'.1.1).2.2.2.1 (is_admissible_matrix.witt_lie_lift b.𝔲 y.1) ((ad b y exi_122).1.exists_spanning_field_generators a.l)).2.2.2.1.2 (by omega),
      auxiliary_family_mono x₀ w'.1.2 (lie_compatible_of_small_range (small_range_sequence_of_det w'.1.2.1)) (by omega), by omega⟩
  · rintro p p' ⟨hp, hp', x, u, x', v, q, w, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration⟩ id
    have eval_complexity_bound : j.c ≤ c := (lF _).trans zc
    have admissible_parameter_pair := j.le.trans eval_complexity_bound
    obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := j.sc.sz
    obtain ⟨n, l, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ : ∃ n l, j.n < n ∧ PairedRepresentationBounds b.𝔲 n l x ∧ PolynomialExpressionBound l (Φ c) := by
      rcases (inv (j.reindex_sigma_of_admissible h) p' hp' x' v).2.2.2.2.2 c id with i | i
      · obtain ⟨𝔪, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2, core_condition_22⟩ := matrix_property_of_graded_generators g b.r c (exi_138.trans admissible_parameter_pair) (exists_common_period_mod_ideal.1.1.2.trans admissible_parameter_pair) _ _ _ _ _ _ _ b.𝒟.symm j.analytic_matrix_bounds.symm j.sc.sl g2 q g1.1
          w.2.1 w.2.2.1 lift_compatibility_of_intertwining (is_admissible_matrix.homogeneous_bound_prod_pow n1 eval_complexity_bound) i
        exact ⟨_, (𝔪, j.l.2), by dsimp only; omega, ⟨⟨m1, g1.2⟩, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, level_subgroup_of_matrix_and_polynomial, rfl⟩, core_condition_22, power_growth_estimate_of_le_pow.imp fun _ q => ⟨(q.1.trans eval_complexity_bound).trans (lF _), q.2⟩⟩
      · obtain ⟨V, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2⟩ := subalgebra_compatibility_bound x₀ y₀.weighted_monomial_mem (matrix_property_of_valuation_reduction _ c (height_growth_bounds_mono_1 exists_common_period_mod_ideal.2.2.2.1 admissible_parameter_pair)) g1.2 level_subgroup_of_matrix_and_polynomial w.2.2.2.1 w.2.2.2.2
          (power_growth_estimate_of_le_pow.imp fun _ q => ⟨q.1.trans eval_complexity_bound, q.2⟩) i
        exact ⟨_, (j.l.1, V), by dsimp only; omega, ⟨⟨g1.1, m1⟩, g2, lift_compatibility_of_intertwining, dot_product_singleton_words, rfl⟩, is_admissible_matrix.homogeneous_bound_prod_pow n1 (eval_complexity_bound.trans (lF _)), number_field_polynomial_data_2⟩
    obtain ⟨j', p'', e1, e2, k⟩ := bounded_coefficient_congr _ n l (admissible_parameter_pair.trans (lF c)) ad_mul_vec_eq_inclusion_mul_ad_mul_projection p hp x u mul_106
    exact ⟨j', p'', shifted_commutator_sandwich_eq_zero.trans_eq e1.symm, it ((congrArg Φ e2).le.trans ((lF _).trans (lF _))), k⟩
end ArithmeticAlgebra

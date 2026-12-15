import P.DifferentialValuationEstimate_M36587
import P.TrdegOfIndependentCoordinatePolynomial_M10301
import P.AlgebraicAdjoinOfSubset_M41756
set_option autoImplicit false

noncomputable section
namespace UniformPoints_1.IntegralFieldExtensions_3
open IntermediateField GT Set UniformBounds_1 UniformBounds_1.PlaneCurveCoordinates
open DynamicalSetting_1 (base_field)
variable {k F K L : Type} [Field k] [Field F] [Field K] [Field L] [Algebra k K] [CharZero k]
section
variable [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] {m : ℕ}

theorem arithmetic_family_base_change (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (uniform_bound_of_auxiliary_estimates : UniformBounds_1.intermediate_field_ideal_condition_3) (uniform_algebra_bounds_of_dehomogenization : UniformBounds_1.ideal_extension_condition) (j : K →ₐ[k] L) (exists_iterate_stable_prime_subset : GeometricReductionHypotheses k K) (fr : UniformBounds_1.IndependentTriple F j) (h : Ari_100 k K m) : Ari_100 F L m := by
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k F
  obtain ⟨σ, _, _, z, D, exists_valuation_comparison_family, g, symmetric_shear_conjugation, hg⟩ := h
  have h_loc_25147 : IsTranscendenceBasis F (j ∘ z) :=
    (GeneratedSubfields.theta_congruence_of_odd_level j exists_valuation_comparison_family.tb fr.1 fr.2).isTranscendenceBasis_iff_isAlgebraic.2 (GeneratedSubfields.hypersurface_bound_of_jacobian j exists_valuation_comparison_family.tb fr.1)
  obtain ⟨D', h_loc_15331, -⟩ := (exists_homogeneous_of_bounded_polynomial F L (IntermediateFieldGenerators_1.fg_of_adjoin_range_eq_top j fr.1 exists_valuation_comparison_family.fg) σ _ h_loc_25147).1
  have r : ∀ a ∈ ThetaAdditionLaw D m, j a ∈ ThetaAdditionLaw D' m := fun a ha => (uniform_bound_of_auxiliary_estimates k F L K j exists_iterate_stable_prime_subset fr σ z D D' m exists_valuation_comparison_family h_loc_15331).ge (Submodule.subset_span ⟨a, ha, rfl⟩)
  have a1 := r g (bifiltration_and_deriv_compatibility_of_over.2 fun O o => (hg O o).mono ((inv_le_one₀ (dot_one_pos_of_nonneg z O)).2 (one_le_height z O)))
  have a2 := fun i => r (z i * g) (bifiltration_and_deriv_compatibility_of_over.2 fun O o => (hg O o).smul ((mul_inv_le_iff₀ (dot_one_pos_of_nonneg z O)).2 ((log_height_le_of_comparison z O i).trans_eq (one_mul _).symm)))
  have eventually_eq_of_equal_invariants : j g ≠ 0 := (map_ne_zero j).2 symmetric_shear_conjugation
  refine (uniform_algebra_bounds_of_dehomogenization F L h_loc_15331.fg σ _ D' h_loc_15331 m).2.2.2.1.2 ⟨(Submodule.ne_bot_iff _).2 ⟨_, a1, eventually_eq_of_equal_invariants⟩,
    algebraic_adjoin_of_subset (adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨_, a2 i, _, a1, ?_⟩)) h_loc_25147.isAlgebraic_field⟩
  rw [map_mul, mul_div_cancel_right₀ _ eventually_eq_of_equal_invariants]
  rfl

theorem arithmetic_function_family_descent (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (uniform_bound_of_auxiliary_estimates : UniformBounds_1.intermediate_field_ideal_condition_3) (uniform_algebra_bounds_of_dehomogenization : UniformBounds_1.ideal_extension_condition) (j : K →ₐ[k] L) (f : extension_valuation_condition k K) (exists_iterate_stable_prime_subset : GeometricReductionHypotheses k K) (fr : UniformBounds_1.IndependentTriple F j) (h : Ari_100 F L m) : Ari_100 k K m := by
  classical
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k F
  obtain ⟨σ, _, z, tb⟩ := GeneratedSubfields.exists_finite_transcendence_basis f
  have := Fintype.ofFinite σ
  have h_loc_25147 : IsTranscendenceBasis F (j ∘ z) :=
    (GeneratedSubfields.theta_congruence_of_odd_level j tb fr.1 fr.2).isTranscendenceBasis_iff_isAlgebraic.2 (GeneratedSubfields.hypersurface_bound_of_jacobian j tb fr.1)
  obtain ⟨D, exists_valuation_comparison_family, -⟩ := (exists_homogeneous_of_bounded_polynomial k K f σ z tb).1
  obtain ⟨D', h_loc_15331, -⟩ := (exists_homogeneous_of_bounded_polynomial F L (IntermediateFieldGenerators_1.fg_of_adjoin_range_eq_top j fr.1 f) σ _ h_loc_25147).1
  have e := uniform_bound_of_auxiliary_estimates k F L K j exists_iterate_stable_prime_subset fr σ z D D' m exists_valuation_comparison_family h_loc_15331
  obtain ⟨n0, al⟩ := (uniform_algebra_bounds_of_dehomogenization F L h_loc_15331.fg σ _ D' h_loc_15331 m).2.2.2.1.1 h
  have n1 : ThetaAdditionLaw D m ≠ ⊥ := fun b => n0 (by rw [e, b]; simp)
  obtain ⟨u, hu, u0⟩ := (Submodule.ne_bot_iff _).1 n1
  refine (uniform_algebra_bounds_of_dehomogenization k K f σ z D exists_valuation_comparison_family m).2.2.2.1.2 ⟨n1, is_algebraic_of_trdeg_eq (F := F) j _ (algebraic_adjoin_of_subset (adjoin_le_iff.2 ?_) al)
    (tb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fintype σ)) fr.2⟩
  have q : ∀ y ∈ ThetaAdditionLaw D' m, y / j u ∈ adjoin F (range (j.comp (adjoin k {a | ∃ g ∈ ThetaAdditionLaw D m, ∃ g' ∈ ThetaAdditionLaw D m, a = g / g'}).val)) := fun y hy =>
    valuation_eval_degree_bound _ (fun c => IntermediateField.algebraMap_mem _ c) (by
      rintro _ ⟨a, ha, rfl⟩
      exact subset_adjoin _ _ (mem_range.2 ⟨⟨a / u, subset_adjoin _ _ (mem_setOf.2 ⟨a, ha, u, hu, rfl⟩)⟩, map_div₀ j a u⟩)) (e.le hy)
  rintro _ ⟨a, ha, b, hb, rfl⟩
  rw [← div_div_div_cancel_right₀ ((map_ne_zero j).2 u0) a b]
  exact div_mem (q a ha) (q b hb)
end

theorem geometric_reduction_of_bounds (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (exists_ring_model_of_product_independence : UniformBounds_1.prime_arithmetic_condition) (uniform_bound_of_auxiliary_estimates : UniformBounds_1.intermediate_field_ideal_condition_3) (uniform_algebra_bounds_of_dehomogenization : UniformBounds_1.ideal_extension_condition) (homogeneous_descent_of_ratio_generation : UniformBounds_1.ratio_multiplier_intermediate_valuation_condition) [Algebra base_field k] {n m w : ℕ} (f : extension_valuation_condition k K) (exists_iterate_stable_prime_subset : GeometricReductionHypotheses k K)
    (t : Algebra.trdeg k K = n) (m0 : 0 < m) (h : Ari_100 k K m) (hw : (n + 2) * (m + 1) ^ 2 ≤ w) : PlaneCurveParametrizationData k K w := by
  obtain ⟨k₁, K₁, fr, f₁, f₂, h_arg_12190⟩ := AlgebraicSubextensions.lifted_constraint_subspace base_field f exists_iterate_stable_prime_subset
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero base_field k₁
  exact (trdeg_of_independent_coordinate_polynomials exists_homogeneous_of_bounded_polynomial exists_ring_model_of_product_independence uniform_bound_of_auxiliary_estimates uniform_algebra_bounds_of_dehomogenization K₁.val f₂ h_arg_12190 fr w).1 (exists_valuation_adapted_coordinates uniform_algebra_bounds_of_dehomogenization homogeneous_descent_of_ratio_generation f₁ m0 (fr.2.symm.trans t) (arithmetic_function_family_descent exists_homogeneous_of_bounded_polynomial uniform_bound_of_auxiliary_estimates uniform_algebra_bounds_of_dehomogenization K₁.val f₂ h_arg_12190 fr h)
    ((Nat.le.intro (k := m * m + n * m + n + m + 1) (by ring)).trans hw))

theorem exists_uniform_witnesses (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (exists_ring_model_of_product_independence : UniformBounds_1.prime_arithmetic_condition) (uniform_bound_of_auxiliary_estimates : UniformBounds_1.intermediate_field_ideal_condition_3) (uniform_algebra_bounds_of_dehomogenization : UniformBounds_1.ideal_extension_condition) (homogeneous_descent_of_ratio_generation : UniformBounds_1.ratio_multiplier_intermediate_valuation_condition) : UniformPoints_1.differential_valuation_polynomial_condition := by
  intro k K _ _ _ _ fg σ _ _ z D exists_valuation_comparison_family exists_iterate_stable_prime_subset m m0 lv w hw
  obtain ⟨F, _, _, ⟨_⟩⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra k F), Nonempty (Algebra base_field F) := by
    have : Algebra.IsAlgebraic ℚ base_field := AlgebraicClosure.isAlgebraic ℚ
    exact ⟨AlgebraicClosure k, inferInstance, inferInstance,
      ⟨(IsAlgClosed.lift : base_field →ₐ[ℚ] AlgebraicClosure k).toRingHom.toAlgebra⟩⟩
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k F
  obtain ⟨L, _, _, _, _, j, fr⟩ := exists_ring_model_of_product_independence.2 k K fg F
  exact theta_addition_condition_of_plane_curve uniform_algebra_bounds_of_dehomogenization ((trdeg_of_independent_coordinate_polynomials exists_homogeneous_of_bounded_polynomial exists_ring_model_of_product_independence uniform_bound_of_auxiliary_estimates uniform_algebra_bounds_of_dehomogenization j fg exists_iterate_stable_prime_subset fr w).2 (geometric_reduction_of_bounds exists_homogeneous_of_bounded_polynomial exists_ring_model_of_product_independence uniform_bound_of_auxiliary_estimates uniform_algebra_bounds_of_dehomogenization homogeneous_descent_of_ratio_generation (IntermediateFieldGenerators_1.fg_of_adjoin_range_eq_top j fr.1 fg) (exists_ring_model_of_product_independence.1 k F L K j fg exists_iterate_stable_prime_subset fr).1
    (fr.2.trans (exists_valuation_comparison_family.tb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fintype σ))) m0 (arithmetic_family_base_change exists_homogeneous_of_bounded_polynomial uniform_bound_of_auxiliary_estimates uniform_algebra_bounds_of_dehomogenization j exists_iterate_stable_prime_subset fr lv) hw)) exists_valuation_comparison_family
end UniformPoints_1.IntegralFieldExtensions_3

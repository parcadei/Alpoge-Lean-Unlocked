import P.EtaleSolutionProductRatio_M43977
import P.ExistsUniformValuationBoundOfIsAlgebra_M77319
import P.PolynomialExpressionBoundMapOfMonomial_M27013
import P.UniformAnalyticContinuity_M46324
import P.ExistsPrimeLeOfDerivativeDetNotMem_M32187

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1.PlaneCurveCoordinates
open IntermediateField GT Set
open DynamicalSetting_1 (base_field)
variable {k F K L σ : Type} [Field k] [Field F] [Field K] [Field L] [Algebra k K] [Fintype σ] [DecidableEq σ]

variable (k K) in
def PlaneCurveParametrizationData (w : ℕ) : Prop := ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (z : σ → K) (D : _), OrthogonalTripotentDecomposition (k := k) z D ∧ ideal_set_condition k (ThetaAdditionLaw D w : Set K)

theorem bifiltration_and_deriv_compatibility_of_over {D : σ → Derivation k K K} {m : ℕ} {g : K} : g ∈ ThetaAdditionLaw D m ↔ PairedRepresentationBounds D m (fun _ => 1) g := by simp only [ThetaAdditionLaw, mem_valuation_submodule_iff]

variable [CharZero k]

theorem theta_addition_condition_of_plane_curve (uniform_algebra_bounds_of_dehomogenization : UniformBounds_1.ideal_extension_condition) {w : ℕ} (h : PlaneCurveParametrizationData k K w) {z : σ → K} {D : σ → Derivation k K K} (exists_valuation_comparison_family : OrthogonalTripotentDecomposition z D) : ideal_set_condition k (ThetaAdditionLaw D w : Set K) := by
  obtain ⟨σ', _, _, z', D', h_loc_15331, a⟩ := h
  obtain ⟨c, c0, hc⟩ := (uniform_algebra_bounds_of_dehomogenization k K exists_valuation_comparison_family.fg σ' z' D' h_loc_15331 w).2.2.1 σ z D exists_valuation_comparison_family
  exact scalar_of_preserves_annihilator (pow_ne_zero w c0) (fun g p => (hc w g).1 p) a

theorem exists_valuation_adapted_coordinates (uniform_algebra_bounds_of_dehomogenization : UniformBounds_1.ideal_extension_condition) (homogeneous_descent_of_ratio_generation : UniformBounds_1.ratio_multiplier_intermediate_valuation_condition) [Algebra base_field k] (f : extension_valuation_condition base_field k) {n m w : ℕ} (m0 : 0 < m) (t : Algebra.trdeg k K = n)
    (h : Ari_100 k K m) (hw : (n + 1) * m + 1 + m + m * ((n + 1) * m + 1) ≤ w) : PlaneCurveParametrizationData k K w := by
  obtain ⟨σ, _, _, z, D, exists_valuation_comparison_family, g, symmetric_shear_conjugation, hg⟩ := h
  have c : Fintype.card σ = n := by
    have e := exists_valuation_comparison_family.tb.cardinalMk_eq_trdeg.trans t
    rw [Cardinal.mk_fintype] at e
    exact_mod_cast e
  have sp := homogeneous_descent_of_ratio_generation k K exists_valuation_comparison_family.fg σ z D exists_valuation_comparison_family f m g symmetric_shear_conjugation hg
  rw [c] at sp
  exact ⟨σ, _, _, z, D, exists_valuation_comparison_family, fil_101 (ThetaAdditionLaw D) (bifiltration_and_deriv_compatibility_of_over.2 fun O _ => vanishing_of_opposite_linear_forms.2 (map_one _).le)
    (fun a => (uniform_algebra_bounds_of_dehomogenization k K exists_valuation_comparison_family.fg σ z D exists_valuation_comparison_family a).2.1) z m0 symmetric_shear_conjugation
    (bifiltration_and_deriv_compatibility_of_over.2 fun O o => (hg O o).mono ((inv_le_one₀ (dot_one_pos_of_nonneg z O)).2 (one_le_height z O)))
    (fun i => bifiltration_and_deriv_compatibility_of_over.2 fun O o => (hg O o).smul ((mul_inv_le_iff₀ (dot_one_pos_of_nonneg z O)).2 ((log_height_le_of_comparison z O i).trans_eq (one_mul _).symm))) sp hw⟩

variable [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]

theorem trdeg_of_independent_coordinate_polynomials (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (exists_ring_model_of_product_independence : UniformBounds_1.prime_arithmetic_condition) (uniform_bound_of_auxiliary_estimates : UniformBounds_1.intermediate_field_ideal_condition_3) (uniform_algebra_bounds_of_dehomogenization : UniformBounds_1.ideal_extension_condition) (j : K →ₐ[k] L) (f : extension_valuation_condition k K) (exists_iterate_stable_prime_subset : GeometricReductionHypotheses k K)
    (fr : IndependentTriple F j) (w : ℕ) : PlaneCurveParametrizationData k K w ↔ PlaneCurveParametrizationData F L w := by
  classical
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k F
  obtain ⟨σ, _, z, tb⟩ := GeneratedSubfields.exists_finite_transcendence_basis f
  have := Fintype.ofFinite σ
  have h_loc_25147 : IsTranscendenceBasis F (j ∘ z) :=
    (GeneratedSubfields.theta_congruence_of_odd_level j tb fr.1 fr.2).isTranscendenceBasis_iff_isAlgebraic.2 (GeneratedSubfields.hypersurface_bound_of_jacobian j tb fr.1)
  obtain ⟨D, exists_valuation_comparison_family, -⟩ := (exists_homogeneous_of_bounded_polynomial k K f σ z tb).1
  obtain ⟨D', h_loc_15331, -⟩ := (exists_homogeneous_of_bounded_polynomial F L (IntermediateFieldGenerators_1.fg_of_adjoin_range_eq_top j fr.1 f) σ _ h_loc_25147).1
  have e := uniform_bound_of_auxiliary_estimates k F L K j exists_iterate_stable_prime_subset fr σ z D D' w exists_valuation_comparison_family h_loc_15331
  refine ⟨fun h => ⟨σ, inferInstance, inferInstance, _, D', h_loc_15331, ?_⟩,
    fun h => ⟨σ, inferInstance, inferInstance, z, D, exists_valuation_comparison_family, exists_prime_le_of_derivative_det_not_mem j (exists_ring_model_of_product_independence.1 k F L K j f exists_iterate_stable_prime_subset fr).2.1 ?_⟩⟩
  · rw [e]
    exact up j fr.1 (theta_addition_condition_of_plane_curve uniform_algebra_bounds_of_dehomogenization h exists_valuation_comparison_family)
  · rw [← e]
    exact theta_addition_condition_of_plane_curve uniform_algebra_bounds_of_dehomogenization h h_loc_15331

theorem mid (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (exi_145 : UniformBounds_1.mv_polynomial_elimination_condition) (exists_ring_model_of_product_independence : UniformBounds_1.prime_arithmetic_condition) (uniform_bound_of_auxiliary_estimates : UniformBounds_1.intermediate_field_ideal_condition_3) (uniform_algebra_bounds_of_dehomogenization : UniformBounds_1.ideal_extension_condition) [Algebra base_field k] {n w : ℕ}
    (h : ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Algebra base_field k], extension_valuation_condition base_field k → GeometricReductionHypotheses k K →
      Algebra.trdeg k K = n → GeneralType_1 k K → PlaneCurveParametrizationData k K w) (exists_iterate_stable_prime_subset : GeometricReductionHypotheses k K) (t : Algebra.trdeg k K = n)
    (gt : GeneralType_1 k K) : PlaneCurveParametrizationData k K w := by
  obtain ⟨k₁, K₁, fr, f₁, f₂, h_arg_12190⟩ := AlgebraicSubextensions.lifted_constraint_subspace base_field gt.1 exists_iterate_stable_prime_subset
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero base_field k₁
  exact (trdeg_of_independent_coordinate_polynomials exists_homogeneous_of_bounded_polynomial exists_ring_model_of_product_independence uniform_bound_of_auxiliary_estimates uniform_algebra_bounds_of_dehomogenization K₁.val f₂ h_arg_12190 fr w).1 (h k₁ K₁ f₁ h_arg_12190 (fr.2.symm.trans t) (exi_145 k₁ k K K₁ K₁.val f₂ fr gt))

theorem uniform_intermediate_valuation_condition_1 : UniformBounds_1.general_position_bound_of_valuation_extension := by
  intro exists_homogeneous_of_bounded_polynomial sub exi_145 exists_ring_model_of_product_independence _ uniform_bound_of_auxiliary_estimates uniform_algebra_bounds_of_dehomogenization _ homogeneous_descent_of_ratio_generation hm0 n
  obtain ⟨m, m0, hm⟩ := hm0 n
  refine ⟨(n + 1) * m + 1 + m + m * ((n + 1) * m + 1), fun w hw k K _ _ _ _ z D exists_iterate_stable_prime_subset gt tb du => ?_⟩
  have exists_valuation_comparison_family : OrthogonalTripotentDecomposition z D := ⟨gt.1, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩
  obtain ⟨F, _, _, ⟨_⟩⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra k F), Nonempty (Algebra base_field F) := by
    have : Algebra.IsAlgebraic ℚ base_field := AlgebraicClosure.isAlgebraic ℚ
    exact ⟨AlgebraicClosure k, inferInstance, inferInstance,
      ⟨(IsAlgClosed.lift : base_field →ₐ[ℚ] AlgebraicClosure k).toRingHom.toAlgebra⟩⟩
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k F
  obtain ⟨L, _, _, _, _, j, fr⟩ := exists_ring_model_of_product_independence.2 k K gt.1 F
  have g := theta_addition_condition_of_plane_curve uniform_algebra_bounds_of_dehomogenization ((trdeg_of_independent_coordinate_polynomials exists_homogeneous_of_bounded_polynomial exists_ring_model_of_product_independence uniform_bound_of_auxiliary_estimates uniform_algebra_bounds_of_dehomogenization j gt.1 exists_iterate_stable_prime_subset fr w).2 (mid exists_homogeneous_of_bounded_polynomial exi_145 exists_ring_model_of_product_independence uniform_bound_of_auxiliary_estimates uniform_algebra_bounds_of_dehomogenization (n := n)
    (fun k K _ _ _ _ _ f exists_iterate_stable_prime_subset t gt => exists_valuation_adapted_coordinates uniform_algebra_bounds_of_dehomogenization homogeneous_descent_of_ratio_generation f m0 t (hm k K f exists_iterate_stable_prime_subset t gt) hw) (exists_ring_model_of_product_independence.1 k F L K j gt.1 exists_iterate_stable_prime_subset fr).1
    (fr.2.trans (tb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fin n)))
    (sub k F L K j gt (IntermediateFieldGenerators_1.fg_of_adjoin_range_eq_top j fr.1 gt.1) (IntermediateFieldGenerators_1.is_algebraic_of_adjoin_eq_top_1 _ fr.1)))) exists_valuation_comparison_family
  have rr : ∀ g, g ∈ ThetaAdditionLaw D w → Regular_1 D w g := fun g h => (IntermediateFieldGenerators_1.equivariant_domain_map_iff_injective_fderiv D w g).2 fun O o =>
    (bifiltration_and_deriv_compatibility_of_over.1 h O o).imp fun _ hu => ⟨hu.1, hu.2.trans_eq (one_mul _)⟩
  refine top_unique (g.ge.trans (adjoin.mono _ _ _ ?_))
  rintro _ ⟨a, p, b, q, rfl⟩
  exact ⟨a, b, rr a p, rr b q, rfl⟩

end UniformBounds_1.PlaneCurveCoordinates

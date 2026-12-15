import P.IsIntegralOfPrimeLocalTests_M51744
import P.PolynomialEstimateOfValuationData_M17577
import P.MatrixReductionOfAuxiliaryBounds_M17392

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.E7
open Matrix finite_scale_index.L finite_scale_index.indexed_polynomial_row finite_scale_index.E finite_scale_index.E.ArithmeticCoordinates_2 finite_scale_index.Top.U Module finite_scale_index.fib_100 finite_scale_index.indexed_polynomial_row.R
open W (bounded_presentation_embedding aeval_eq_zero_iff_of_prime_relation valuative_differential_condition)
variable {l : ℕ} [Fact l.Prime] {S : DerivationEmbeddingInvariance} {D D₁ : IsHypersurfacePresentation} {k : Equ_100} {y : complex_coordinate_condition D.n ℝ} {U : RootCorootAxioms D.n} {C : D.LevelIndexedCoordinateFamily}
variable (l C k y) in
def transcendence_basis_specialization_step : polynomial_base D.n (weighted_integrality_condition l) := Submodule.span (weighted_integrality_condition l) ((algebraMap ℚ_[l] (weighted_integrality_condition l) ∘ ·) '' (exists_simple_lie_retract l C k y : Set _))
theorem comp_mem_specialization {a} (h : a ∈ exists_simple_lie_retract l C k y) : ack_lower_bounds l ∘ a ∈ transcendence_basis_specialization_step l k y C := Submodule.subset_span ⟨a, h, rfl⟩
theorem mapped_action_mem_specialization {g : transform_compatible D.n ℚ_[l]} (h : ∀ a ∈ exists_simple_lie_retract l C k y, g *ᵥ a ∈ exists_simple_lie_retract l C k y) : ∀ v ∈ transcendence_basis_specialization_step l k y C, g.map (ack_lower_bounds l) *ᵥ v ∈ transcendence_basis_specialization_step l k y C :=
  (Submodule.span_le (p := (transcendence_basis_specialization_step l k y C).comap (g.map (ack_lower_bounds l)).mulVecLin)).2 fun _ ⟨a, u, e⟩ =>
    Submodule.subset_span ⟨_, h a u, e ▸ map_matrix_mul_vec_1 (ack_lower_bounds l) g a⟩
theorem mul_vec_mem_specialization {X} (c : X ∈ eval_two_relation_of_algebraic_coefficients D.L (weighted_integrality_condition l)) : ∀ v ∈ transcendence_basis_specialization_step l k y C, X *ᵥ v ∈ transcendence_basis_specialization_step l k y C :=
  invariant_subspace_mul_vec (fun ω w => map_minpoly_matrix (ack_lower_bounds l) ω ▸ mapped_action_mem_specialization (rational_action_mem_retract (chain_matrix_conditions_iff_descends.1 w))) c
theorem specialization_le_spanning_closure (tendsto_padic_of_pow_dvd_sub : polynomial_approximation_condition) : transcendence_basis_specialization_step l k y C ≤ exists_spanning_field_generators D.L (transcendence_basis_specialization_step l k y C) := Submodule.span_le.2 fun _ ⟨a, u, e⟩ => E7.lie_compatible_iff_le_normalizer.2 fun v w => by
  have := mapped_action_mem_specialization (E7.lie_compatible_iff_le_normalizer.1 (lie_retract_le_spanning_closure tendsto_padic_of_pow_dvd_sub u)) v w
  rwa [map_matrix_ad, show ack_lower_bounds l ∘ a = _ from e] at this
theorem function_algebra_obstruction (mul_mem_both : pair_of_lie_weight_reduction) (exists_finite_level_representatives : minimal_polynomial_prime_condition S) (complexity_select_option : Top.hypersurface_root_condition D U) (cr : polynomial_differentiation_condition_1.has_valuation_pullback_bounds D) (mt : D.subobject_of_weighted_submodule y = U) (exi_136 : FiniteEvaluationScheme D y U) (integrable_fderiv_smul : (S.C D).GeneratedFunctionAlgebra k y)
    (not_countable_image_ball : ¬ ∃ g m, Nonempty (Sym_100.SeparatingFormFamily D.L D.y₀ g m)) (a) : a ∈ exists_simple_lie_retract l (S.C D) k y :=
  mem_of_base_change_mem_span (B := weighted_integrality_condition l) ((eq_top_of_invariant_projectors D.mem (V := transcendence_basis_specialization_step l k y (S.C D)) fun ε c i d x => span_mul_vec_le (fun _ u => mul_vec_mem_specialization c _ (comp_mem_specialization u))
    (((exists_finite_level_representatives D U y k l ε complexity_select_option cr mt exi_136 integrable_fderiv_smul ⟨i, chain_matrix_conditions_iff_descends.1 c, d⟩).resolve_right fun ⟨h_arg_3013, a, h, h_arg_9587, _, _, a0, ht, hl, valuation_eq_uniformizer_pow_2⟩ => valuation_eq_uniformizer_pow_2 (mul_mem_both D l ε h_arg_3013 a
      (span_mul_vec_le (fun _ _ => LinearMap.mem_range_self ε.mulVecLin _) a0) h h_arg_9587 y integrable_fderiv_smul.1 (valuative_differential_of_valuation cr) not_countable_image_ball ⟨i, chain_matrix_conditions_iff_descends.1 c, d⟩ hl ht)).ge
        ⟨x, rfl⟩)).ge trivial)
omit [Fact l.Prime] in
theorem exists_analytic_local_left_inverse {α : ThetaOrbitSeparation D₁ D} (h : ∀ a, α *ᵥ a = 0 → a = 0) (K : Type) [Field K] [CharZero K] : ∃ ψ : InvolutionPreservingRepresentation D₁.n D.n K, ψ * minpoly_eq_of_monic_irreducible K α = 1 := by
  obtain ⟨f, e⟩ := α.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 h)
  refine ⟨minpoly_eq_of_monic_irreducible K (LinearMap.toMatrix' f), (map_rational_matrix_mul_1 _ _).symm.trans ((congrArg _ (ext_iff_mulVec.2 fun a => ?_)).trans matrix_invariant_one)⟩
  rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]
  exact LinearMap.congr_fun e a
theorem matrix_comparison_of_valuative_condition (on : Sym_100.local_automorphism_compatibility_criterion) (transform_polynomial_pair : galois_level_hom_compatibility) (integral_base_of_positive_level : multivariate_polynomial_condition_29) (mul_mem_both : pair_of_lie_weight_reduction) (exists_finite_level_representatives : minimal_polynomial_prime_condition S) (matrix_subspace_decomposition : indexed_polynomial_row.absolute_value_extension_condition) (hm : arithmetic_point_bound_under_hom S) (eta_100 : polynomial_relation_condition_18) (cont_diff_at_smul_fderiv_apply : valuative_differential_condition D)
    (t : D.ultrafilter_bounded ⊤ y) (mt : D.subobject_of_weighted_submodule y = ⊤) (integrable_fderiv_smul : (S.C D).GeneratedFunctionAlgebra k y) (exists_bezout_on_zero_locus : ¬ BasePointFreeForms D ⊤ y) (a) : a ∈ exists_simple_lie_retract l (S.C D) k y := by
  obtain ⟨D₂, ι, X, complexity_select_option, cr, eval_eq_zero_of_aeval_eq_zero_of_indep⟩ := matrix_subspace_decomposition D cont_diff_at_smul_fderiv_apply fun ⟨_, _, ⟨c⟩⟩ => exists_bezout_on_zero_locus (base_point_free_of_quotient_relation on c integrable_fderiv_smul.1)
  have hι : D.Hom D₂ ι := ⟨eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.1, eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.2.1⟩
  have lie_hom_of_commutator : Top.U.rectangular_matrix_condition D.L D₂.L ι := hι.1
  have inj : ∀ a, ι *ᵥ a = 0 → a = 0 := LinearMap.ker_eq_bot'.1 (Submodule.finrank_eq_zero.1 (by
    have := ι.mulVecLin.finrank_range_add_finrank_ker
    rwa [show finrank ℚ (LinearMap.range ι.mulVecLin) = _ from eval_eq_zero_of_aeval_eq_zero_of_indep.2.1, finrank_fin_fun, add_eq_left] at this))
  obtain ⟨η, hη⟩ := exists_arithmetic_point integrable_fderiv_smul
  obtain ⟨k', shifted_commutator_sandwich_eq_zero, -, ite_101, -⟩ := (hm D D₂ ι hι).choose_spec y k η integrable_fderiv_smul hη
  have ist_101 := E7.valuation_le_one_of_aut integrable_fderiv_smul shifted_commutator_sandwich_eq_zero ite_101.2.1
  have dot_product_singleton_words : D₂.subobject_of_weighted_submodule (aeval_eq_zero_iff_of_prime_relation ι y) = LinearMap.range ι.mulVecLin := le_antisymm (transform_subobject_le_lie ⟨ite_101.1, complexity_select_option.1.1, by
    rw [← Submodule.map_top, map_mem_of_generators_mem]; exact ⟨y, mem_derivation_residue_set_top, rfl⟩⟩) (by rw [← Submodule.map_top, ← mt]; exact map_submodule_le_transformed hι integrable_fderiv_smul.1)
  have exi_136 : FiniteEvaluationScheme D₂ (aeval_eq_zero_iff_of_prime_relation ι y) (LinearMap.range ι.mulVecLin) := by
    refine ⟨⟨Submodule.map_top ι.mulVecLin ▸ (frame_comparison_mul_vec hι integrable_fderiv_smul.1).eq_zero_of_mem_kernel t, fun z => cont_diff_at_smul_fderiv_apply.1 (funext fun i => absurd (congrFun
      (inj (Pi.single i 1) (z.le ⟨_, rfl⟩)) i) (by simp))⟩, fun V v le _ ⟨b, e⟩ => e ▸ ((cont_diff_at_smul_fderiv_apply.2 (V.comap ι.mulVecLin) fun x z u =>
        show ι *ᵥ _ ∈ V from ?_).resolve_left fun z => v.2 (eq_bot_iff.2 fun c u => ?_)).ge (Submodule.mem_top (x := b))⟩
    · rw [lie_hom_of_commutator.exists_integral_commutator_expansion]
      exact mem_centralizer_bot_iff.1 (transform_subobject_le_lie (small_range_sequence_of_admissible v.1.1) (dot_product_singleton_words.ge ⟨x, rfl⟩)) _ u
    · obtain ⟨c, rfl⟩ := le u
      rw [(Submodule.mem_bot ℚ).1 (z.le u), map_zero]
      exact zero_mem _
  obtain ⟨ψ, i⟩ := exists_analytic_local_left_inverse inj ℚ_[l]
  have e : eval_tensor_polynomial ι ℚ_[l] *ᵥ ((scaled_mul_mem_filtration D₂.L ℚ_[l])⁻¹ * ψᵀ * scaled_mul_mem_filtration D.L ℚ_[l]) *ᵥ a = a := by
    rw [mulVec_mulVec, eval_tensor_polynomial, Matrix.mul_assoc _ ψᵀ, Matrix.mul_assoc, ← Matrix.mul_assoc (scaled_mul_mem_filtration D₂.L _), mul_nonsing_inv _ (killing_det_ne_zero D₂.mem).isUnit,
      Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ ψᵀ, ← transpose_mul, i, transpose_one, Matrix.one_mul,
      nonsing_inv_mul _ (killing_det_ne_zero D.mem).isUnit, one_mulVec]
  rw [← e, ← mulVecLin_apply, ← Submodule.mem_comap]
  refine retract_le_of_generators_mem (fun ω w g' ⟨u', ⟨σ, f, q⟩, t'⟩ b s => ?_) (function_algebra_obstruction mul_mem_both exists_finite_level_representatives complexity_select_option cr dot_product_singleton_words exi_136 ite_101 (fun ⟨_, _, ⟨c⟩⟩ => exists_bezout_on_zero_locus ((frame_comparison_mul_vec hι integrable_fderiv_smul.1).base_point_free_of_frame_comparison
    (U' := ⊤) (fun a _ => inj a) (fun _ _ => trivial) (base_point_free_of_quotient_relation on c ite_101.1))) _)
  obtain ⟨u, p⟩ := (integral_base_of_positive_level D _ k' y ist_101).2.1 σ f
  obtain ⟨g, tg⟩ := exists_two_point_test_function (l := l) p
  have m : g ∈ eventual_transform_set l (S.C D) k y := exists_shifted_power_bound shifted_commutator_sandwich_eq_zero ⟨u, ⟨σ, f, p⟩, tg⟩
  obtain ⟨β, evr_100, blm_100, def_100⟩ := exists_two_point_transport transform_polynomial_pair hι p q tg t'
  obtain rfl : ι = β := ext_iff_mulVec.2 fun x => app_eq_of_eq_on_unit lie_hom_of_commutator evr_100.1 blm_100 x (mt.ge trivial)
  obtain ⟨a₁, s₁, r⟩ := exists_restricted_matrix_bounds D.mem i (parabolic_of_mem_eventual_transform m) def_100 s
  obtain rfl : b = minpoly_eq_of_monic_irreducible _ ι *ᵥ a₁ := ad_injective_1 D₂.mem (ext_iff_mulVec.2 (complex_coordinates_belong_to_neighborhood (V := LinearMap.eqLocus (ad D₂.L _ b).mulVecLin
    (ad D₂.L _ (minpoly_eq_of_monic_irreducible _ ι *ᵥ a₁)).mulVecLin) fun v => substitution_mem_of_mem_span (by
      rintro _ ⟨X, x, c, rfl⟩
      show ad D₂.L _ b *ᵥ _ = ad D₂.L _ (minpoly_eq_of_monic_irreducible _ ι *ᵥ a₁) *ᵥ _
      rw [← rat_matrix_mul_vec_scalar_extension, ← rat_matrix_mul_vec_scalar_extension, ← ad_mul_vec_coordinates (special_dimension_map_mem (chain_matrix_conditions_iff_descends.2 c)), ← ad_mul_vec_coordinates (special_dimension_map_mem (chain_matrix_conditions_iff_descends.2 c)), ← (lie_hom_of_commutator.derivation_valuation_bound_mono _).exists_integral_commutator_expansion, mulVec_mulVec _ (ad _ _ b), r,
        ← mulVec_mulVec]) v (eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.2.2.2 trivial)))
  rw [Submodule.mem_comap, mulVecLin_apply, mulVec_mulVec, mulVec_mulVec]
  exact invariant_subspace_mul_vec (fun ω w => rational_action_mem_retract (chain_matrix_conditions_iff_descends.1 w)) (conjugate_mem_special_dimension lie_hom_of_commutator (special_dimension_map_mem (chain_matrix_conditions_iff_descends.2 w))) _ (lie_mem' m s₁)
set_option maxHeartbeats 800000 in
theorem finite_evaluation_comparison (on : Sym_100.local_automorphism_compatibility_criterion) (transform_polynomial_pair : galois_level_hom_compatibility) (integral_base_of_positive_level : multivariate_polynomial_condition_29) (mul_mem_both : pair_of_lie_weight_reduction) (exists_finite_level_representatives : minimal_polynomial_prime_condition S) (X : indexed_polynomial_row.Ext S) (eta_100 : polynomial_relation_condition_18) (ex : embedded_point_condition D U y) (exi_136 : FiniteEvaluationScheme D y U)
    (integrable_fderiv_smul : (S.C D).GeneratedFunctionAlgebra k y) : ∃ (D₁ : IsHypersurfacePresentation) (φ : ThetaOrbitSeparation D₁ D), Top.U.rectangular_matrix_condition D₁.L D.L φ ∧ LinearMap.range φ.mulVecLin = U ∧
      ∀ V : polynomial_base D₁.n ℚ_[l], (∀ ω ∈ eval_two_relation_of_algebraic_coefficients D₁.L ℚ, ∀ g ∈ eventual_transform_set l (S.C D) k y, ∀ a a₁, RationalMatrixFamilyBounds D.L g a →
        ad D.L ℚ_[l] a * minpoly_eq_of_monic_irreducible ℚ_[l] φ = minpoly_eq_of_monic_irreducible ℚ_[l] φ * ad D₁.L ℚ_[l] a₁ → minpoly_eq_of_monic_irreducible _ ω *ᵥ a₁ ∈ V) → ∀ b, b ∈ V := by
  obtain ⟨D₁, φ, cont_diff_at_smul_fderiv_apply, em, hx, hy, hk⟩ := X.complexity_select_option.2.2.1 D U y exi_136
  obtain ⟨k', shifted_commutator_sandwich_eq_zero, ist_101, hk⟩ := hk k integrable_fderiv_smul
  have lie_hom_of_commutator : Top.U.rectangular_matrix_condition D₁.L D.L (fib_100.pairing_condition_of_abs_det_le φ) := matrix_norm_condition_map (Int.castRingHom ℚ) em.2
  have weierstrass_invariants_and_torsion_mem : LinearMap.range (fib_100.pairing_condition_of_abs_det_le φ).mulVecLin = U := by
    refine le_antisymm ?_ fun x u => ?_
    · rintro _ ⟨x, rfl⟩
      obtain ⟨d, A, -, p, q, -⟩ := exists_common_denominator_pair x x
      rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ).2 p.ne'), ← map_smul, ← q, mulVecLin_apply, ← int_mul_vec_cast_rat]
      exact (hx _).2 ⟨A, rfl⟩
    · obtain ⟨d, A, -, p, q, -⟩ := exists_common_denominator_pair x x
      rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ).2 p.ne')]
      obtain ⟨B, r⟩ := (hx A).1 (q ▸ U.smul_mem _ u)
      exact ⟨prime_dvd_of_deriv_eq_zero_of_residue_eq_zero B, (int_mul_vec_cast_rat φ B).symm.trans (r ▸ q)⟩
  have inj : ∀ a, fib_100.pairing_condition_of_abs_det_le φ *ᵥ a = 0 → a = 0 := LinearMap.ker_eq_bot'.1 ((cont_diff_at_smul_fderiv_apply.2 (LinearMap.ker (fib_100.pairing_condition_of_abs_det_le φ).mulVecLin) fun x z u =>
    (lie_hom_of_commutator.exists_integral_commutator_expansion x z).trans ((congrArg _ u).trans (mulVec_zero _))).resolve_right fun z => exi_136.1.2 (by
      rw [← weierstrass_invariants_and_torsion_mem, LinearMap.ker_eq_top.1 z, LinearMap.range_zero]))
  rw [show Lie.graph_coordinates φ = exists_positive_trace_ratio (fib_100.pairing_condition_of_abs_det_le φ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm] at hy
  have r1 : frame_kernel_comparison D₁ D ⊤ (fib_100.pairing_condition_of_abs_det_le φ) D₁.y₀ y := ⟨integrable_fderiv_smul.1, fun x _ => ⟨fun x' _ => lie_hom_of_commutator.exists_integral_commutator_expansion x x', by
    rw [ad_sub_1, Matrix.sub_mul, sub_eq_zero] at hy
    rw [← lifted_matrix_mul_vec, mulVec_mulVec, hy, ← mulVec_mulVec]
    exact ((lie_hom_of_commutator.derivation_valuation_bound_mono ℝ).exists_integral_commutator_expansion D₁.y₀ (cartier_operator_of_perfect_field x)).symm⟩⟩
  obtain ⟨β, evr_100, r2⟩ := r1.symm ⟨ist_101.1, fun _ _ _ _ => trivial, fun _ _ => mem_derivation_residue_set_top⟩ fun a _ => inj a
  rw [Submodule.map_top, weierstrass_invariants_and_torsion_mem] at r2
  have mt : D₁.subobject_of_weighted_submodule D₁.y₀ = ⊤ := Submodule.eq_top_iff'.2 fun a => by
    have cs : ∀ b, ∀ c ∈ D.exists_common_valuation_denominator U, ad D.L ℚ (fib_100.pairing_condition_of_abs_det_le φ *ᵥ b) *ᵥ c = 0 := fun b c u => mem_matrix_centralizer_iff.1 u _ (weierstrass_invariants_and_torsion_mem.le ⟨b, rfl⟩)
    obtain ⟨_, ⟨b, u, rfl⟩, c, v, e⟩ := Submodule.mem_sup.1 (transform_subobject_le_lie (V := (D₁.subobject_of_weighted_submodule D₁.y₀).map (fib_100.pairing_condition_of_abs_det_le φ).mulVecLin ⊔ D.exists_common_valuation_denominator U) ⟨integrable_fderiv_smul.1,
      fun x p z q => by
        obtain ⟨_, ⟨b, u, rfl⟩, c, v, rfl⟩ := Submodule.mem_sup.1 p
        obtain ⟨_, ⟨b', u', rfl⟩, c', v', rfl⟩ := Submodule.mem_sup.1 q
        rw [ad_add_3, add_mulVec, mulVec_add, mulVec_add, mulVecLin_apply, mulVecLin_apply, cs b c' v', ad_mul_vec_eq_neg_swap c, cs b' c v, neg_zero,
          add_zero, zero_add, ← lie_hom_of_commutator.exists_integral_commutator_expansion]
        exact Submodule.add_mem_sup ⟨_, (small_range_sequence_of_det ist_101.1).2.1 b u b' u', rfl⟩ (mem_matrix_centralizer_iff.2 fun x w => by
          rw [exists_section_derivative_matrix, mem_matrix_centralizer_iff.1 v x w, mem_matrix_centralizer_iff.1 v' x w, ad_zero_2, zero_mulVec, mulVec_zero, add_zero]), by
        rw [derivation_residue_sup, map_mem_of_generators_mem, ← add_sub_cancel (exists_positive_trace_ratio (fib_100.pairing_condition_of_abs_det_le φ) *ᵥ D₁.y₀) y]
        refine Submodule.add_mem_sup ⟨_, (small_range_sequence_of_det ist_101.1).2.2, rfl⟩ (mem_centralizer_iff_ad_mul_vec_eq_zero.2 fun x w => ?_)
        rw [← weierstrass_invariants_and_torsion_mem, ← Submodule.map_top, map_mem_of_generators_mem] at w
        obtain ⟨x, -, rfl⟩ := w
        rw [ad_mul_vec_eq_neg_swap, mulVecLin_apply, mulVec_mulVec, hy, zero_mulVec, neg_zero]⟩ (ex.2.1 (weierstrass_invariants_and_torsion_mem.le ⟨a, rfl⟩)))
    rwa [sub_eq_zero.1 (eq_zero_of_ad_eq_zero D₁.mem (x := a - b) (ext_iff_mulVec.2 fun x => (inj _ (by
      rw [lie_hom_of_commutator.exists_integral_commutator_expansion, ad_mul_vec_eq_neg_swap, show fib_100.pairing_condition_of_abs_det_le φ *ᵥ (a - b) = c from (mulVec_sub _ _ _).trans (sub_eq_of_eq_add' e.symm), cs x c v, neg_zero])).trans
        (zero_mulVec x).symm))]
  have sum_vanishes_iff_on_uniqueness_sets : U.map β.mulVecLin = ⊤ := Submodule.eq_top_iff'.2 fun a => ⟨_, weierstrass_invariants_and_torsion_mem.le ⟨a, rfl⟩, evr_100 a trivial⟩
  obtain ⟨ψ, i⟩ := exists_analytic_local_left_inverse inj ℚ_[l]
  refine ⟨D₁, _, lie_hom_of_commutator, weierstrass_invariants_and_torsion_mem, fun V h b => retract_le_of_generators_mem (fun ω w g₁ m a₁ s => ?_) (matrix_comparison_of_valuative_condition on transform_polynomial_pair integral_base_of_positive_level mul_mem_both exists_finite_level_representatives X.complexity_select_option.1 X.complexity_select_option.2.1 eta_100 cont_diff_at_smul_fderiv_apply (sum_vanishes_iff_on_uniqueness_sets ▸ r2.eq_zero_of_mem_kernel ex.1) mt ist_101
    (fun s => (embedded_point_iff_unique_periodic_preimage.1 ex).2.2 U le_rfl exi_136.1.2 ex.1 (r2.base_point_free_of_frame_comparison (U' := ⊤) (fun a u z => ?_) (fun _ _ => trivial) s)) b)⟩
  · obtain ⟨u₁, ⟨σ, f, q⟩, t₁⟩ := id m
    obtain ⟨u, p⟩ := (integral_base_of_positive_level D _ k y integrable_fderiv_smul).2.1 σ fun a v => f a (shifted_commutator_sandwich_eq_zero v)
    obtain ⟨g, t⟩ := exists_two_point_test_function (l := l) p
    have m' : g ∈ eventual_transform_set l (S.C D) k y := ⟨u, ⟨σ, fun a v => f a (shifted_commutator_sandwich_eq_zero v), p⟩, t⟩
    obtain ⟨a, s'⟩ := (eta_100 _ D.L l g ⟨_, D.mem⟩ (local_bracket_of_eventual_transform m')).1
    obtain ⟨a', s₁, r⟩ := exists_restricted_matrix_bounds D₁.mem i (parabolic_of_mem_eventual_transform m) (by
      rw [rational_matrix_cast_eq_frobenius_lift]; exact (coordinate_transform_condition.mul t (.const φ)).eq ((coordinate_transform_condition.const φ).mul t₁) fun j => hk σ u u₁ f p q _ (derivation_finset_prod j)) s'
    obtain ⟨c, -, rfl⟩ := ((eta_100 _ D₁.L l _ ⟨_, D₁.mem⟩ (local_bracket_of_eventual_transform m)).2 a' s₁).2.1 a₁ s
    rw [mulVec_smul]
    exact V.smul_mem _ (h ω (chain_matrix_conditions_iff_descends.2 w) g m' a a' s' r)
  · obtain ⟨a, rfl⟩ := weierstrass_invariants_and_torsion_mem.ge u
    rw [(evr_100 a trivial).symm.trans z, map_zero]
end finite_scale_index.E7

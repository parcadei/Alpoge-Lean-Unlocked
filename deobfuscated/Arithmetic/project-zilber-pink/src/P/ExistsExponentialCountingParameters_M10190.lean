import P.GeneralTypeFiniteSupCondition_M36181
import P.DistLeOfRareResidueError_M45097
import P.HomogeneousVanishingBound_M60673

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.H.CoordinateSubmodule
open finite_scale_index finite_scale_index.L ArithmeticMatrix ArithmeticMatrix.L ArithmeticMatrix.PeriodDomainRepresentation Matrix
open finite_scale_index.fib_100.BoundedMatrixComparison (bound_succ_of_transfer append_linear_map exists_split_fin_vector transfer_product_coordinates)
open finite_scale_index.fib_100.bounded_integral_flat_relation (mono algebraic_independent_of_adjoin_eq_top)
open finite_scale_index.fib_100.coordinate_neighborhood (commute_or_bounded_common_multiple exists_differential_span_certificate_1 rational_coordinate_cast integral_matrix_transform_injective)
open PolynomialMethods (ContainsSpecialLinear_1 A GradedFractionGenerators mem_succ_of_bounded_iteration HeightGrowthBounds)
open SiegelGeometry (upper_half_plane_relation power_series_order_ideal exists_derivation_over_algebraic_extension RationalAndLocalMatrixData)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r R : ℕ} {B : PeriodDomainRepresentation g} {F : ℕ → ℕ}

theorem m768693 {n : ℕ} (γ : matrix_transformation_group n) (U : RootCorootAxioms n) : (U.map (inv_height_bound_iff_mul_mem γ).mulVecLin).map (inv_height_bound_iff_mul_mem γ⁻¹).mulVecLin = U := by
  rw [← Submodule.map_comp, ← mulVecLin_mul, show inv_height_bound_iff_mul_mem γ⁻¹ * inv_height_bound_iff_mul_mem γ = 1 from (lift_mul_inv_and_inv_mul (R := ℚ) γ).2, mulVecLin_one, Submodule.map_id]
theorem inj {n : ℕ} (γ : matrix_transformation_group n) : Function.Injective (inv_height_bound_iff_mul_mem γ).mulVecLin := LinearMap.ker_eq_bot.1
  ((m768693 γ _).symm.trans (by rw [LinearMap.le_ker_iff_map.1 le_rfl, Submodule.map_bot]))

theorem exists_bounded_integral_transform {G : ℕ} (γ : SiegelGeometry.GermExpressionBound G) {𝔩 h_arg_6425 : SiegelGeometry.Lie G} (c : RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension γ.1) 𝔩 h_arg_6425) (h : 𝔩.toSubmodule ≤ Submodule.span ℚ
    {A ∈ 𝔩 | ∃ C : upper_half_plane_relation G ℤ, (∀ i j, |C i j| ≤ R) ∧ exists_derivation_over_algebraic_extension C = exists_derivation_over_algebraic_extension γ.1 * A * exists_derivation_over_algebraic_extension γ⁻¹.1}) :
    h_arg_6425.toSubmodule ≤ Submodule.span ℚ {A ∈ h_arg_6425 | ∃ C : upper_half_plane_relation G ℤ, (∀ i j, |C i j| ≤ R) ∧ A = exists_derivation_over_algebraic_extension C} := fun A hA => by
  have e : exists_derivation_over_algebraic_extension γ.1 * exists_derivation_over_algebraic_extension γ⁻¹.1 = 1 := by
    rw [← is_admissible_matrix.germ_value_mul, mul_inv_cancel]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have h1 := h ((is_admissible_matrix.rational_and_local_matrix_data_symm γ c A).1 hA)
  rw [← is_admissible_matrix.inverse_matrix_mul_self, inv_inv] at h1
  have e' : A = exists_derivation_over_algebraic_extension γ.1 * (exists_derivation_over_algebraic_extension γ⁻¹.1 * A * exists_derivation_over_algebraic_extension γ.1) * exists_derivation_over_algebraic_extension γ⁻¹.1 := by
    simp only [← Matrix.mul_assoc, e, Matrix.one_mul]
    rw [Matrix.mul_assoc, e, Matrix.mul_one]
  rw [e']
  generalize exists_derivation_over_algebraic_extension γ⁻¹.1 * A * exists_derivation_over_algebraic_extension γ.1 = X at h1
  induction h1 using Submodule.span_induction with
  | mem X h =>
    obtain ⟨h1, C, c1, c2⟩ := h
    exact Submodule.subset_span ⟨by rw [is_admissible_matrix.inverse_matrix_mul_self]; exact (c X).1 h1, C, c1, c2.symm⟩
  | zero => rw [Matrix.mul_zero, Matrix.zero_mul]; exact zero_mem _
  | add X Y _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul]; exact add_mem hx hy
  | smul t X _ hx => rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ t hx

theorem exists_exponential_counting_parameters {n : ℕ} (definable_vector_combination : ContainsSpecialLinear_1 R) (hg : g ≤ R) (hn : n ≤ R) : n.factorial * ((g + g) * (g + g) * (R * R)) ^ n ≤ A 9 R :=
  have a := PolynomialMethods.NumberFieldPolynomials_5.ad (j := 0) definable_vector_combination hg hg
  PolynomialMethods.NumberFieldPolynomials_5.up (PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter (j := 4) definable_vector_combination (PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination (PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound hn)) (PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination (PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination (PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination a a)
    (PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination (PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl) (PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl))) (PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound hn)))

theorem reduction_of_bounded_integral_representatives (a : EmbeddingWeightHypotheses) (s : valuative_approximation B R) (l : g ≤ R) {𝔩 : SiegelGeometry.Lie (g + r)} (p : ∀ A ∈ 𝔩, is_admissible_matrix.rational_block_condition A)
    (h : 𝔩.toSubmodule ≤ Submodule.span ℚ {A ∈ 𝔩 | ∃ C : upper_half_plane_relation (g + r) ℤ, (∀ i j, |C i j| ≤ R) ∧ A = exists_derivation_over_algebraic_extension C}) :
    fib_100.finite_index_span_condition (det_rename_update_eq_update_row B 𝔩) (A 9 R) := by
  obtain ⟨b, ρ, m⟩ := exists_differential_span_certificate_1 B.real_bound_of_theta_relations
  intro w hw
  obtain ⟨C, c1, c2⟩ := (common_denominator_congruence a p).1 hw
  have curve_point_vanishing_of_fiber_hypotheses := h c1
  have k : is_admissible_matrix.algebraic_descent_of_valuation_tests C ∈ (Submodule.span ℚ {x ∈ det_rename_update_eq_update_row B 𝔩 | ∃ a, x = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∧ ∀ i, |a i| ≤ (A 9 R : ℕ)}).map B.ρ := by
    clear c1 c2
    induction curve_point_vanishing_of_fiber_hypotheses using Submodule.span_induction with
    | mem C h =>
      obtain ⟨h1, Z, map_zeta_ratio_inv_action, rfl⟩ := h
      obtain ⟨u, hu⟩ := (B.real_bound_of_theta_relations.2.1 _).1 (descent_mul_eq a (p _ h1))
      obtain ⟨t, rfl⟩ := (B.real_bound_of_theta_relations.2.2.1 u).2 ⟨is_admissible_matrix.algebraic_descent_of_valuation_tests Z, hu⟩
      refine ⟨_, Submodule.subset_span ⟨(common_denominator_congruence a p).2 ⟨_, h1, hu.symm⟩, t, rfl, fun j => ?_⟩, hu⟩
      have e : commute_or_bounded_common_multiple ℤ b t = is_admissible_matrix.algebraic_descent_of_valuation_tests Z := integral_matrix_transform_injective (by rw [rational_coordinate_cast, ← ρ]; exact hu)
      have q (t : complex_coordinate_condition B.LieDirectSumDecomposition.n ℤ) (p : power_series_order_ideal g × power_series_order_ideal g) : (of (fun (p : power_series_order_ideal g × power_series_order_ideal g) j => b j p.1 p.2) *ᵥ t) p = commute_or_bounded_common_multiple ℤ b t p.1 p.2 :=
        (Finset.sum_congr rfl fun j _ => mul_comm (b j p.1 p.2) (t j)).trans (T.int_linear_combination_apply b t p.1 p.2).symm
      refine (T.homogeneous_bound_of_uniqueness (X := R) (M := of fun (p : power_series_order_ideal g × power_series_order_ideal g) j => b j p.1 p.2) (fun t z => m.inj ((Matrix.ext fun p p' =>
        (q t (p, p')).symm.trans (congrFun z _)).trans (map_zero _).symm)) (fun p j => T.abs_basis_entry_le s ρ j p.1 p.2)
        (fun p => by rw [q, e]; exact map_zeta_ratio_inv_action _ _) j).trans (Int.ofNat_le.2 ?_)
      simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
      exact exists_exponential_counting_parameters s.1.1 l s.2.1.2.1.1
    | zero => exact zero_mem _
    | add X Y _ _ hx hy => exact add_mem hx hy
    | smul t X _ hx => exact Submodule.smul_mem _ t hx
  obtain ⟨w', h1, h2⟩ := k
  exact B.real_bound_of_theta_relations.1 (h2.trans c2) ▸ h1

theorem finite_index_bound_restrict_left {D D' E : IsHypersurfacePresentation} (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n) {V : RootCorootAxioms D.n} {X : ℕ} (o : 1 ≤ X) (h : fib_100.finite_index_span_condition V X) :
    fib_100.finite_index_span_condition (bilinear_operation_bound (e ∘ .inl) V) X := fun z u => by
  obtain ⟨a, b, rfl⟩ := exists_split_fin_vector e z
  have m : ∀ a b, bound_succ_of_transfer e a b ∈ bilinear_operation_bound (e ∘ .inl) V ↔ a ∈ V := fun a b => by
    show fib_100.thi_100 e a b ∘ (e ∘ .inl) ∈ V ↔ _
    rw [block_projection_1]
  let W := (Submodule.span ℚ {x ∈ bilinear_operation_bound (e ∘ .inl) V | ∃ a, x = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∧ ∀ i, |a i| ≤ X}).comap (append_linear_map ℚ e)
  have k : ∀ (a : complex_coordinate_condition D.n ℤ) (b : complex_coordinate_condition D'.n ℤ), prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ V → (∀ i, |a i| ≤ X) → (∀ i, |b i| ≤ X) → (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) ∈ W :=
    fun a b shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection => Submodule.subset_span ⟨(m _ _).2 shifted_commutator_sandwich_eq_zero, bound_succ_of_transfer e a b, by rw [transfer_product_coordinates]; rfl, (T.forall_combined_family_iff (|·| ≤ (X : ℤ))).2 ⟨mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩⟩
  have z0 : ∀ n, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (0 : complex_coordinate_condition n ℤ) = 0 := fun _ => funext fun _ => Int.cast_zero
  have shifted_commutator_sandwich_eq_zero : (a, 0) ∈ W := algebraic_independent_of_adjoin_eq_top (W := W.comap (LinearMap.inl ℚ _ _)) h (fun a p r => by
    have := k a 0 p r (by simp)
    rw [z0] at this
    exact this) ((m _ _).1 u)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : (0, b) ∈ W := (Submodule.span_le (p := W.comap (LinearMap.inr ℚ _ _))).2 (by
    rintro _ ⟨i, rfl⟩
    have := k 0 (Pi.single i 1) (by simp [z0]) (by simp) (fun j => by rw [Pi.single_apply]; split_ifs <;> simp [o])
    rw [z0, show prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single i 1) = Pi.single i 1 from funext fun j => by simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Pi.single_apply]] at this
    simpa using this) ((Pi.basisFun ℚ _).mem_span b)
  have := add_mem shifted_commutator_sandwich_eq_zero ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  simp only [Prod.mk_add_mk, add_zero, zero_add] at this
  exact this

theorem compatible_lie_subspaces_comparison (x : LieHeightHypotheses) (cont_diff_at_smul_fderiv_apply : PolynomialMethods.PolynomialGrowth.finite_matrix_condition_2) (g : GradedFractionGenerators F) (re : PolynomialMethods.valuation_reduction_principle F) {E : IsHypersurfacePresentation} (s : HeightGrowthBounds E R) {U V : RootCorootAxioms E.n} {y} (n : E.lie_subspace_compatible U y)
    (n' : E.lie_subspace_compatible V y) {N N' : ℕ} (d : E.subalgebra_compatibility U N) (d' : E.subalgebra_compatibility V N') (l : N ≤ F^[5] R) (l' : N' ≤ F^[5] R) :
    ∃ m ≤ F^[7 + 1] R, E.subalgebra_compatibility (U ⊓ V) m := by
  obtain ⟨γ, hγ, r⟩ := (re E R s).1 y n.1
  have weighted_projectors_mul_inverse := (((x.lv E 3).1 γ).1 hγ).1
  have b : ContainsSpecialLinear_1 (F^[5] R) := le_trans s.1 (iterate_le_iterate_of_le_1 g (Nat.zero_le 5) R)
  have k : ∀ U N, E.lie_subspace_compatible U y → E.subalgebra_compatibility U N → N ≤ F^[5] R → fib_100.finite_index_span_condition (U.map (inv_height_bound_iff_mul_mem γ).mulVecLin) (F^[6] R) := fun U N n d l => by
    have n' := (local_approximation_bound.trdeg_of_independent_coordinate_polynomials x.lv x.lie_compatible_arithmetic_action weighted_projectors_mul_inverse n).1
    obtain ⟨v, wed_100⟩ := ((x.count_le_succ_height_mul_pi E _ _ n').2.1 N).1 (local_approximation_bound.matrix_condition_map weighted_projectors_mul_inverse d)
    have v0 : F (F R) * N ^ 2 ≤ F^[6] R := AnalyticFamily.optional_place_transition g s.1 (j := 5) (PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter b (PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound (iterate_le_iterate_of_le_1 g (m := 2) (by decide) R))
      (PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic (j := 0) b l (PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations b (by decide))))
    exact fib_100.InvariantSubmodule.pow_le_restrict_scalars wed_100 n' fun i => Submodule.subset_span ⟨(wed_100.2 _).1, _, rfl, fun j => by
      rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
      exact ((re E _ (AnalyticFamily.height_growth_bounds_mono_1 s (lt_growth_function g R).le)).2.1 _ _ N v r n' wed_100 j i).trans (by exact_mod_cast v0)⟩
  have s1 := ((AnalyticFamily.exists_bounded_lie_data_of_finite_index cont_diff_at_smul_fderiv_apply g s (j := 6) (by decide) (k U N n d l)).2 _ (k V N' n' d' l')).1
  obtain ⟨m, m1, dot_product_singleton_words⟩ := (AnalyticFamily.exists_bounded_lie_data_of_finite_index cont_diff_at_smul_fderiv_apply g s (j := 7) (by decide) s1).1 _ (lie_subspace_compatible_inf (local_approximation_bound.trdeg_of_independent_coordinate_polynomials x.lv x.lie_compatible_arithmetic_action weighted_projectors_mul_inverse n).1 (local_approximation_bound.trdeg_of_independent_coordinate_polynomials x.lv x.lie_compatible_arithmetic_action weighted_projectors_mul_inverse n').1)
  refine ⟨m, m1, ?_⟩
  have := local_approximation_bound.matrix_condition_map (((x.lv E 3).1 _).1 (inv_mem hγ)).1 dot_product_singleton_words
  rwa [← Submodule.map_inf _ (inj γ), m768693] at this

theorem dyadic_bound_of_embedding_weights (a : EmbeddingWeightHypotheses) (tr : hypersurface_action_compatibility) {γ} (i : is_admissible_matrix.laurent_series_compatible γ) {x : B.P r} (m : x ∈ B.X r) {𝔩 h_arg_6425} (n : is_admissible_matrix.lie_subspace_compatible 𝔩 x.1) (c : RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension γ.1) 𝔩 h_arg_6425) :
    is_admissible_matrix.dyadic_quadratic_valuation_bound (h_arg_6425 ⊓ o153732 g r) (SiegelGeometry.arithmeticAction_1 γ.1 x.1) = is_admissible_matrix.dyadic_quadratic_valuation_bound (𝔩 ⊓ o153732 g r) x.1 := by
  obtain ⟨η, -, -, -, h⟩ := (tr g r B).1 γ i 1 (one_mem _)
  obtain ⟨l', c', e, -, h⟩ := h (𝔩, ⊥)
  obtain ⟨n', -, -, h, -⟩ := h x ⟨n, bot_lie_subspace_properties (image_mem_iff_of_transform m)⟩
  obtain rfl : h_arg_6425 = l'.1 := LieSubalgebra.ext _ _ fun A => (is_admissible_matrix.rational_and_local_matrix_data_symm γ c A).trans (is_admissible_matrix.rational_and_local_matrix_data_symm γ c' A).symm
  have e : l'.2 = ⊥ := e.trans (Submodule.map_bot _)
  rw [twice_valuation_bound_eq_lift_add_finrank a n'.1.2.1, twice_valuation_bound_eq_lift_add_finrank a (l := (𝔩, ⊥)) n.2.1] at h
  simp only [affine_lie_morphism_of_torsion_fixed, e, bot_inf_eq, quadratic_valuation_bot, add_zero] at h
  exact h

theorem kernel_factorization_mem_residue_set (a : EmbeddingWeightHypotheses) (d : form_zero_locus_characterization) {l : B.L r} {x} (h : SmallRangeSequence l x) : B.image_kernel_factorizations x ∈ derivation_residue_set (affine_lie_morphism_of_torsion_fixed l) := by
  refine derivation_residue_inf.ge ⟨h.2.2.2, mem_pullback_iff_comp.2 ?_⟩
  have s : is_admissible_matrix.galois_equivariant_correspondence_growth.OrthogonalMatrixSplitting (⊥ : is_admissible_matrix.Sub r) := fun S u => by rw [(Submodule.mem_bot _).1 u]; exact isSymm_zero
  have k : is_admissible_matrix.witt_lie_lift ⊥ x.1 ≤ l.1 := sup_le (((a.l.module_condition_1 g r).2.2 _ h.1.1).2.1 _ h.1.2.2) (LieSubalgebra.lieSpan_le.2 (by
    rintro _ ⟨S, u, rfl⟩
    rw [(Submodule.mem_bot _).1 u]
    simp))
  rw [lie_filtration_coordinate]
  exact derivation_residue_set_le_iff.2 ((orthogonal_splitting_projection_mem a d s h.1.1).ge.trans (matrix_subspace_mono_1 k)) (small_range_sequence_of_det (indexed_comap_inf_mem h.1.1)).2.2

theorem exists_siegel_step_lift (a : EmbeddingWeightHypotheses) (y : LieHeightHypotheses) (d : form_zero_locus_characterization) (tr : hypersurface_action_compatibility) (cont_diff_at_smul_fderiv_apply : PolynomialMethods.PolynomialGrowth.finite_matrix_condition_2) : finite_matrix_action_condition_1 := fun F transfer_invariant_valuation_predicate re g r B R l x s admissible_polynomial_family_estimate ad sz => by
  obtain ⟨⟨γ₀, i₀, sp⟩, N, exists_symplectic_action_with_shift, N2⟩ := sz
  have n : lie_subspace_compatible l x := ⟨ad.1.exists_spanning_field_generators a.l, lie_compatible_of_small_range ad.2⟩
  have m : x ∈ B.X r := mem_of_image_kernel ad.1.1 ad.2.1
  obtain ⟨h_loc_230, weighted_projectors_mul_inverse, -, t1, t2⟩ := (tr g r B).1 γ₀ i₀ 1 (one_mem _)
  obtain ⟨l', c, e, -, t2⟩ := t2 l
  obtain ⟨n', add_lt_of_lt_1, w', md', -⟩ := t2 x n
  have h_mem_2441 : finite_scale_index.real_matrix_condition B.E.L B.E.y₀ h_loc_230⁻¹ :=
    (((y.lv B.E 1).1 _).1 (inv_mem (((y.lv B.E 1).1 _).2 ⟨weighted_projectors_mul_inverse, fun i j => by simp⟩))).1
  obtain ⟨f1, f2, -⟩ := exists_kernel_factorization_preimage a d n'
  have fx : ∀ z ∈ B.X r, arithmeticAction_1 h_loc_230⁻¹ (B.image_kernel_factorizations (aeval_preserves_congruence γ₀ 1 z)) = B.image_kernel_factorizations z := fun z u => by rw [(t1 z u).2, AnalyticFamily.definable_formula_forall_of_reindex]
  obtain ⟨u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := local_approximation_bound.trdeg_of_independent_coordinate_polynomials y.lv y.lie_compatible_arithmetic_action h_mem_2441 f1
  have u4 := local_approximation_bound.mem_residue_set_map (γ := h_loc_230⁻¹) (kernel_factorization_mem_residue_set a d (add_lt_of_lt_1 ad))
  rw [fx x m] at u1 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero u4
  have ul : (affine_lie_morphism_of_torsion_fixed l').map (inv_height_bound_iff_mul_mem h_loc_230⁻¹).mulVecLin ≤ l.2 := (Submodule.map_mono (inf_le_left.trans e.le)).trans (m768693 h_loc_230 _).le
  have matrix_transform_bound_mono_1 := s.2.2.1
  have integral_field_realization_norm_of_coords := (finite_witnesses_inl B.prod_map_permuted_ratio).exists_spanning_field_generators n'.2.1 (V := det_rename_update_eq_update_row B l'.1) (by rw [lie_filtration_coordinate]; exact (lie_compatibility_and_bound_decomposition a d n'.1).1)
  obtain ⟨N', FreeGradedGenerators, M2⟩ := (AnalyticFamily.exists_bounded_lie_data_of_finite_index cont_diff_at_smul_fderiv_apply transfer_invariant_valuation_predicate matrix_transform_bound_mono_1 le_rfl (finite_index_bound_restrict_left B.e (le_trans (by decide) (le_trans matrix_transform_bound_mono_1.1 (iterate_le_iterate_of_le_1 transfer_invariant_valuation_predicate (Nat.zero_le 4) R)))
    (mono (reduction_of_bounded_integral_representatives a s (Nat.le_of_add_right_le admissible_polynomial_family_estimate) n'.1.2.1 (exists_bounded_integral_transform γ₀ c sp)) ((transfer_invariant_valuation_predicate.le R).trans (iterate_le_iterate_of_le_1 transfer_invariant_valuation_predicate (m := 1) (by decide) R))))).1 _ integral_field_realization_norm_of_coords
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := compatible_lie_subspaces_comparison y cont_diff_at_smul_fderiv_apply transfer_invariant_valuation_predicate re matrix_transform_bound_mono_1 n'.2 integral_field_realization_norm_of_coords (e ▸ local_approximation_bound.matrix_condition_map weighted_projectors_mul_inverse N2) M2 (exists_symplectic_action_with_shift.trans (iterate_le_iterate_of_le_1 transfer_invariant_valuation_predicate (Nat.zero_le 5) R)) FreeGradedGenerators
  refine ⟨(affine_lie_morphism_of_torsion_fixed l').map (inv_height_bound_iff_mul_mem h_loc_230⁻¹).mulVecLin, ⟨ad.1, u1.1, u1.2.1, u4⟩, Set.ext fun z => ⟨fun h => ⟨h.1, auxiliary_set_mono ul h.2⟩, fun h => ⟨h.1,
    mem_subfield_of_algebraic_sequence.le ⟨_, f2 _ (w'.le ⟨z, h, rfl⟩), fx z (mem_of_image_kernel h.1.1 h.2.1)⟩⟩⟩,
    ⟨k, shifted_commutator_sandwich_eq_zero.trans (iterate_le_iterate_of_le_1 transfer_invariant_valuation_predicate (n := 99) (by decide) R), local_approximation_bound.matrix_condition_map h_mem_2441 mul_106⟩, fun γ i η o z finite_type_countable_fibre_relations map_zeta_ratio_inv_action determinant_product_equations_of_fintype => ?_⟩
  obtain ⟨𝔩, c₁⟩ := is_admissible_matrix.exists_rational_local_matrix_data a.G γ l.1
  obtain ⟨p1, -, p2, -⟩ := (is_admissible_matrix.transfer_lie_bounds a.G a.l i c₁).2.2 x.1 m.1
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := local_approximation_bound.trdeg_of_independent_coordinate_polynomials y.lv y.lie_compatible_arithmetic_action (((y.lv B.E 3).1 η).1 o).1 u1
  rw [p2] at map_zeta_ratio_inv_action ⊢
  rw [definable_formula_exists_arrays] at determinant_product_equations_of_fintype ⊢
  obtain ⟨r1, r2, -⟩ := (a.l.analytic_continuity_2 g r _ _ (p1 n.1)).2.1 _ map_zeta_ratio_inv_action
  obtain ⟨add_le_mul_add_div, mul_pow_add_sq_le⟩ := (y.polynomial_continuity_2 _ _ _ bracket_quadratic_form_le).1 _ determinant_product_equations_of_fintype
  refine ⟨(𝔩, _), ⟨r1, add_le_mul_add_div⟩, ?_, Set.ext fun w => ?_⟩
  · rw [twice_valuation_bound_eq_lift_add_finrank a (l := (𝔩, _)) r1.2.1, ← md', twice_valuation_bound_eq_lift_add_finrank a n'.1.2.1]
    exact add_le_add ((valuation_bound_eq_of_restriction a (p1 n.1) map_zeta_ratio_inv_action).trans ((dyadic_bound_of_embedding_weights a tr i m n.1 c₁).trans (dyadic_bound_of_embedding_weights a tr i₀ m n.1 c).symm)).le
      ((dyadic_bound_mono inf_le_left).trans (mul_pow_add_sq_le.trans (eva_104.trans triple_sub_one_mul_eq_zero)).le)
  · have polynomial_comparison := local_approximation_bound.chart_fiber_eq (D := B.E) determinant_product_equations_of_fintype.2
    exact ⟨fun h => ⟨mem_of_image_kernel h.1.1 h.2.1, r2.le h.1, polynomial_comparison.le h.2⟩, fun h => ⟨r2.ge h.2.1, polynomial_comparison.ge h.2.2⟩⟩
end ArithmeticAlgebra.H.CoordinateSubmodule

import P.MatrixReductionOfHeightBounds_M90645
import P.LieCompatibleIffLeNormalizer_M76348
import P.AnalyticPolynomialTheorem_M71951
import P.IsUnitOfMatrixBaseChange_M95031

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.Top.PolynomialMatrix_9
open Matrix finite_scale_index.L finite_scale_index.IsHypersurfacePresentation finite_scale_index.BoundedIntegralSolution finite_scale_index.fib_100 finite_scale_index.fib_100.bounded_integral_flat_relation
open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat)
attribute [local irreducible] PolynomialMethods.A PolynomialMatrix_4.E
theorem arithmetic_linear_relation_bound {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (lv : F.CanonicalHeights_1) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) {E : IsHypersurfacePresentation} (z : PolynomialMethods.NumberFieldPolynomials_5.PolynomialExpressionBound E valuation_filtration_piece) {q : ℕ} (_ : q ≤ valuation_filtration_piece) (pow_100 : PolynomialMethods.ArithmeticLinearRelations.matrix_action_reconstruction_condition E q) {N₀ : ℕ}
    (_ : N₀ ≤ PolynomialMethods.A 80 valuation_filtration_piece) : ∀ y (A B G H : RootCorootAxioms E.n) X,
    (∀ U ∈ [A, B, G, H], E.lie_subspace_compatible U y ∧ ∃ N ≤ X + N₀, E.subalgebra_compatibility U N) → E.lie_subspace_compatible ((A ⊔ B ⊔ G) ⊓ H) y →
      ∃ N ≤ (X + 2) ^ PolynomialMethods.A 95 valuation_filtration_piece, E.subalgebra_compatibility ((A ⊔ B ⊔ G) ⊓ H) N := by
  obtain ⟨c, PP, ⟨hc, R⟩, -, h1⟩ := pow_100
  obtain ⟨a, _, ha⟩ := finite_matrix_growth_bound E valuation_filtration_piece definable_vector_combination z
  have hk : ∀ X, ((q * (X + N₀) ^ 2 + 2) ^ a + 2) ^ a ≤ (X + 2) ^ PolynomialMethods.A 95 valuation_filtration_piece := fun X => by repeat' first | exact PolynomialMethods.PolynomialGrowth.le_add_two_pow definable_vector_combination | exact PolynomialMethods.PolynomialGrowth.intermediate_field_of_polynomial_hypotheses (PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_›) | exact PolynomialMethods.PolynomialGrowth.intermediate_field_of_polynomial_hypotheses (PolynomialMethods.NumberFieldPolynomials_5.up ‹_›) | exact PolynomialMethods.PolynomialGrowth.intermediate_field_of_polynomial_hypotheses (PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide)) | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.PolynomialGrowth.skew_adjoint_of_hermitian_contraction definable_vector_combination | apply PolynomialMethods.PolynomialGrowth.map_mod_principal definable_vector_combination | apply PolynomialMethods.PolynomialGrowth.matrix_condition_quadratic_update definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination
  intro y A B G H X h o
  obtain ⟨γ, hγ, P, hP, r⟩ := R y o.1
  have g := (((lv E 3).1 γ).1 hγ).1
  have s : ∀ U ∈ [A, B, G, H], finite_index_span_condition (U.map (inv_height_bound_iff_mul_mem γ).mulVecLin) (q * (X + N₀) ^ 2) := fun U m => by
    obtain ⟨o, N, b, d⟩ := h U m
    exact mono (InvariantSubmodule.exists_bounded_metric_data (h1 P hP).1 _ _ N r (local_approximation_bound.trdeg_of_independent_coordinate_polynomials lv lie_compatible_arithmetic_action g o).1 (local_approximation_bound.matrix_condition_map g d)).1 (by gcongr)
  have exists_uniform_adjoint_residual_bound : ∀ x, (inv_height_bound_iff_mul_mem γ⁻¹).mulVecLin ((inv_height_bound_iff_mul_mem γ).mulVecLin x) = x := fun x =>
    (mulVec_mulVec x _ _).trans ((congrArg (· *ᵥ x) (lift_mul_inv_and_inv_mul (R := ℚ) γ).2).trans (one_mulVec x))
  have s' := ((ha _ _ (ana_100 (ana_100 (s A (by simp)) (s B (by simp))) (s G (by simp)))).2 _ (s H (by simp))).1
  rw [← Submodule.map_sup, ← Submodule.map_sup, ← Submodule.map_inf _ (Function.LeftInverse.injective exists_uniform_adjoint_residual_bound)] at s'
  obtain ⟨N, nb, exi_145⟩ := (ha _ _ s').1 _ (local_approximation_bound.trdeg_of_independent_coordinate_polynomials lv lie_compatible_arithmetic_action g o).1
  have := local_approximation_bound.matrix_condition_map (((lv E 3).1 γ⁻¹).1 (inv_mem hγ)).1 exi_145
  rw [← Submodule.map_comp, show (inv_height_bound_iff_mul_mem γ⁻¹).mulVecLin ∘ₗ (inv_height_bound_iff_mul_mem γ).mulVecLin = LinearMap.id from LinearMap.ext exists_uniform_adjoint_residual_bound,
    Submodule.map_id] at this
  exact ⟨N, nb.trans (hk _), this⟩
theorem finite_index_span_top {n : ℕ} : finite_index_span_condition (⊤ : RootCorootAxioms n) 1 := fun x _ => by
  rw [pi_eq_sum_univ' x]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨trivial, Pi.single i 1, funext fun j => ?_, fun j => ?_⟩) <;>
    simp only [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Pi.single_apply] <;> split_ifs <;> simp
theorem abs_combined_coordinate_le {n n' : ℕ} {a : complex_coordinate_condition n ℤ} {a' : complex_coordinate_condition n' ℤ} {Y : ℤ} (h : ∀ i, |a i| ≤ Y) (h' : ∀ i, |a' i| ≤ Y) (i) : |bound_succ_of_transfer a a' i| ≤ Y := by
  obtain ⟨i | i, rfl⟩ := (eval_product_coeff_relation n n').surjective i <;> rw [transfer_eval_product_index]
  exacts [h i, h' i]
theorem finite_span_of_bounded_images {n X Y : ℕ} {D D' : IsHypersurfacePresentation} {U : RootCorootAxioms n} (f : complex_coordinate_condition n ℚ →ₗ[ℚ] complex_coordinate_condition D.n ℚ × complex_coordinate_condition D'.n ℚ) (h : finite_index_span_condition U X) (k : ∀ a : complex_coordinate_condition n ℤ, (∀ i, |a i| ≤ X) →
    ∃ (d : ℚ) (b : complex_coordinate_condition D.n ℤ) (b' : complex_coordinate_condition D'.n ℤ), d ≠ 0 ∧ d • f (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) = (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b') ∧ (∀ i, |b i| ≤ Y) ∧ ∀ i, |b' i| ≤ Y) :
    finite_index_span_condition (weighted_derivative_sequence (U.map f)) Y := by
  refine Submodule.map_le_iff_le_comap.2 (Submodule.map_le_iff_le_comap.2 (algebraic_independent_of_adjoin_eq_top h fun a u l => ?_))
  obtain ⟨d, b, b', d0, e, v, v'⟩ := k a l
  rw [Submodule.mem_comap, ← Submodule.smul_mem_iff _ d0, e]
  exact Submodule.subset_span ⟨⟨_, e ▸ Submodule.smul_mem _ d (Submodule.mem_map_of_mem u), rfl⟩, bound_succ_of_transfer b b', (transfer_product_coordinates b b').symm, abs_combined_coordinate_le v v'⟩
theorem eq_zero_of_ad_annihilated {n : ℕ} : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (0 : complex_coordinate_condition n ℤ) = 0 := funext fun _ => Int.cast_zero
theorem prime_power_modulus_comparison {R : ℕ} {D D' : IsHypersurfacePresentation} (s : PolynomialMethods.HeightGrowthBounds D R) {α : Matrix (Fin D'.n) (Fin D.n) ℚ} (q : PolynomialMethods.IteratedIdealBounds R α) {T : RootCorootAxioms D'.n} (t : finite_index_span_condition T (PolynomialMethods.A 9 R)) :
    finite_index_span_condition (weighted_derivative_sequence α.mulVecLin.graph) (PolynomialMethods.A 40 R) ∧ finite_index_span_condition (weighted_derivative_sequence ((⊥ : RootCorootAxioms D.n).prod T)) (PolynomialMethods.A 40 R) ∧
      finite_index_span_condition (weighted_derivative_sequence ((D.exists_common_valuation_denominator (LinearMap.ker α.mulVecLin)).prod (⊥ : RootCorootAxioms D'.n))) (PolynomialMethods.A 40 R) := by
  have definable_vector_combination := s.1
  choose β evr_100 blm_100 using fun i j => PolynomialMethods.PolynomialGrowth.exists_common_denominator (q i j)
  have pair_eq_code_of_equality : (R.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 R.factorial_ne_zero
  have e : ∀ (x : complex_coordinate_condition D.n ℚ) i, x ⬝ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (β i) = R.factorial * (α *ᵥ x) i := fun x i => by
    simp only [mulVec, dotProduct, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, evr_100, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨a, _, ha⟩ := finite_matrix_growth_bound D R definable_vector_combination (PolynomialMethods.PolynomialGrowth.polynomial_expression_estimate s)
  obtain ⟨c, _, hc⟩ := centralizer_mem_span definable_vector_combination s.2.1.1
  have := s.2.1.1
  have : R ≤ R := le_rfl
  rw [LinearMap.graph_eq_range_prod, LinearMap.range_eq_map, ← Submodule.map_inr, ← Submodule.map_inl]
  refine ⟨finite_span_of_bounded_images _ finite_index_span_top fun x l => ⟨_, (R.factorial : ℤ) • x, fun i => x ⬝ᵥ β i, pair_eq_code_of_equality, ?_, fun i => ?_, fun i =>
    (norm_sq_mul_pow_le_sum_of_squares l (blm_100 i)).trans (Int.ofNat_le.2 (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination))⟩, finite_span_of_bounded_images _ t fun x l => ⟨1, 0, x, one_ne_zero, by rw [one_smul, eq_zero_of_ad_annihilated]; rfl,
      by simp, fun i => (l i).trans (Int.ofNat_le.2 (PolynomialMethods.NumberFieldPolynomials_5.up le_rfl))⟩, finite_span_of_bounded_images _ ((ha _ _ (hc _ _ ⟨Set.range β, Set.forall_mem_range.2 blm_100,
        fun x => ?_⟩)).2 ⊥ (show (⊥ : RootCorootAxioms D.n) ≤ _ from bot_le)).2 fun x l => ⟨1, x, 0, one_ne_zero, by rw [one_smul, eq_zero_of_ad_annihilated]; rfl,
          fun i => (l i).trans (Int.ofNat_le.2 (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination)), by simp⟩⟩
  · exact Prod.ext (funext fun i => by simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]) (funext fun i => (e (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x) i).symm.trans (by simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, dotProduct]))
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (l i)).trans (Int.ofNat_le.2 (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination))
  · simp only [Set.forall_mem_range, e, mul_eq_zero, pair_eq_code_of_equality, false_or, LinearMap.mem_ker, mulVecLin_apply, funext_iff, Pi.zero_apply]
theorem matrix_growth_of_finite_data (lv : F.CanonicalHeights_1) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (associated_subspace_eq_span_orbit : PolynomialMethods.PolynomialGrowth.finite_index_condition) (pd : PolynomialMethods.PolynomialGrowth.matrix_ring_condition) : PolynomialMethods.PolynomialGrowth.finite_matrix_generation_condition := fun D D' α z R s s' sα sz affine_lie_morphism_of_torsion_fixed pow_100 => by
  have h_loc_15320 := associated_subspace_eq_span_orbit D' R z s.1 s'.2.1.1 sz affine_lie_morphism_of_torsion_fixed.exists_common_valuation_denominator.2
  have exists_integral_commutator_expansion : ∀ x v, α *ᵥ ad D.L ℚ x *ᵥ v = ad D'.L ℚ (α *ᵥ x) *ᵥ α *ᵥ v := fun x v => by
    rw [mulVec_mulVec, affine_lie_morphism_of_torsion_fixed.lie, mulVec_mulVec]
  have complex_phase_1 : ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ z ∈ D'.subobject_of_weighted_submodule z := mem_real_span_of_rational_duals.1 (mem_residue_set_sinf.2 fun _ => And.right)
  have norm_bound_operator_action : ∀ t ∈ D'.subobject_of_weighted_submodule z, ∀ t' ∈ D'.subobject_of_weighted_submodule z, ad D'.L ℚ t *ᵥ t' = 0 := fun t a t' b =>
    affine_lie_morphism_of_torsion_fixed.exists_common_valuation_denominator.2.le (Submodule.subset_span ⟨t, a, t', b, rfl⟩)
  have l : D'.subobject_of_weighted_submodule z ≤ D'.exists_common_valuation_denominator (LinearMap.range α.mulVecLin) := sInf_le ⟨common_denominator_subobject, mem_residue_of_adjoint_vanishing (by
    rintro _ ⟨x, rfl⟩
    rw [mulVecLin_apply, ← lifted_matrix_mul_vec, mulVec_mulVec, affine_lie_morphism_of_torsion_fixed.exists_common_valuation_denominator.1, zero_mulVec])⟩
  have cm : ∀ x, ∀ t ∈ D'.subobject_of_weighted_submodule z, ad D'.L ℚ (α *ᵥ x) *ᵥ t = 0 := fun x t a => mem_matrix_centralizer_iff.1 (l a) _ ⟨x, rfl⟩
  generalize D'.subobject_of_weighted_submodule z = T at complex_phase_1 norm_bound_operator_action cm h_loc_15320
  have blm_100 : ∀ x x', ∀ t ∈ T, ∀ t' ∈ T, ad D'.L ℚ (α *ᵥ x + t) *ᵥ (α *ᵥ x' + t') = α *ᵥ ad D.L ℚ x *ᵥ x' := fun x x' t a t' b => by
    rw [ad_add_3, add_mulVec, mulVec_add, mulVec_add, cm x t' b, norm_bound_operator_action t a t' b, ad_mul_vec_eq_neg_swap t, cm x' t a, exists_integral_commutator_expansion, neg_zero, add_zero,
      add_zero, add_zero]
  have normalized_coordinate_ratio : ∀ (φ : ℝ →ₗ[ℚ] ℚ) y, φ ∘ (exists_positive_trace_ratio α *ᵥ y + z) = α *ᵥ (φ ∘ y) + φ ∘ z := fun φ y => by
    rw [← linear_map_comp_rat_mul_vec]; exact funext fun _ => φ.map_add _ _
  let K := LinearMap.ker α.mulVecLin
  have h_loc_19056 : ∀ y ∈ D.X, D.SmallRangeSequence (D.exists_common_valuation_denominator K) y := fun y h => ⟨h, common_denominator_subobject, mem_residue_of_adjoint_vanishing fun x hx => affine_lie_morphism_of_torsion_fixed.ker x hx y h⟩
  have no : ∀ y ∈ D.X, (map_polynomial_coefficients_2 D D').lie_subspace_compatible (weighted_derivative_sequence α.mulVecLin.graph) (bound_succ_of_transfer y (exists_positive_trace_ratio α *ᵥ y + z)) ∧
      (map_polynomial_coefficients_2 D D').lie_subspace_compatible (weighted_derivative_sequence ((⊥ : RootCorootAxioms D.n).prod T)) (bound_succ_of_transfer y (exists_positive_trace_ratio α *ᵥ y + z)) ∧
      (map_polynomial_coefficients_2 D D').lie_subspace_compatible (weighted_derivative_sequence ((D.exists_common_valuation_denominator K).prod (⊥ : RootCorootAxioms D'.n))) (bound_succ_of_transfer y (exists_positive_trace_ratio α *ᵥ y + z)) := fun y h => by
    have h' := affine_lie_morphism_of_torsion_fixed.mem y h
    refine ⟨lie_subspace_compatible_of_invariant h h' (fun p a q b => ?_) fun q b φ => ?_, lie_compatible_prod (local_approximation_bound.bot_lie_subspace_properties h) (lie_compatible_iff_le_normalizer.2 ⟨h', fun t a t' b => ?_,
      fun t a φ => ?_⟩), lie_compatible_prod (lie_compatible_of_small_range (h_loc_19056 y h)) (local_approximation_bound.bot_lie_subspace_properties h')⟩
    · rw [LinearMap.mem_graph_iff] at a b ⊢
      rw [a, b]; exact (exists_integral_commutator_expansion _ _).symm
    · rw [LinearMap.mem_graph_iff] at b ⊢
      rw [b, normalized_coordinate_ratio]; simpa only [add_zero, mulVecLin_apply] using blm_100 (φ ∘ y) q.1 _ (complex_phase_1 φ) 0 T.zero_mem
    · rw [norm_bound_operator_action t a t' b]; exact zero_mem _
    · rw [normalized_coordinate_ratio, ad_add_3, add_mulVec, cm _ t a, norm_bound_operator_action _ (complex_phase_1 φ) t a, add_zero]; exact zero_mem _
  obtain ⟨n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := no _ (mem_connectedComponentIn D.mem)
  have sp := pd D D' R s s'
  have definable_vector_combination := sp.1
  obtain ⟨a, _, ha⟩ := finite_matrix_growth_bound _ _ definable_vector_combination (PolynomialMethods.PolynomialGrowth.polynomial_expression_estimate sp)
  obtain ⟨t1, t2, matrix_submodule_bound_combined⟩ := prime_power_modulus_comparison s sα h_loc_15320
  have : PolynomialMethods.A 40 R ≤ PolynomialMethods.A 39 (PolynomialMethods.A 1 R) := (PolynomialMethods.NumberFieldPolynomials_5.iterate_bound_add (j := 39) (k := 1)).ge
  have u : (PolynomialMethods.A 40 R + 2) ^ a ≤ PolynomialMethods.A 50 (PolynomialMethods.A 1 R) := by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination
  obtain ⟨exists_symplectic_action_with_shift, evr_100, d1⟩ := (ha _ _ t1).1 _ n1
  obtain ⟨N2, h_loc_12487, d2⟩ := (ha _ _ t2).1 _ power_growth_estimate_of_le_pow
  obtain ⟨integral_block_form, def_100, d3⟩ := (ha _ _ matrix_submodule_bound_combined).1 _ polynomial_bound_by_sixth_power
  have hk := arithmetic_linear_relation_bound definable_vector_combination lv lie_compatible_arithmetic_action (PolynomialMethods.PolynomialGrowth.polynomial_expression_estimate sp) (PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl) pow_100 (PolynomialMethods.NumberFieldPolynomials_5.up (PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination (PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination (evr_100.trans u) (h_loc_12487.trans u)) (PolynomialMethods.NumberFieldPolynomials_5.up (def_100.trans u))))
  clear evr_100 h_loc_12487 def_100 u ha
  refine ⟨_, (PolynomialMethods.NumberFieldPolynomials_5.iterate_bound_add (j := 95) (k := 1)).le.trans (PolynomialMethods.NumberFieldPolynomials_5.level_bound_mono (by decide)), fun y h N' ⟨V, a1, a2, d⟩ => ?_⟩
  obtain ⟨n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := no y h
  let U := D.exists_common_valuation_denominator K ⊓ (V ⊔ T).comap α.mulVecLin
  have key : ∀ x ∈ U, ∀ x' ∈ U, ∃ u ∈ V, ∃ u' ∈ V, ad D'.L ℚ u *ᵥ u' = α *ᵥ ad D.L ℚ x *ᵥ x' := fun x hx x' hx' => by
    obtain ⟨u, a, t, b, e⟩ := Submodule.mem_sup.1 hx.2
    obtain ⟨u', a', t', b', e'⟩ := Submodule.mem_sup.1 hx'.2
    exact ⟨u, a, u', a', by
      rw [eq_add_neg_of_add_eq e, eq_add_neg_of_add_eq e']; exact blm_100 x x' _ (neg_mem b) _ (neg_mem b')⟩
  have h_loc_2993 : D.SmallRangeSequence U y := ⟨h, fun x hx x' hx' => ⟨common_denominator_subobject x hx.1 x' hx'.1, by
      obtain ⟨u, a, u', a', e⟩ := key x hx x' hx'
      exact Submodule.mem_sup_left (show α *ᵥ _ ∈ V from e ▸ a1.2.1 u a u' a')⟩,
    mem_real_span_of_rational_duals.2 fun φ => ⟨mem_real_span_of_rational_duals.1 (h_loc_19056 y h).2.2 φ, show α *ᵥ _ ∈ V ⊔ T from eq_sub_of_add_eq (normalized_coordinate_ratio φ y).symm ▸
      sub_mem (Submodule.mem_sup_left (mem_real_span_of_rational_duals.1 a1.2.2 φ)) (Submodule.mem_sup_right (complex_phase_1 φ))⟩⟩
  have e : (weighted_derivative_sequence α.mulVecLin.graph ⊔ weighted_derivative_sequence ((⊥ : RootCorootAxioms D.n).prod V) ⊔ weighted_derivative_sequence ((⊥ : RootCorootAxioms D.n).prod T)) ⊓ weighted_derivative_sequence ((D.exists_common_valuation_denominator K).prod ⊥) =
      weighted_derivative_sequence (U.prod ⊥) := by
    rw [weighted_derivative_sup, weighted_derivative_sup, weighted_sequence_inf]
    refine congrArg weighted_derivative_sequence (Submodule.ext fun p => ⟨fun ⟨a, b⟩ => ⟨⟨b.1, ?_⟩, b.2⟩, fun ⟨a, b⟩ => ⟨?_, a.1, b⟩⟩)
    · obtain ⟨_, a', t, ht, rfl⟩ := Submodule.mem_sup.1 a
      obtain ⟨g, hg, u, hu, rfl⟩ := Submodule.mem_sup.1 a'
      have : α.mulVecLin (g.1 + u.1 + t.1) = -(u.2 + t.2) := by
        rw [show u.1 = 0 from hu.1, show t.1 = 0 from ht.1, add_zero, add_zero, ← (LinearMap.mem_graph_iff _ _).1 hg,
          eq_neg_iff_add_eq_zero, ← add_assoc]
        exact b.2
      exact show α.mulVecLin (g.1 + u.1 + t.1) ∈ V ⊔ T from this ▸ neg_mem (Submodule.add_mem_sup hu.2 ht.2)
    · obtain ⟨u, hu, t, ht, e⟩ := Submodule.mem_sup.1 a.2
      have : p = (p.1, u + t) + (0, -u) + (0, -t) := Prod.ext (by simp) ((show p.2 = 0 from b).trans (by simp))
      exact this ▸ Submodule.add_mem_sup (Submodule.add_mem_sup ((LinearMap.mem_graph_iff _ _).2 e) ⟨rfl, neg_mem hu⟩)
        ⟨rfl, neg_mem ht⟩
  have o := lie_compatible_prod (lie_compatible_of_small_range h_loc_2993) (local_approximation_bound.bot_lie_subspace_properties a1.1)
  rw [← e] at o
  obtain ⟨N, nb, exi_145⟩ := hk _ _ _ _ _ N' (List.forall_mem_cons.2 ⟨⟨n1, exists_symplectic_action_with_shift, by omega, d1⟩, List.forall_mem_cons.2
    ⟨⟨lie_compatible_prod (local_approximation_bound.bot_lie_subspace_properties h) (lie_compatible_of_small_range a1), N', by omega, den_mul_entry_dvd d⟩, List.forall_mem_cons.2 ⟨⟨power_growth_estimate_of_le_pow, N2, by omega, d2⟩,
      List.forall_mem_singleton.2 ⟨polynomial_bound_by_sixth_power, integral_block_form, by omega, d3⟩⟩⟩⟩) o
  rw [e] at exi_145
  refine ⟨N, ⟨U, h_loc_2993, fun x hx x' hx' => ?_, denominator_eq_one_of_valuation exi_145⟩, nb⟩
  obtain ⟨u, a, u', a', e⟩ := key x hx x' hx'
  have l' : D'.subobject_of_weighted_submodule (exists_positive_trace_ratio α *ᵥ y + z) ≤ (D.subobject_of_weighted_submodule y).map α.mulVecLin ⊔ T := sInf_le ⟨fun p hp q hq => by
      obtain ⟨_, ⟨m, hm, rfl⟩, t, ht, rfl⟩ := Submodule.mem_sup.1 hp
      obtain ⟨_, ⟨m', hm', rfl⟩, t', ht', rfl⟩ := Submodule.mem_sup.1 hq
      exact Submodule.mem_sup_left ⟨_, (small_range_sequence_of_det h).2.1 m hm m' hm', (blm_100 m m' t ht t' ht').symm⟩,
    mem_real_span_of_rational_duals.2 fun φ => normalized_coordinate_ratio φ y ▸ Submodule.add_mem_sup ⟨_, mem_real_span_of_rational_duals.1 (small_range_sequence_of_det h).2.2 φ, rfl⟩ (complex_phase_1 φ)⟩
  obtain ⟨_, ⟨m, hm, rfl⟩, t, ht, e'⟩ := Submodule.mem_sup.1 (l' (a2 u a u' a'))
  have c := sub_mem (common_denominator_subobject x hx.1 x' hx'.1) ((sInf_le (h_loc_19056 y h).2 : D.subobject_of_weighted_submodule y ≤ _) hm)
  have f : α *ᵥ (ad D.L ℚ x *ᵥ x' - m) = t := by rw [mulVec_sub, ← e, ← e']; exact add_sub_cancel_left _ _
  rw [show ad D.L ℚ x *ᵥ x' = m from sub_eq_zero.1 ?_]
  · exact hm
  generalize ad D.L ℚ x *ᵥ x' - m = w at c f
  refine local_approximation_bound.eq_zero_of_residue_pairings (U := ⊤) ⟨h, fun _ _ _ _ => trivial, fun _ _ => mem_derivation_residue_set_top⟩ trivial fun v _ => ?_
  rw [dot_killing_mul_vec_eq_trace_2]
  refine (isNilpotent_trace_of_isNilpotent ⟨2, ext_of_mulVec_single fun i => ?_⟩).eq_zero
  rw [pow_two, zero_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ad_mul_vec_eq_neg_swap w, neg_eq_zero]
  refine mem_matrix_centralizer_iff.1 c _ (show α *ᵥ _ = 0 from ?_)
  rw [exists_integral_commutator_expansion, ad_mul_vec_eq_neg_swap w, mulVec_neg, exists_integral_commutator_expansion, f, cm _ t ht, neg_zero, mulVec_zero]
end finite_scale_index.Top.PolynomialMatrix_9
namespace finite_scale_index.Top.MatrixPolynomial
attribute [local irreducible] PolynomialMethods.A PolynomialMatrix_4.E
theorem polynomial_growth_integrality_theorem : PolynomialMethods.PolynomialGrowth.theta_system_admissibility_criterion := fun pd absolute_value_extension_of_valuation_reduction dg F S g nm matrix_subspace_decomposition re pairing_bound_of_geometric_decay D R s => by
  obtain ⟨D', α, z, U, affine_lie_morphism_of_torsion_fixed, complexity_select_option, sα, sz, im⟩ := matrix_subspace_decomposition D R s
  obtain ⟨a, a1, ha⟩ := pairing_bound_of_geometric_decay D' U _ complexity_select_option
  have s' := complexity_select_option.2.2.choose_spec.1.1
  have l := PolynomialMethods.PolynomialGrowth.indicator_transform_le_smul g
  replace s := PolynomialMethods.PolynomialGrowth.height_growth_bounds_mono_1 s (l R)
  replace sz : PolynomialMethods.dependent_automorphy_entries ℝ (F R) z := fun j => sz j.1
  have sp := PolynomialMethods.PolynomialGrowth.height_growth_bounds_mono_1 (pd D D' _ s s') ((PolynomialMethods.NumberFieldPolynomials_5.up le_rfl).trans (g.le _))
  replace s := PolynomialMethods.PolynomialGrowth.height_growth_bounds_mono_1 s (l _)
  replace s' := PolynomialMethods.PolynomialGrowth.height_growth_bounds_mono_1 s' (l _)
  replace sz := PolynomialMethods.PolynomialGrowth.weight_condition_mono sz (l _)
  replace sα := PolynomialMethods.PolynomialGrowth.sq_le_sq_add_error sα (l _)
  have exi_119 : PolynomialMethods.Ari_100 3 (F (F R)) := ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩
  have definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 (F (F (F R))) := s.1.trans (l _)
  have hb := dg D D' _ _ α z _ definable_vector_combination (nm.nm D 3 _ s exi_119).r (nm.nm D' 3 _ s' exi_119).r (nm.nm D' 3 _ s' exi_119).ζ affine_lie_morphism_of_torsion_fixed.mem
    (nm.transfer_invariant_valuation_predicate D D' α z 3 3 _ s s' exi_119 exi_119 sα sz ⟨affine_lie_morphism_of_torsion_fixed.lie, affine_lie_morphism_of_torsion_fixed.exists_common_valuation_denominator, affine_lie_morphism_of_torsion_fixed.mem⟩)
  obtain ⟨c, _, hc⟩ := absolute_value_extension_of_valuation_reduction D D' α z _ (PolynomialMethods.PolynomialGrowth.height_growth_bounds_mono_1 s (l _)) (PolynomialMethods.PolynomialGrowth.height_growth_bounds_mono_1 s' (l _)) (PolynomialMethods.PolynomialGrowth.sq_le_sq_add_error sα (l _)) (PolynomialMethods.PolynomialGrowth.weight_condition_mono sz (l _)) affine_lie_morphism_of_torsion_fixed (re _ _ _ sp le_rfl)
  replace a1 := a1.trans (l _)
  have : PolynomialMethods.A 20 (F (F (F R))) ≤ PolynomialMethods.A 20 (F (F (F R))) := le_rfl
  have o : ((PolynomialMethods.A 20 (F (F (F R))) + 1) * a + 2) * c ≤ PolynomialMethods.mem_succ_of_bounded_iteration F R := PolynomialMethods.PolynomialGrowth.differential_elimination_bound g (i := 3) (show _ ≤ PolynomialMethods.A 120 (F (F (F R))) from by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination)
  generalize PolynomialMethods.A 20 (F (F (F R))) = b at hb o
  intro y k η i h
  obtain ⟨k', -, d, i', h'⟩ := hb y k η i h
  obtain ⟨N', x', n'⟩ := ha _ (im y i.1) k' _ i' h'
  obtain ⟨N, x, n⟩ := hc y i.1 N' x'
  refine ⟨N, x, ?_⟩
  have e := h.1
  replace d : (Module.finrank ℚ k' : ℝ) ≤ b * Module.finrank ℚ k := by exact_mod_cast d
  replace n : (N : ℝ) ≤ (N' + 2) ^ c := by exact_mod_cast n
  have exi_122 : (0 : ℝ) ≤ b := b.cast_nonneg
  have com_109 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have l : (Module.finrank ℚ k' : ℝ) + b * (η + 1) + 2 ≤ (b + 1) * (Module.finrank ℚ k + η + 2) := by nlinarith
  have t : (2 : ℝ) ≤ Module.finrank ℚ k + η + 2 := by linarith
  replace n' := n'.trans (pow_le_pow_left₀ (by positivity) l a)
  generalize (Module.finrank ℚ k : ℝ) + η + 2 = T at t n'
  have u : (b + 1 : ℝ) ≤ T ^ b :=
    le_trans (by exact_mod_cast Nat.lt_two_pow_self (n := b)) (pow_le_pow_left₀ zero_le_two t b)
  have v : (N' : ℝ) ≤ T ^ ((b + 1) * a) := n'.trans (by rw [pow_mul, pow_succ]; gcongr)
  have w : 1 ≤ T ^ ((b + 1) * a) := one_le_pow₀ (by linarith)
  have s : 4 ≤ T ^ 2 := by nlinarith
  refine n.trans (le_trans ?_ (pow_le_pow_right₀ (by linarith) o))
  rw [pow_mul, pow_add]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) c
end finite_scale_index.Top.MatrixPolynomial
namespace finite_scale_index.Top.IntegralMatrices_2
open Module Matrix finite_scale_index.L finite_scale_index.fib_100 finite_scale_index.fib_100.descends_to_subfield
attribute [local irreducible] PolynomialMethods.A PolynomialMatrix_4.E
theorem algebraic_independent_of_generation {D D' : IsHypersurfacePresentation} {α} (h : D.Hom D' α) : PolynomialMethods.ThetaOrbitSeparation D D' α 0 :=
  have l : D'.subobject_of_weighted_submodule 0 ≤ ⊥ := sInf_le ⟨(local_approximation_bound.bot_lie_subspace_properties (mem_connectedComponentIn D'.mem)).2.1, zero_mem _⟩
  ⟨h.1, ⟨by rw [ad_zero_2, Matrix.zero_mul], mem_centralizer_iff_forall_mul_comm.2 (l.trans bot_le)⟩, fun y hy => by rw [add_zero]; exact h.2 y hy⟩
theorem valuation_parameter_zero {n R : ℕ} (b : PolynomialMethods.ContainsSpecialLinear_1 R) : PolynomialMethods.dependent_automorphy_entries ℝ R (0 : complex_coordinate_condition n ℝ) := fun _ => PolynomialMethods.AckermannBounds_1.zero_is_dependent (le_trans (by decide) b)
theorem bounded_ratio_multiplier_of_joint_hypotheses : PolynomialMethods.PolynomialGrowth.finite_matrix_hypothesis := by
  intro dg F S g nm D D' α R s s' q h
  have exi_119 : PolynomialMethods.Ari_100 3 R := ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩
  have definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 (F R) := s.1.trans (PolynomialMethods.PolynomialGrowth.indicator_transform_le_smul g _)
  have hc := dg D D' _ _ α 0 _ definable_vector_combination (nm.nm D 3 _ s exi_119).r (nm.nm D' 3 _ s' exi_119).r (nm.nm D' 3 _ s' exi_119).ζ (algebraic_independent_of_generation h).mem
    (nm.transfer_invariant_valuation_predicate D D' α 0 3 3 _ s s' exi_119 exi_119 q (valuation_parameter_zero s.1) (algebraic_independent_of_generation h))
  have o : PolynomialMethods.A 20 (F R) + 1 ≤ PolynomialMethods.mem_succ_of_bounded_iteration F R := PolynomialMethods.PolynomialGrowth.differential_elimination_bound g (i := 1) (PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination (j := 20) le_rfl (PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (a := 1) (by decide)))
  generalize PolynomialMethods.A 20 (F R) = c at hc o
  refine ⟨c + 1, o, fun y k η a b => ?_⟩
  obtain ⟨k', c1, c2, curve_point_vanishing_of_fiber_hypotheses, -, s, s0, integer_ring_criterion_of_saturation⟩ := hc y k η a b
  rw [add_zero] at curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation
  have h0 := b.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have e : (c : ℝ) ≤ (finrank ℚ k + η + 2) ^ c :=
    (show (c : ℝ) ≤ 2 ^ c by exact_mod_cast Nat.lt_two_pow_self.le).trans (pow_le_pow_left₀ two_pos.le (by linarith) c)
  exact ⟨k', c1, c2.trans (Nat.mul_le_mul_right _ c.le_succ), curve_point_vanishing_of_fiber_hypotheses, by positivity, s, s0, fun i => ⟨(integer_ring_criterion_of_saturation i).1, (integer_ring_criterion_of_saturation i).2.1,
    fun σ => ((integer_ring_criterion_of_saturation i).2.2 σ).trans (Real.exp_le_exp.2 ((mul_le_mul e (by linarith) (by linarith) (by positivity)).trans_eq
      (pow_succ _ c).symm))⟩⟩
theorem integral_mvpoly_mem_range : PolynomialMethods.PolynomialGrowth.matrix_norm_hypothesis := fun cl F S g nm D R s c₀ => by
  have exi_119 : PolynomialMethods.Ari_100 3 R := ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩
  have p : 1 ≤ R := le_trans (by decide) s.1
  have := nm.transfer_invariant_valuation_predicate D D 1 0 3 3 _ s s exi_119 exi_119 (fun i j => by
    rw [one_apply]; split_ifs; exacts [by simpa using PolynomialMethods.AckermannBounds_1.exists_int_eq_coordinate (K := ℚ) (c := 1) (by simpa) p, PolynomialMethods.AckermannBounds_1.zero_is_dependent p]) (valuation_parameter_zero s.1)
    (algebraic_independent_of_generation ⟨fun x => by rw [one_mul, mul_one, one_mulVec], fun y h => by rwa [show (1 : transform_compatible D.n ℚ).map _ = 1 from trace_ratio_one, one_mulVec]⟩)
  simp only [trace_ratio_one, one_mulVec, add_zero] at this
  exact (cl D _ _ (s.1.trans (PolynomialMethods.PolynomialGrowth.indicator_transform_le_smul g _)) (nm.nm D 3 _ s exi_119).r this c₀).imp fun _ h =>
    ⟨fun P m => PolynomialMethods.AckermannBounds_1.closed_projective_embedding_mono (h.1 P m) (PolynomialMethods.PolynomialGrowth.differential_elimination_bound g (i := 1) le_rfl), h.2⟩
end finite_scale_index.Top.IntegralMatrices_2

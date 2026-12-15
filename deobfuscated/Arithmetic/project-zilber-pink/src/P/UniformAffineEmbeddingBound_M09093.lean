import P.WeightPairingOfTwistedConjugacy_M27194
import P.ExistsPositiveTraceRatio_M89270
import P.ExistsMatrixBoundOfWronskian_M72816
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
local instance (priority := 500) PolynomialMethods.FiniteVariableFamily.h_arg_11550 {Sₜ h_arg_4810} {h_arg_1623 : Type} {h_arg_14485 : h_arg_1623 → ℝ} {n : h_arg_1623 → ℕ} [h_arg_10291 : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.ModularBranchData h_arg_14485 fun h_arg_2744 => delta% finite_scale_index.polynomial_differentiation_condition_1.U.e2 (n h_arg_2744)) h_arg_4810] : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.ModularBranchData h_arg_14485 fun h_arg_2744 => finite_scale_index.polynomial_differentiation_condition_1.U.e2 (n h_arg_2744)) h_arg_4810 := h_arg_10291
local instance (priority := 500) PolynomialMethods.FiniteVariableFamily.h_arg_158 {Sₜ h_arg_4810} {h_arg_1623 : Type} {h_arg_14485 : h_arg_1623 → ℝ} {n : h_arg_1623 → ℕ} [h_arg_10291 : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.ModularBranchData h_arg_14485 fun h_arg_2744 => delta% finite_scale_index.polynomial_differentiation_condition_1.U.eval_product_coeff_relation (n h_arg_2744)) h_arg_4810] : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.ModularBranchData h_arg_14485 fun h_arg_2744 => finite_scale_index.polynomial_differentiation_condition_1.U.eval_product_coeff_relation (n h_arg_2744)) h_arg_4810 := h_arg_10291
local instance PolynomialMethods.FiniteVariableFamily.h_arg_12797 {Sₜ h_arg_4810} {n : ℕ} [h_arg_10291 : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds (delta% finite_scale_index.polynomial_differentiation_condition_1.U.e2 n)) h_arg_4810] : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds (finite_scale_index.polynomial_differentiation_condition_1.U.e2 n)) h_arg_4810 := h_arg_10291
local instance PolynomialMethods.FiniteVariableFamily.h_arg_5287 {Sₜ h_arg_4810} {n : ℕ} [h_arg_10291 : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds (delta% finite_scale_index.polynomial_differentiation_condition_1.U.eval_product_coeff_relation n)) h_arg_4810] : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds (finite_scale_index.polynomial_differentiation_condition_1.U.eval_product_coeff_relation n)) h_arg_4810 := h_arg_10291
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.joint_observable_filtration
open Matrix NumberField finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.polynomial_differentiation_condition_1.A finite_scale_index.polynomial_differentiation_condition_1.U finite_scale_index.is_adjoint_weight_basis finite_scale_index.is_adjoint_weight_basis.Int_101 finite_scale_index.is_adjoint_weight_basis.LocalMatrixAlgebraData Submodule
open analytic_matrix_data.MatrixNorms (base_point_mem_1)
open E.ArithmeticCoordinates_2 (ad_rat_cast chain_matrix_conditions_iff_descends)
open W (matrix_sequence_congruence bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation valuative_differential_condition bounded_presentation_embedding rational_matrix_bound_2 determinant_product_equations BoundedCentralizerWitness)
open NormedSpace (exp)
open scoped N.monodromy_comparison_condition
variable {D' D E : IsHypersurfacePresentation} {K' K : Type} [Field K'] [Field K] [NumberField K'] [NumberField K] {ρ' : K' →+* transform_compatible D'.n ℚ} {ρ : K →+* transform_compatible D.n ℚ}
  {ω : K →+* transform_compatible E.n ℚ} {j : K' →+* K} {α : Matrix (Fin D.n) (Fin D'.n) ℚ} {ι : Matrix (Fin E.n) (Fin D'.n) ℚ} {N X N' X' : ℕ}
  {β : transform_compatible D'.n ℚ} {g : transform_compatible E.n ℚ}
theorem uniform_affine_embedding_bound (w : measure_family_condition) (z : differential_independence_condition_1) (n : ℕ) : PolynomialMethods.FiniteVariableFamily.determinant_product_equations (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds n) (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 12) PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds fun c => ∀ (D' E : IsHypersurfacePresentation) ι X W y, AffineRelationSystem n W D' → AffineRelationSystem n W E → bounded_presentation_embedding D' E ι 1 X → finite_scale_index.W.GermExpressionBound D' W y →
    finite_scale_index.W.GermExpressionBound E (W ^ c) (aeval_eq_zero_iff_of_prime_relation ι y) := by
  obtain ⟨c, p⟩ := matrix_bound_of_germ w z n
  obtain ⟨d, q⟩ := height_subset_of_affine_relations w z n
  refine ⟨(n + c + 1) * d, fun D' E ι X W y o' o b s => ?_⟩
  obtain ⟨S, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := p D' W y (pairing_condition_of_abs_det_le 1) o' s (congruence_subgroup_decomposition (M := 3) (one_mem _)).1 (matrix_condition_mono (aeval_mul_pow_mem_int_range _) (one_le_two.trans o.2.2.2))
    (by simp [aeval_eq_zero_iff_of_prime_relation, pairing_condition_of_abs_det_le])
  obtain ⟨A, rfl⟩ := denominator_eq_one_of_valuation b.1
  have m := b.2.2.2.1 y s.1.1
  rw [pow_mul]
  refine q E _ _ ((exists_positive_trace_ratio (finite_type_countable_fibre_relations A)).mulVecLin '' S) (o.mono (Nat.le_self_pow (by omega) W)) m ?_ ?_ ((span_image (exists_positive_trace_ratio (finite_type_countable_fibre_relations A)).mulVecLin).ge (mem_map_of_mem mul_vec_eq_zero_of_det_ne_zero))
  · rintro _ ⟨a, h, rfl⟩
    obtain ⟨⟨u, rfl⟩, t⟩ := s1 h
    refine ⟨⟨A *ᵥ u, (cast_mul_vec A u).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm))⟩, ?_⟩
    rw [← quadratic_form_eq_neg_dot_product] at t ⊢
    refine (le_mul_of_one_le_left (quadratic_form_nonneg_of_mem m _) (Nat.one_le_cast.2 (valuation_eq_uniformizer_pow_2 o'.2.1))).trans ((pullback_quadratic_form_eq_dim_mul o'.2.1 o.2.1 b y _).trans_le ?_)
    rw [Nat.cast_pow]
    exact (zero_free_polydisc_mul o.exists_rescaled_parameter_bounds (nat_cast_le_pow_of_le o.1 o.exists_rescaled_parameter_bounds) t (quadratic_form_nonneg_of_mem s.1.1 _)).trans (pow_le_restrict_scalars o.exists_rescaled_parameter_bounds (Nat.le_succ _))
  · rintro _ ⟨a, h, rfl⟩ _ ⟨a', h', rfl⟩
    exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ a') (trace_ratio_intertwines_ad b.2.2.1 a).symm).trans ((mulVec_mulVec _ _ _).symm.trans
      ((congrArg _ ((s2 a h).2 a' h')).trans (mulVec_zero _))))
variable (s : valuative_differential_condition D') (r' : Set.range ρ' = matrix_sequence_congruence D')
include s r'
variable (q : Set.range ω = matrix_sequence_congruence E) (b : bounded_presentation_embedding D' E ι N X) (h : ∀ x, ι * ρ' x = ω (j x) * ι)
include q b h
omit s r' q b h
theorem matrix_differentiation_of_directional_derivatives (w : measure_family_condition) (z : differential_independence_condition_1) (iterated_directional_deriv : integer_coordinate_condition_1) : polynomial_differentiation_condition_1.finite_matrix_factorization_with_den_bounds := fun n => by
  classical
  obtain ⟨c, sp⟩ := uniform_affine_embedding_bound w z n
  refine ⟨((n + 1) * n + 1) * (c + 1), fun D D' X l s s' k' => ?_⟩
  by_cases ne : ¬ ∃ α N, bounded_presentation_embedding D' D α N X
  · exact ⟨∅, 1, 1, Nat.zero_le _, one_pos, Nat.one_le_pow _ _ (by omega), one_pos, (valuation_eq_uniformizer_pow_2 s).trans_le l,
      fun α N b => (ne ⟨α, N, b⟩).elim, fun _ h => (Finset.notMem_empty _ h).elim⟩
  obtain ⟨α₀, N₀, b₀⟩ := not_not.1 ne
  have l' : D'.n ≤ D.n := b₀.2.1.ge.trans (rank_le_height _)
  obtain ⟨K, _, _, _, ρ, r, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := exists_bounded_conjugate_fields s
  obtain ⟨K', _, _, -, ρ', r', connected_invariant_open_comparison, -⟩ := exists_bounded_conjugate_fields s'
  have : Nonempty (Fin D'.n) := ⟨⟨0, valuation_eq_uniformizer_pow_2 s'⟩⟩
  have exists_uniform_adjoint_residual_bound := Function.leftInverse_invFun ρ'.injective
  choose E ι Y ω e1 _ e2 spe_100 finite_prime_condition_of_max_valuation_diff integral_polynomial_hypothesis_of_aux_conditions eval_zero_combination_eq_sq using fun j : K' →+* K => E.ArithmeticCoordinates_2.prime_specialization_of_uniformizer s' (j ∘ Function.invFun ρ')
    (by rw [← ρ'.map_one, Function.comp, exists_uniform_adjoint_residual_bound, map_one]) fun a p a' p' => by
      obtain ⟨x, rfl⟩ := r'.ge p
      obtain ⟨x', rfl⟩ := r'.ge p'
      simp only [← map_add, ← map_mul, Function.comp, exists_uniform_adjoint_residual_bound _, and_self]
  replace integral_polynomial_hypothesis_of_aux_conditions : ∀ j x, ι j * ρ' x = ω j (j x) * ι j := fun j x => by simpa only [Function.comp, exists_uniform_adjoint_residual_bound _] using integral_polynomial_hypothesis_of_aux_conditions j _ (r'.le ⟨x, rfl⟩)
  obtain ⟨_, cd⟩ := polynomial_specialization_compatibility_1 K' K
  have mem_succ_of_bounded_iteration : ∀ {a : ℤ}, |a| ≤ X → a.natAbs ≤ X + 2 := fun p => by rw [Int.abs_eq_natAbs] at p; omega
  have up : ∀ {W a b : ℕ}, a ≤ b → (W + 2) ^ a ≤ (W + 2) ^ b := Nat.pow_le_pow_right (by omega)
  have u1 : ∀ W a : ℕ, W + 2 ≤ (W + 2) ^ (a + 1) := fun W a => Nat.le_self_pow (by omega) _
  have mem_subfield_of_algebraic_sequence : ∀ W : ℕ, (W + 2) ^ ((n + 1) * n + 1) ≤ (W + 2) ^ (((n + 1) * n + 1) * (c + 1)) := fun W => up (Nat.le_mul_of_pos_right _ c.succ_pos)
  refine ⟨(Finset.univ.filter fun j => (E j).n = D.n).image fun j => ⟨E j, ι j⟩, (scaled_mul_mem_filtration D.L ℤ).det.natAbs, D.n / D'.n,
    Finset.card_image_le.trans ((Finset.card_le_univ _).trans (cd.trans (connected_invariant_open_comparison.trans (l'.trans l)))), Int.natAbs_pos.2 ad_mul_vec_eq_inclusion_mul_ad_mul_projection,
    (mem_succ_of_bounded_iteration b₀.2.2.2.2.1).trans ((u1 _ _).trans (mem_subfield_of_algebraic_sequence X)), Nat.div_pos l' (valuation_eq_uniformizer_pow_2 s'), (Nat.div_le_self _ _).trans l, fun α N b d => ?_, fun p m => ?_⟩
  · obtain ⟨j, hj⟩ := exists_index_of_adjoin_eq_top s' r' r b
    obtain ⟨η, i, rfl, t⟩ := weight_pairing_of_twisted_conjugacy s' r' (finite_prime_condition_of_max_valuation_diff j) (e2 j) (integral_polynomial_hypothesis_of_aux_conditions j) r b hj
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ j, i.2.1⟩), η, i, rfl, exists_kernel_vector_or_bounded_multiplier (fun x => (eval_zero_combination_eq_sq j).le ⟨x, rfl⟩) ?_⟩
    rintro _ ⟨a, x, rfl⟩
    obtain ⟨y, e⟩ := exists_monic_division_degree_bound d x
    obtain ⟨A, f⟩ := scaled_product_le_scaled_sq _ ((scaled_mul_mem_filtration D.L ℤ).det.sign • a).isIntegral_coe
    refine ⟨A *ᵥ y, (map_mul_vec (Int.castRingHom ℚ) A y).trans ((congrArg₂ _ f e).trans ?_)⟩
    rw [mulVec_mulVec _ η, t, ← mulVec_mulVec _ (ρ _) η, mulVec_mulVec _ η, map_zsmul (algebraMap _ K), smul_smul, Int.mul_sign_self, map_zsmul,
      smul_mulVec, mulVec_smul, Nat.cast_mul, mul_smul, natCast_zsmul, Nat.cast_smul_eq_nsmul ℚ (Int.natAbs _)]
    rfl
  obtain ⟨j, m', rfl⟩ := Finset.mem_image.1 m
  replace m := (Finset.mem_filter.1 m').2
  have mixed_anticommutator_eq_scaled_delta : ∀ B, |(scaled_mul_mem_filtration (E j).L ℤ).det| ≤ ((X + B + 2) ^ ((n + 1) * n + 1) : ℕ) := fun B => (e2 j).2.2.2.2.1.trans (Nat.cast_le.2 ((spe_100 j).trans
    ((Nat.pow_le_pow_left (Nat.mul_le_mul (mul_106.trans ((Nat.pow_le_pow_left (mem_succ_of_bounded_iteration b₀.2.2.2.2.1) _).trans (up (shifted_commutator_sandwich_eq_zero.trans l)))) (mem_succ_of_bounded_iteration k')) _).trans
      ((pow_mul (X + 2) (n + 1) _).ge.trans ((up ((Nat.mul_le_mul_left _ (m.trans_le l)).trans (Nat.le_succ _))).trans
        (Nat.pow_le_pow_left (by omega) _))))))
  rw [show D.n / D'.n = (E j).n / D'.n by rw [m]]
  refine ⟨e1 j, m, ⟨(e2 j).1, (e2 j).2.1, (e2 j).2.2.1, (e2 j).2.2.2.1, (mixed_anticommutator_eq_scaled_delta 0).trans (Nat.cast_le.2 (mem_subfield_of_algebraic_sequence X)), (e2 j).2.2.2.2.2⟩,
    fun t' t B l₀ y x f e p => ?_, (iterated_directional_deriv _ D' _ 1 _ (e1 j) s' (e2 j)).imp fun J p => ⟨p.1, fun M k r z Δ a =>
      ⟨fun i => p.2.1 M M k _ a.pos.2.2.1 (field_tower_polynomial_criterion s' r' (finite_prime_condition_of_max_valuation_diff j) (e2 j) (integral_polynomial_hypothesis_of_aux_conditions j) (eval_zero_combination_eq_sq j) a.pos.2.1 a.pos.2.2.1) (a.exists_valuation_comparison_family i),
        fun M' k' f => p.2.2 M k r z Δ M' k' f a⟩⟩⟩
  obtain ⟨l₁, ⟨g, ⟨g1, g2, lift_compatibility_of_intertwining⟩, level_subgroup_of_matrix_and_polynomial⟩, polynomial_bound_of_joint_filtration⟩ := conjugate_projector_intertwining s' r' (finite_prime_condition_of_max_valuation_diff j) (e2 j) (integral_polynomial_hypothesis_of_aux_conditions j) (eval_zero_combination_eq_sq j) (x 0).1 f
  have t := u1 (X + B) ((n + 1) * n)
  refine ⟨l₁, ⟨g, ⟨g1, g2, matrix_condition_mono lift_compatibility_of_intertwining (le_trans (by omega) (mem_subfield_of_algebraic_sequence _))⟩, level_subgroup_of_matrix_and_polynomial⟩, ?_, germ_bound_of_dvd (sp D' _ _ _ _ y
    ⟨l'.trans l, s', k'.trans (Nat.cast_le.2 (by omega)), by omega⟩ ⟨m.trans_le l, e1 j, mixed_anticommutator_eq_scaled_delta B, by omega⟩ (e2 j) (germ_bound_of_dvd p (by omega)))
    ((pow_mul _ _ _).ge.trans (up (Nat.mul_le_mul_left _ c.le_succ)))⟩
  change exists_positive_trace_ratio l₁ *ᵥ exists_positive_trace_ratio (ι j) *ᵥ y = _
  rw [mulVec_mulVec, ← matrix_transform_mul_1, polynomial_bound_of_joint_filtration, matrix_transform_mul_1, ← mulVec_mulVec]
  exact congrArg _ e
end finite_scale_index.joint_observable_filtration

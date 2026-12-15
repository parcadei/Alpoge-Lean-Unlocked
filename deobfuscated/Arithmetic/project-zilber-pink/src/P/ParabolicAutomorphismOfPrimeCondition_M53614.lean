import P.LieRepresentationOfAdjointGeneration_M58933
import P.ExistsUniversalSupportPolynomial_M90589

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace finite_scale_index.bounded_affine_hypersurface_realization.S
open Matrix Complex finite_scale_index.L finite_scale_index.LT.M
open W (aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over matrix_sequence_congruence BoundedCentralizerWitness)
open polynomial_differentiation_condition_1 (com_124 eval_comp_const com_120)
open LT.A (InvariantTensorStabilizer PadicComplexValuation)
open Top.U (exists_homogeneous_polynomial_over_algebra minpoly_eq_of_monic_irreducible)
open PolynomialMethods.prime_finset_condition_6 (domain_vector_condition intermediate_field_elimination_condition_1 prime_power_window_extension_condition is_admissible_sequence finite_matrix_bound diagonal_exponent_le_add_one definable_vector_combination contains_special_linear_iterate up blm_100 eq_one_iff_eventually_eq_one dependent_map dependent_of_injective_map is_dependent_over_set_mul dependence_sub dependent_neg product_dependence_bound dependent_sum_mul_1 weighted_bounds_mul weighted_bound_sum weighted_irreducibility_of_even_height height_growth_bounds_iff height_growth_bounds_mono_2)
open PolynomialMethods.prime_finset_condition_6.CoordinateMatrix
open PolynomialMethods.AckermannBounds_1 (is_dependent_over_set_mono_1 zero_is_dependent exists_int_eq_coordinate dependent_inv closed_projective_embedding_mono)
theorem parabolic_automorphism_of_prime_condition {𝔉 𝔊 : ℕ → ℕ} (hg : domain_vector_condition 𝔉 𝔊) (ln : intermediate_field_elimination_condition_1 𝔉) : PolynomialMethods.prime_finset_condition_6.parabolic_automorphism_condition_1 𝔊 :=
    fun D J E ι _ _ h ν 𝔪 ρ m β ϱ ψ a z n M N₀ H H' φ φ' J' invariant_pair_approx h_arg_1812 h_arg_5762 U U' e b₀ ci cm sβ R' R u r => by
  obtain ⟨u, h_loc_7115, h_loc_15993, symmetric_shear_conjugation⟩ := u
  have l := diagonal_exponent_le_add_one hg.1 N₀
  have := index_nonempty_2 R
  obtain ⟨K, γ, α, δ, k⟩ := exists_adic_lifting_threshold M
  obtain ⟨e', (r' : derivation_order_submodule β _ e')⟩ := k.f.exists_rational_intertwiner (weighted_derivative_matrix_condition U')
  have q := complexify_preserves_relation r'
  obtain ⟨e1, e2, -⟩ := k.idempotent_self_adjoint_commuting r'
  obtain ⟨u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4⟩ := u.sub
  obtain ⟨Ψ, zero_free_polydisc_iff_ring_bifiltration, hΨ⟩ := exists_rational_lie_transform hg.1 (definable_vector_combination hg.1 b₀) (ci.trans l) k.f (cm.trans l) (sβ.mono l) (recursive_weight_bound hg.1 b₀ ln k.f cm sβ)
    ((norm_map_det_le_factorial_mul_pow k.f).trans (cm.trans l)) fun p q => ⟨(h_loc_15993 p q).1.trans l, fun w => ((h_loc_15993 p q).2 w).trans (Int.ofNat_le.2 l)⟩
  have matrix_transform_bound_mono_1 := PolynomialMethods.prime_finset_condition_6.WeightedIrreducibilityBounds.mono (hg.valuation_le_aeval_pow N₀ 2) (projective_ratio_power_formula hg.1 b₀ ln ci k.f cm sβ (X := weighted_derivative_sequence U') (weighted_bounds_diagonal_1 b₀ fun p => by
    split_ifs; exacts [eq_one_iff_eventually_eq_one b₀, zero_is_dependent (blm_100 b₀)]) r')
  extract_lets Γ at symmetric_shear_conjugation
  replace hΨ : ∀ g X, Q β X g → Q β (fun σ => Γ (X σ)) (Ψ.map (MvPolynomial.aeval fun i => g i.1 i.2)) := hΨ
  have o : ∀ (σ : InvariantTensorStabilizer) Y, Γ (lie_comparison_of_root_relations σ Y) = lie_comparison_of_root_relations σ (Γ Y) := fun σ Y => by simp only [Γ, ← tensor_map_eq_lie_comparison, map_matrix_polynomial_eval]
  clear_value Γ
  refine ⟨e', complexify_quadratic_matrix_injective ((of_real_matrix_mul_1 _ _).trans (k.f.ext (q.mul (complexify_preserves_relation r)) q fun _ => ?_)), fun b y => ?_, and_of_imp_right (fun w₀ => ⟨⟨e1, e2, mem_compatible_matrix_locus k R q fun t => by
    rwa [weighted_derivative_invariant], fun x y => R.inj x fun σ => u4 _ (R.ran _) ?_⟩, fun c => compressed_matrix_commutes k R q u.iso, w₀.2.imp fun _ => And.right⟩)
    ⟨matrix_transform_bound_mono_1, Ψ, fun i j => closed_projective_embedding_mono (zero_free_polydisc_iff_ring_bifiltration i j) (hg.valuation_le_aeval_pow N₀ 8), fun g G hG s1 s2 mul_vec_eq_zero_of_det_ne_zero determinant_product_equations_of_pos det_102 => ?_⟩⟩
  · rw [weighted_derivative_sequence, weighted_derivative_sequence, diagonal_mul_diagonal]
    refine congrArg _ (funext fun p => ?_)
    by_cases d : p ∈ U' <;> simp [d, @u1 p]
  · obtain ⟨X, v, y⟩ := commute_map_rational_linear k R' y
    exact k.f.ext (v.mul q) (q.mul v) fun σ => by simpa only [map_mul, root_comparison_symm_cancel, weighted_derivative_invariant] using congrArg (lie_comparison_of_root_relations σ) (triple_sub_one_mul_eq_zero _ (y σ))
  · simpa only [map_mul, exi_101, root_comparison_symm_cancel, weighted_derivative_invariant, map_zero, RingEquiv.symm_symm] using congrArg (lie_comparison_of_root_relations σ)
      (k.f.inj ((quadratic_sub_le k x).mul q) .exists_bounded_local_ideal_expansion y σ.symm)
  obtain ⟨X, v⟩ := exists_solution_of_commutation_relations k q s2 mul_vec_eq_zero_of_det_ne_zero
  have h_loc_13291 := hΨ g X v
  rw [← hG] at h_loc_13291
  have y := fun t => symmetric_shear_conjugation.2 (lie_comparison_of_root_relations (K.s t).symm (X (K.s t))) (by
    simpa only [map_mul, map_sub, map_one, weighted_derivative_invariant] using congrArg (lie_comparison_of_root_relations (K.s t).symm)
      (k.f.inj (v.mul (Q.tendsto_of_flat_valuation_transfer.fg_adjoin_and_is_transcendence_basis q)) (Q.tendsto_of_flat_valuation_transfer.fg_adjoin_and_is_transcendence_basis q) s2 (K.s t))) (transported_matrix_product_identity k R q v mul_vec_eq_zero_of_det_ne_zero t) (transport_determinant_one k v determinant_product_equations_of_pos t) (k.f.spec v det_102 _)
  simp only [o] at y
  have s := equivariant_diagonal_form_comparison k R v h_loc_13291 s1 o fun t => (y t).2.2.2
  have R₁ : HermitianLieRepresentation D J E h ν 𝔪 (ρ ∘ₗ (com_124 (1 : transform_compatible D.n ℚ)).mulVecLin) := by
    rw [show com_124 (1 : transform_compatible D.n ℚ) = 1 from Top.U.matrix_invariant_one, mulVecLin_one, LinearMap.comp_id]; exact M.sum_mul_vec_smul.1
  refine ⟨fun d => k.f.ext h_loc_13291 .tendsto_of_flat_valuation_transfer fun σ => by rw [k.f.inj v .tendsto_of_flat_valuation_transfer d σ, symmetric_shear_conjugation.1], k.f.ext' (h_loc_13291.mul q) (v.mul q) fun t => by
    simpa only [map_mul, root_comparison_symm_cancel, weighted_derivative_invariant] using congrArg (lie_comparison_of_root_relations (K.s t)) (y t).1, s, fun c b => ?_, fun x => ?_,
    exists_spanning_field_generators k R h_loc_13291 s fun t => (y t).2.2.1 _ R.mem.2.2.1.lie⟩
  · obtain ⟨X', v', b⟩ := commute_map_rational_linear k R b
    exact k.f.ext' (v'.mul h_loc_13291) (h_loc_13291.mul v') fun t => by
      simpa only [map_mul, root_comparison_symm_cancel] using congrArg (lie_comparison_of_root_relations (K.s t)) ((y t).2.1 _ (b (K.s t)))
  · simpa only [show com_124 (1 : transform_compatible D.n ℚ) = 1 from Top.U.matrix_invariant_one, one_mulVec] using exists_spanning_field_generators k R₁ h_loc_13291 s (fun t => (y t).2.2.1 _
      fun Y b => M.sum_mul_vec_smul.1.mem.2.2.1.lie _ ((R.lift Y b).elim fun x d => (congrArg (· ∈ 𝔪) d.1).mp (M.sum_mul_vec_smul.1.ran _))) x
end finite_scale_index.bounded_affine_hypersurface_realization.S

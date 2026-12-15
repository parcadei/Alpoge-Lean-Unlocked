import P.ExistsBoundedAnnihilatorOfAeval_M73849

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace finite_scale_index.bounded_affine_hypersurface_realization.S
open Matrix Complex finite_scale_index.L finite_scale_index.LT.M
open W (aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over matrix_sequence_congruence BoundedCentralizerWitness)
open polynomial_differentiation_condition_1 (com_124 eval_comp_const com_120)
open LT.A (InvariantTensorStabilizer PadicComplexValuation)
open Top.U (exists_homogeneous_polynomial_over_algebra minpoly_eq_of_monic_irreducible)
variable {D : IsHypersurfacePresentation} {J : complex_coordinate_condition D.n ℝ} {E : BoundedLieFiltration} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : InvariantTensorStabilizer → ι → ℤ}
  {𝔪 : Submodule ℂ (InvolutionPreservingRepresentation ι)} {ρ : complex_coordinate_condition D.n ℂ →ₗ[ℂ] InvolutionPreservingRepresentation ι} {m : ℕ} {β : Matrix ι (Fin m) ℂ} {ϱ : Fin D.n → transform_compatible m ℚ} {ψ a : transform_compatible m ℚ}
  {z : transform_compatible m ℝ} {n : InvariantTensorStabilizer → ℤ} {K : NormalLevelSubgroup E} {γ : Matrix (Fin m) ι ℂ} {α δ : ℂ} {X : InvariantTensorStabilizer → InvolutionPreservingRepresentation ι} {c : transform_compatible m ℂ}

theorem certificate_change_of_basis (M : PadicComplexRealization J E h ν 𝔪 ρ β ϱ ψ a z n) {G G' : InvolutionPreservingRepresentation ι} (o : WeightedUnitaryPair E h ν 𝔪 G G') (R : HermitianLieRepresentation D J E h ν 𝔪 (exists_alg_equiv_of_fixed_values ρ G G')) :
    PadicComplexRealization J E h ν 𝔪 (exists_alg_equiv_of_fixed_values ρ G G') (G' * β) ϱ ψ a z n := by
  obtain ⟨K, γ, α, δ, evr_100, blm_100, def_100, par_102, auxiliary_height_bound, polynomial_matrix_data_1, ideal_polynomial_data⟩ := M.fr
  obtain ⟨i, def_101, ist_100, matrix_criterion_of_valuation_reduction⟩ := o.inv
  have i' := mul_eq_one_comm.1 i
  refine ⟨⟨R, M.sum_mul_vec_smul.2⟩, ⟨K, γ * G, α, δ, matrix_mul_entry_mem_2 ist_100 evr_100, matrix_mul_entry_mem_2 blm_100 def_101, fun t u => ?_, ?_, ?_, ?_, ideal_polynomial_data⟩, fun j => ?_, fun σ =>
    ⟨(M.matrix_minor_of_permutation_data σ).1.imp fun c e => ?_, ?_⟩, M.scaled_mul_mem_filtration⟩
  · rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (β.map _), def_100]
    split_ifs with d
    · rw [d, one_mul, tensor_map_eq_lie_comparison, tensor_map_eq_lie_comparison, ← map_mul, i', map_one]
    · simp
  · rwa [Matrix.mul_assoc, ← Matrix.mul_assoc G, i, Matrix.one_mul]
  · have : G'ᴴ * diagonal (δ • h) * G' = diagonal (δ • h) := by
      rw [diagonal_smul, mul_smul_comm, smul_mul_assoc]
      conv_lhs => rw [← matrix_criterion_of_valuation_reduction, ← mul_assoc, ← mul_assoc, ← conjTranspose_mul, mul_assoc _ G, i, conjTranspose_one, one_mul, mul_one]
    rwa [conjTranspose_mul, Matrix.mul_assoc βᴴ, ← Matrix.mul_assoc _ G', Matrix.mul_assoc βᴴ, this]
  · rw [derivation_order_submodule, Matrix.mul_assoc, polynomial_matrix_data_1]; simp
  · rw [derivation_order_submodule, Matrix.mul_assoc, M.lie_representation_of_adjoint_generation j, show exists_alg_equiv_of_fixed_values ρ G G' _ = G' * (ρ (Pi.single j 1) * G) from rfl, Matrix.mul_assoc,
      Matrix.mul_assoc, ← Matrix.mul_assoc G, i, Matrix.one_mul]
  · rw [Matrix.map_mul, Matrix.mul_assoc, e, Matrix.mul_smul]
  · have u : G' * coefficient_bound_of_algebraic_independence (ν σ) = coefficient_bound_of_algebraic_independence (ν σ) * G' := by
      linear_combination (norm := noncomm_ring) i' * coefficient_bound_of_algebraic_independence (ν σ) * G' - G' * coefficient_bound_of_algebraic_independence (ν σ) * i - G' * o.adjoint_commutator_estimate σ * G'
    rw [Matrix.map_mul, Matrix.mul_assoc, (M.matrix_minor_of_permutation_data σ).2, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    congr 1
    ext p q
    have := congrArg σ (congrFun₂ u p q)
    simp only [coefficient_bound_of_algebraic_independence, ← diagonal_smul, mul_diagonal, diagonal_mul, map_mul, map_intCast, map_apply, Pi.smul_apply,
      smul_eq_mul] at this ⊢
    push_cast
    linear_combination -2 * I * this
theorem equality_of_stabilizer_values (R : HermitianLieRepresentation D J E h ν 𝔪 ρ) (K : NormalLevelSubgroup E) {ω ω' : transform_compatible D.n ℚ} {f f' : ℂ} (b : ∀ x, ρ (com_124 ω *ᵥ x) = f • ρ x)
    (b' : ∀ x, ρ (com_124 ω' *ᵥ x) = f' • ρ x) (u : f ∈ E) (u' : f' ∈ E) (e : ∀ σ τ : InvariantTensorStabilizer, σ f = τ f → σ f' = τ f') :
    ω' ∈ Algebra.adjoin ℚ {ω} := by
  obtain ⟨p, k⟩ := separately_polynomial_bound fun t u => e (K.s t) (K.s u)
  refine bounded_generated_family_transfer (p := p) (ext_iff_mulVec.2 fun x => eq_of_all_components_eq R fun σ => show exi_101 ρ σ (com_124 ω' *ᵥ x) = exi_101 ρ σ (p.aeval (com_124 ω) *ᵥ x) from ?_)
  obtain ⟨t, d⟩ := K.local_orbit_comparison σ
  rw [exi_101, automorphism_mul_vec_rational, b', lie_comparison_smul, d _ u', ← k, ← d _ u, ← exi_101]
  clear k
  induction p using Polynomial.induction_on generalizing x with
  | C w => rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, exi_101, exi_101, comp_smul_1, map_smul, lie_comparison_smul,
      σ.apply_symm_apply, Polynomial.eval_C]
  | add p q v w => rw [Polynomial.eval_add, add_smul, v, w, map_add, add_mulVec]; simp only [tensor_transform_eq_basis_sum, Pi.add_apply, add_smul,
      Finset.sum_add_distrib]
  | monomial j w v => rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, ← mulVec_mulVec, ← v, exi_101, exi_101, automorphism_mul_vec_rational, b, lie_comparison_smul,
      smul_smul, Polynomial.eval_mul_X]
theorem prime_polynomial_of_degree_bound (exists_common_valuation_denominator : valuation_subring_encard_bound) (cut : polynomial_degree_condition_11) : even_theta_prime_condition := fun D J E ι _ _ h ν 𝔪 ρ m β ϱ ψ a z n M => by
  obtain ⟨K, γ, α, δ, k⟩ := exists_adic_lifting_threshold M
  have R := M.sum_mul_vec_smul.1
  have s := R.mem.2.1.2.2
  have := R.mem.2.1.1
  have := index_nonempty_2 R
  obtain ⟨w, integral_matrix_cast_eq⟩ := k.integral_matrix_cast_eq
  obtain ⟨-, c1, c2⟩ := exists_common_valuation_denominator D J E ι h ν 𝔪 ρ R
  obtain ⟨ω, def_101, ist_100⟩ := c2 _ (mul_mem k.al.1 k.al.1) (by rw [star_mul', k.al.2, neg_mul_neg])
  have uniform_bound_self_adjoint_integral_matrix : ∀ σ, disjoint_average_norm_dist_bounds σ α = -σ α := fun σ => (s σ α k.al.1).2.symm.trans (by rw [k.al.2, map_neg])
  refine ⟨fun G G' o => certificate_change_of_basis M o ((cut D J E ι h ν 𝔪 ρ R).1 G G' o), fun _ => k.f.exists_rational_intertwiner, fun i j => ⟨complexify_quadratic_matrix_injective ?_, complexify_quadratic_matrix_injective ?_, complexify_quadratic_matrix_injective ?_⟩,
    ⟨complexify_quadratic_matrix_injective ?_, fun d => ?_, complexify_quadratic_matrix_injective ?_, (k.f.annihilator_extension k.al.1 k.pr k.skew_adjoint_of_hermitian_contraction).1, matrix_eq_of_twisted_sums ?_, ?_, ω, def_101, fun i => complexify_quadratic_matrix_injective ?_, fun ω' o => ?_⟩,
    fun d => ?_, fun c u v => ?_, k.f.skew_diagonal_form_condition ((transform_eq_complexification ψ).trans k.zero_free_polydisc_iff_ring_bifiltration) k.sd k.twisted_power_sum_condition k.sg⟩
  · rw [complexification_sub, of_real_matrix_mul_1, of_real_matrix_mul_1, complexify_sum_smul, ← eval_single_eq_complexification, ← eval_single_eq_complexification, ← k.exists_simple_lie_retract]
    exact congrArg _ (funext fun l => (ad_single_mul_vec_single_apply i j l).trans (Rat.cast_intCast _).symm)
  · rw [complexify_add, of_real_matrix_mul_1, of_real_matrix_mul_1, complexify_transpose, complexify_zero_3, ← eval_single_eq_complexification, k.ad_kernel_stable]
  · rw [of_real_matrix_mul_1, of_real_matrix_mul_1, ← eval_single_eq_complexification, k.scaled_from_cols_weight_le k.skew_adjoint_of_hermitian_contraction (k.exists_positive_trace_ratio _)]
  · rw [show com_124 ψᵀ = (com_124 ψ)ᴴ from Matrix.ext fun _ _ => (star_ratCast _).symm, show com_124 (-ψ) = -com_124 ψ from
      Matrix.map_neg _ Rat.cast_neg _, k.zero_free_polydisc_iff_ring_bifiltration, conj_transpose_iterated_matrix, ← add_eq_zero_iff_eq_neg, ideal_operator_add]
    simp only [IteratedIdealBounds, diagonal_conjTranspose, diagonal_add, Pi.star_apply, k.sd, neg_add_cancel, diagonal_zero, Matrix.mul_zero,
      Matrix.zero_mul, Finset.sum_const_zero]
  · have := congrArg det (k.f.conjugated_matrix_mul_inverse (X := fun σ => diagonal fun p => (σ (δ * h p))⁻¹) (Y := fun σ => diagonal fun p => σ (δ * h p))
      fun σ => by simp only [diagonal_mul_diagonal, inv_mul_cancel₀ (k.adjoin_right_coordinate_eq_one σ _), diagonal_one])
    rw [← k.zero_free_polydisc_iff_ring_bifiltration, det_mul, show (com_124 ψ).det = _ from ((Rat.castHom ℂ).map_det ψ).symm, d] at this
    simp at this
  · rw [complexify_add, of_real_matrix_mul_1, of_real_matrix_mul_1, complexify_transpose, complexify_zero_3, k.zero_free_polydisc_iff_ring_bifiltration]
    exact ideal_operator_anticommute k.skew_adjoint_of_hermitian_contraction fun σ => by simp [uniform_bound_self_adjoint_integral_matrix]
  · rw [map_add, map_mul, map_mul, period_relation_of_valuation_exponents, transform_eq_complexification, map_zero, k.zero_free_polydisc_iff_ring_bifiltration]
    exact ideal_operator_anticommute integral_matrix_cast_eq fun σ => by
      rw [k.f.logarithmic_size_estimate integral_matrix_cast_eq σ, show (((I * w σ) • (1 : InvolutionPreservingRepresentation ι)).map star)ᵀ = _ from conjTranspose_smul (I * w σ) (1 : InvolutionPreservingRepresentation ι)]; simp
  · obtain ⟨p, e⟩ := k.f.map_pow_and_aeval_of_map_mul_right k.pr k.skew_adjoint_of_hermitian_contraction integral_matrix_cast_eq fun t => ⟨_, rfl⟩
    exact bounded_generated_family_transfer (p := p) (e.trans (congrArg (p.aeval ·) (transform_eq_complexification a).symm))
  · rw [complexify_sum_smul, of_real_matrix_mul_1, of_real_matrix_mul_1, ← eval_single_eq_complexification]
    refine k.f.ext (k.exists_positive_trace_ratio _) ((k.skew_adjoint_of_hermitian_contraction.mul k.skew_adjoint_of_hermitian_contraction).mul (k.exists_positive_trace_ratio _)) fun σ => ?_
    rw [show (exists_homogeneous_polynomial_over_algebra ℂ fun l => ω l i) = com_124 ω *ᵥ Pi.single i 1 from (mulVec_single_one (com_124 ω) i).symm, exi_101, exi_101, automorphism_mul_vec_rational, ist_100, lie_comparison_smul]
    simp [smul_smul]
  · obtain ⟨f, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := c1 ω' o
    refine equality_of_stabilizer_values R K ist_100 map_ring_bifiltration_exp_mul_exp (mul_mem k.al.1 k.al.1) f1 fun σ τ e => ?_
    rw [map_mul, map_mul, mul_self_eq_mul_self_iff, ← uniform_bound_self_adjoint_integral_matrix] at e
    exact e.elim (k.pr _ _ · f f1) fun e => (k.pr _ _ e f f1).trans ((s τ f f1).2.symm.trans (congrArg τ f2))
  · obtain ⟨b, evr_100, blm_100⟩ := R.mem.2.1.2.1
    have : α = 0 := (smul_eq_zero.1 (k.f.inj k.skew_adjoint_of_hermitian_contraction .exists_bounded_local_ideal_expansion ((congrArg com_124 d).trans complexify_zero_3) (.refl ℂ))).resolve_right one_ne_zero
    exact blm_100 (conj_eq_iff_im.1 (k.pr starRingAut (.refl ℂ) (by simp [this]) b evr_100))
  · obtain ⟨X, q⟩ := k.cartier_operator_of_perfect_field (c := com_124 c) (by rw [← of_real_matrix_mul_1, u, of_real_matrix_mul_1])
    obtain ⟨p, e⟩ := k.f.map_pow_and_aeval_of_map_mul_right k.pr k.skew_adjoint_of_hermitian_contraction q fun t => k.exists_scalar_matrix q (fun x => by
      simp only [eval_comp_const, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← of_real_matrix_mul_1, v]) _
    exact bounded_generated_family_transfer e
end finite_scale_index.bounded_affine_hypersurface_realization.S

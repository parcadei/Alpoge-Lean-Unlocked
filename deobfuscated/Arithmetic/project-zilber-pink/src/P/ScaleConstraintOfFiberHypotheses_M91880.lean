import P.ExistsBoundedAnnihilatorOfAeval_M73849
import P.LieNormBound_M15518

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

open NormedSpace in
theorem exists_fixed_exponential_preimage {k : ℕ} {L : IntegralLieBracket k} {J y : complex_coordinate_condition k ℝ} {t : transform_compatible k ℝ} (blo_104 : J ∈ homogeneous_system_of_integral_extension L) (hy : y ∈ prime_quotient_substitution_relations L J) (b : SurjectiveParabolicLieEndomorphism L t) (s : t * t = 1)
    (u : t *ᵥ J = J) (v : t *ᵥ y = y) : ∃ Y, t *ᵥ Y = Y ∧ y = exp (ad L ℝ Y) *ᵥ J := by
  obtain ⟨Y, p, -, rfl⟩ := (lie_norm_bound _ L J blo_104).2.2.2.2.2.1 y hy
  replace p : finite_scale_index.L.subset_polynomial L J Y := by
    replace p : (1 + ad L ℝ J ^ 2) *ᵥ Y = 0 := p
    rw [finite_scale_index.L.subset_polynomial, affine_map_intertwines, add_mulVec, smul_mulVec, eq_neg_of_add_eq_zero_right ((add_mulVec _ _ _).symm.trans p), one_mulVec]
    module
  obtain ⟨c⟩ := auxiliary_hypotheses_of_self_adjoint (fiber_matrix_pos_def blo_104) (p.sym blo_104)
  have k : ∀ x, t *ᵥ x = x → Commute t (affine_map_intertwines L x) := fun x e => by
    have := b.affine_map_intertwines s (y := x)
    rw [e] at this
    exact ((congrArg (· * t) this).trans (by rw [mul_assoc, s, mul_one])).symm
  have q := (k _ u).mul_right (k _ v)
  rw [p.sq_le_sum_norm_pow_sq blo_104 rfl, (exp_ad_and_neg_eq c).2, ← map_mul] at q
  have i : Set.InjOn (Real.exp ∘ Neg.neg * Real.exp ∘ Neg.neg) c.s := fun x _ y _ e =>
    neg_injective (Real.exp_injective ((mul_self_inj (Real.exp_pos _).le (Real.exp_pos _).le).1 e))
  have w : Commute t (ad L ℝ Y) := by
    rw [← c.id, c.ext id (Polynomial.aeval _ (Lagrange.interpolate c.s _ id)) fun x m => by
      rw [Polynomial.aeval_fn_apply, Polynomial.coe_aeval_eq_eval, Lagrange.eval_interpolate_at_node _ i m],
      ← Polynomial.aeval_algHom_apply]
    exact Algebra.commute_of_mem_adjoin_singleton_of_commute (Polynomial.aeval_mem_adjoin_singleton ℝ _) q
  exact ⟨Y, ad_injective_1 blo_104 (by rw [b.adjoint_matrix_eq s, w.eq, mul_assoc, s, mul_one]), rfl⟩
theorem double_commutator_of_anticommute (R : HermitianLieRepresentation D J E h ν 𝔪 ρ) {U t} (A : period_map_absolute_value_bound ρ (valuation_bound_weighted_family U) t) : t * t = 1 := ext_iff_mulVec.2 fun x => substitution_injective R (by
  rw [← mulVec_mulVec, ← matrix_mul_vec_substitution, ← matrix_mul_vec_substitution, one_mulVec, ← mul_one (ρ _), ← sign_matrix_mul_self U, ← mul_assoc, A, mul_assoc, A, ← mul_assoc, sign_matrix_mul_self,
    one_mul])
theorem weighted_derivative_intertwines {U t x} (A : period_map_absolute_value_bound ρ (valuation_bound_weighted_family U) t) (e : com_124 t *ᵥ x = x) (σ : InvariantTensorStabilizer) : ρ (σ ∘ x) * weighted_derivative_sequence U = weighted_derivative_sequence U * ρ (σ ∘ x) :=
  commute_involution_iff.1 (by rw [← A, ← automorphism_mul_vec_rational, e])
open NormedSpace in
theorem scale_constraint_of_fiber_hypotheses : minimal_polynomial_extension_condition := fun D J E ι _ _ h ν 𝔪 ρ m β ϱ ψ a z n M h_arg_1812 U t e N N' lv A iso symplectic_pairing_from_rows r cp exists_ring_maps_with_nilpotent_images tr => by
  obtain ⟨K, γ, α, δ, k⟩ := exists_adic_lifting_threshold M
  have R := M.sum_mul_vec_smul.1
  have q := complexify_preserves_relation r
  have s := double_commutator_of_anticommute R A
  obtain ⟨e1, e2, spe_100⟩ := k.idempotent_self_adjoint_commuting r
  have fx : ∀ x, com_124 t *ᵥ x = x → eval_comp_const ϱ x * com_124 e = com_124 e * eval_comp_const ϱ x := fun x u => k.f.ext ((k.exists_positive_trace_ratio x).mul q) (q.mul (k.exists_positive_trace_ratio x)) fun σ => by
    simpa only [map_mul, weighted_derivative_invariant] using! congrArg (lie_comparison_of_root_relations σ) (weighted_derivative_intertwines A u σ.symm)
  refine ⟨⟨e1, e2, spe_100, fun x => ⟨fun u => complexify_quadratic_matrix_injective ?_, fun u => substitution_injective R ?_⟩⟩, fun c u v => complexify_quadratic_matrix_injective ?_, fun y hy ty => ?_⟩
  · rw [of_real_matrix_mul_1, of_real_matrix_mul_1, complexify_sum_smul, fx _ (by rw [matrix_mul_vec_substitution, u])]
  · have : ρ (exists_homogeneous_polynomial_over_algebra ℂ x) * weighted_derivative_sequence U = weighted_derivative_sequence U * ρ (exists_homogeneous_polynomial_over_algebra ℂ x) :=
      k.f.inj ((k.exists_positive_trace_ratio (exists_homogeneous_polynomial_over_algebra ℂ x)).mul q) (q.mul (k.exists_positive_trace_ratio (exists_homogeneous_polynomial_over_algebra ℂ x))) (by rw [← complexify_sum_smul, ← of_real_matrix_mul_1, u, of_real_matrix_mul_1]) (.refl ℂ)
    rw [← matrix_mul_vec_substitution, ← mul_one (ρ _), ← sign_matrix_mul_self U, ← mul_assoc, A, ← commute_involution_iff.2 this, mul_assoc, sign_matrix_mul_self, mul_one]
  · obtain ⟨X, w⟩ := k.cartier_operator_of_perfect_field (c := com_124 c) (by rw [← of_real_matrix_mul_1, u, of_real_matrix_mul_1])
    have w' := Q.exists_intermediate_field_with_indep_generators (w (.refl ℂ))
    rw [of_real_matrix_mul_1, of_real_matrix_mul_1]
    refine k.f.ext (w'.mul q) (q.mul w') fun σ => ?_
    rw [← weighted_derivative_invariant σ U, tensor_map_eq_lie_comparison, ← map_mul, ← map_mul]
    refine congrArg _ (cp _ fun Y y b => smul_right_injective _ (two_ne_zero' ℂ) ?_)
    obtain ⟨x, rfl, -⟩ := R.lift Y y
    have g : (2 : ℂ) • ρ x = ∑ l, x l • ρ (exists_homogeneous_polynomial_over_algebra ℂ ((1 + t) *ᵥ Pi.single l 1)) := by
      simp only [← matrix_mul_vec_substitution, coordinate_single_eq_single]
      refine Eq.trans ?_ (galois_action_sum_smul (ρ ∘ₗ (com_124 (1 + t)).mulVecLin) x)
      rw [LinearMap.comp_apply, mulVecLin_apply, complexify_add, show com_124 (1 : transform_compatible D.n ℚ) = 1 from Top.U.matrix_invariant_one, add_mulVec, one_mulVec,
        map_add, ← mul_one (ρ (_ *ᵥ x)), ← sign_matrix_mul_self U, ← mul_assoc, A, ← commute_involution_iff.2 b, mul_assoc, sign_matrix_mul_self, mul_one, two_smul]
    simp only [← mul_smul_comm _ (X _), ← smul_mul_assoc _ (ρ x), g, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_smul_comm, smul_mul_assoc]
    have y := k.exists_positive_trace_ratio (exists_homogeneous_polynomial_over_algebra ℂ ((1 + t) *ᵥ Pi.single l 1))
    exact congrArg _ (k.f.inj (w.mul y) (y.mul w) (by
      rw [← complexify_sum_smul, ← of_real_matrix_mul_1, v _ (by rw [mulVec_mulVec, mul_add, s, mul_one, add_comm]), of_real_matrix_mul_1]) (.refl ℂ) :)
  have blo_104 : J ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset _ _ R.mem.1
  have ht : SurjectiveParabolicLieEndomorphism D.L (bifiltration_and_deriv_compatibility_of_over t) := Top.U.rectangular_matrix_condition.derivation_valuation_bound_mono ℝ iso.2.2.1
  obtain ⟨Y, rin_100, rfl⟩ := exists_fixed_exponential_preimage blo_104 ((connectedComponentIn_eq R.mem.1).le hy) ht
    ((Top.U.map_rational_matrix_mul_1 t t).symm.trans (s ▸ Top.U.matrix_invariant_one)) symplectic_pairing_from_rows ty
  obtain ⟨φ, hφ⟩ : ∃ φ : complex_coordinate_condition D.n ℝ →ₗ[ℝ] transform_compatible m ℝ, ∀ x, ∑ l, x l • bifiltration_and_deriv_compatibility_of_over (ϱ l) = φ x :=
    ⟨Fintype.linearCombination ℝ fun l => bifiltration_and_deriv_compatibility_of_over (ϱ l), fun _ => rfl⟩
  have p : ∀ x, exists_nonzero_twisted_power_sum (φ x) = eval_comp_const ϱ (block_mem_lie_algebra_iff x) := fun x => by rw [← hφ, prescribed_exponents_sum]
  have gradient_eq_fderiv_sum : ∀ x, aeval_eq_zero_iff_of_prime_relation t x = x → φ x * bifiltration_and_deriv_compatibility_of_over e = bifiltration_and_deriv_compatibility_of_over e * φ x := fun x u => matrix_eq_of_twisted_sums (by
    rw [map_mul, map_mul, p, transform_eq_complexification, fx _ (by rw [← complex_coordinates_mul_vec, u])])
  have g1 := exp_conjugation_of_commutator_1 φ (A := ad D.L ℝ Y) (δ := φ Y) fun x => matrix_eq_of_twisted_sums (by
    rw [map_sub, map_mul, map_mul, p, p, p, complexify_mul_vec_1, ← ad_complexification, k.exists_simple_lie_retract])
  have g2 := intertwine_exp (gradient_eq_fderiv_sum Y rin_100).symm
  obtain ⟨w, integral_matrix_cast_eq⟩ := k.integral_matrix_cast_eq
  have lift_compatibility_of_intertwining := intertwine_exp (matrix_eq_of_twisted_sums (by rw [map_mul, map_mul, p, k.scaled_from_cols_weight_le integral_matrix_cast_eq (k.exists_positive_trace_ratio _)]) : z * φ Y = φ Y * z)
  have level_subgroup_of_matrix_and_polynomial := intertwine_exp (matrix_eq_of_twisted_sums (by rw [map_mul, map_mul, period_relation_of_valuation_exponents, map_neg, p, transform_eq_complexification, transpose_neg, neg_mul,
    eq_neg_of_add_eq_zero_right (k.ad_kernel_stable _)]) : bifiltration_and_deriv_compatibility_of_over ψ * φ Y = (-φ Y)ᵀ * bifiltration_and_deriv_compatibility_of_over ψ)
  have polynomial_bound_of_joint_filtration := exp_mul_exp_neg (φ Y)
  have determinant_bounds_of_local_subgroups := intertwine_exp ((ht Y).trans (by rw [rin_100]))
  have continuous_polynomial_of_lie_reduction := exp_mul_exp_neg (ad D.L ℝ Y)
  have matrix_bound_of_auxiliary_estimates := map_exp_ad_eq_conj (L := D.L) Y
  rw [exp_transpose] at level_subgroup_of_matrix_and_polynomial
  generalize exp (φ Y) = g, exp (-φ Y) = g', exp (ad D.L ℝ Y) = G, exp (-ad D.L ℝ Y) = G' at g1 g2 lift_compatibility_of_intertwining level_subgroup_of_matrix_and_polynomial polynomial_bound_of_joint_filtration determinant_bounds_of_local_subgroups continuous_polynomial_of_lie_reduction matrix_bound_of_auxiliary_estimates
  have local_valuation_bound_holds_2 := mul_eq_one_comm.1 polynomial_bound_of_joint_filtration
  replace g1 : ∀ x, φ (G *ᵥ x) = g * φ x * g' := fun x => by
    linear_combination (norm := noncomm_ring) g * g1 x * g' - polynomial_bound_of_joint_filtration * φ (G *ᵥ x) * g * g' - φ (G *ᵥ x) * polynomial_bound_of_joint_filtration
  have ge : bifiltration_and_deriv_compatibility_of_over e * g' = g' * bifiltration_and_deriv_compatibility_of_over e := by linear_combination (norm := noncomm_ring) g' * bifiltration_and_deriv_compatibility_of_over e * polynomial_bound_of_joint_filtration - local_valuation_bound_holds_2 * bifiltration_and_deriv_compatibility_of_over e * g' - g' * g2 * g'
  have j : automorphy_factor_norm_bounds ϱ z (G *ᵥ J) = g * automorphy_factor_norm_bounds ϱ z J * g' := by
    rw [automorphy_factor_norm_bounds, automorphy_factor_norm_bounds, hφ, hφ, g1, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, ← lift_compatibility_of_intertwining, mul_assoc z, polynomial_bound_of_joint_filtration, mul_one]
  have sq : ∀ Z, (g * Z * g') ^ 2 * bifiltration_and_deriv_compatibility_of_over e = g * (Z ^ 2 * bifiltration_and_deriv_compatibility_of_over e) * g' := fun Z => by
    linear_combination (norm := noncomm_ring) g * Z * local_valuation_bound_holds_2 * Z * g' * bifiltration_and_deriv_compatibility_of_over e - g * Z * Z * ge
  refine ⟨⟨?_, fun v u v0 => ?_⟩, fun v ⟨x, hx⟩ u => ?_⟩
  · rw [j, sq, show automorphy_factor_norm_bounds ϱ z J ^ 2 * bifiltration_and_deriv_compatibility_of_over e = -bifiltration_and_deriv_compatibility_of_over e from matrix_eq_of_twisted_sums (by
      rw [map_mul, map_neg, pow_two, map_mul, transform_eq_complexification]
      refine k.f.ext ((k.twisted_power_sum_condition.mul k.twisted_power_sum_condition).mul q) q.exi_106 fun σ => ?_
      simp only [coefficient_bound_of_algebraic_independence, weighted_derivative_sequence, ← diagonal_smul, diagonal_mul_diagonal, diagonal_neg]
      congr; funext l
      split_ifs with d
      · rcases exists_ring_maps_with_nilpotent_images σ l d with b | b <;> simp [b] <;> linear_combination I_mul_I
      · simp), mul_neg, neg_mul, ← g2, mul_assoc, polynomial_bound_of_joint_filtration, mul_one]
  · rw [j, ← mul_assoc, ← mul_assoc, level_subgroup_of_matrix_and_polynomial, mul_assoc, mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mul_assoc,
      ← mulVec_mulVec]
    have b := iterated_ideal_bounds_congr_mul (K := K) (Y := fun σ => diagonal fun p => σ (δ * h p)) k.twisted_power_sum_condition .tendsto_of_flat_valuation_transfer
    simp only [transpose_one, one_mul, coefficient_bound_of_algebraic_independence, ← diagonal_smul, diagonal_mul_diagonal, ← k.zero_free_polydisc_iff_ring_bifiltration, ← transform_eq_complexification, ← map_mul exists_nonzero_twisted_power_sum] at b
    refine k.f.quadratic_form_pos_2 b (fun d => v0 (by rw [← one_mulVec v, ← polynomial_bound_of_joint_filtration, ← mulVec_mulVec, d, mulVec_zero])) fun σ l d => ?_
    rw [← u, mulVec_mulVec, ← ge, ← mulVec_mulVec, show ofReal ∘ (bifiltration_and_deriv_compatibility_of_over e *ᵥ g' *ᵥ v) = _ from complexify_mul_vec_1 _ _, mulVec_mulVec,
      show (bifiltration_and_deriv_compatibility_of_over e).map ofReal = _ from transform_eq_complexification e, q, ← mulVec_mulVec, weighted_derivative_sequence, mulVec_diagonal] at d
    have := k.sg σ l
    generalize σ (δ * h l) = x at this ⊢
    rcases exists_ring_maps_with_nilpotent_images σ l (by_contra fun o => d (by simp [o])) with b | b
    · rw [b, Even.neg_one_zpow ⟨_, rfl⟩] at this
      simpa [b] using this
    · rw [b, Odd.neg_one_zpow ⟨n σ, by ring⟩] at this
      simpa [b, mul_add, show (1 - 2 : ℝ) = -1 by norm_num] using this
  obtain ⟨v, rfl, v1, v2⟩ : ∃ v₀, G *ᵥ v₀ = v ∧ aeval_eq_zero_iff_of_prime_relation t v₀ = v₀ ∧ ad D.L ℝ J *ᵥ ad D.L ℝ J *ᵥ v₀ = -v₀ := by
    have i := mul_eq_one_comm.1 continuous_polynomial_of_lie_reduction
    have b : G *ᵥ ad D.L ℝ J *ᵥ G' *ᵥ x = v := by rw [matrix_bound_of_auxiliary_estimates.exists_integral_commutator_expansion, mulVec_mulVec x G, continuous_polynomial_of_lie_reduction, one_mulVec]; exact hx
    refine ⟨_, b, ?_, by rw [mulVec_mulVec (G' *ᵥ x), mulVec_mulVec (G' *ᵥ x), ← pow_three, blo_104.1, neg_mulVec]⟩
    generalize ad D.L ℝ J *ᵥ G' *ᵥ x = v₀ at b
    have := congrArg (G' *ᵥ ·) (show bifiltration_and_deriv_compatibility_of_over t *ᵥ v = v from u)
    rwa [← b, mulVec_mulVec v₀ (bifiltration_and_deriv_compatibility_of_over t), determinant_bounds_of_local_subgroups, ← mulVec_mulVec, mulVec_mulVec _ G', mulVec_mulVec _ G', i, one_mulVec,
      one_mulVec] at this
  rw [hφ, g1, sq, trace_mul_cycle, local_valuation_bound_holds_2, one_mul, show (g * φ v * g') ^ 2 = g * φ v ^ 2 * g' by
    linear_combination (norm := noncomm_ring) g * φ v * local_valuation_bound_holds_2 * φ v * g', trace_mul_cycle, local_valuation_bound_holds_2, one_mul]
  refine ofReal_injective ?_
  rw [ofReal_mul, ofReal_mul, ← trace_transform_eq_trace, ← trace_transform_eq_trace, pow_two, map_mul, map_mul, p, transform_eq_complexification, k.f.trace (((k.exists_positive_trace_ratio _).mul (k.exists_positive_trace_ratio _)).mul q),
    k.f.trace ((k.exists_positive_trace_ratio _).mul (k.exists_positive_trace_ratio _)), Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  generalize K.s l = σ
  have := congrArg σ (tr _ (lv.norm_kronecker_eq_mul σ _ (R.ran (σ.symm ∘ block_mem_lie_algebra_iff v)) (fun p q d => ?_) (weighted_derivative_intertwines A (by rw [← complex_coordinates_mul_vec, v1]) _).symm))
  · simpa only [map_mul, map_natCast, ← trace_galois_action, weighted_derivative_invariant] using! this
  have b := congrArg (fun x => ρ (σ.symm ∘ block_mem_lie_algebra_iff x) p q) v2
  rw [show σ.symm ∘ block_mem_lie_algebra_iff (-v) = -(σ.symm ∘ block_mem_lie_algebra_iff v) from funext fun _ => by simp [block_mem_lie_algebra_iff]] at b
  simp only [complexify_mul_vec_1, ← ad_complexification, map_ad_mul_vec, R.con_105, coefficient_bound_of_algebraic_independence, Matrix.smul_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul, smul_eq_mul, map_neg,
    Matrix.neg_apply] at b
  have i : σ.symm I * σ.symm I = -1 := by rw [← map_mul, I_mul_I, map_neg, map_one]
  exact Int.cast_injective (α := ℂ) (mul_left_cancel₀ d (by
    push_cast; linear_combination ρ (σ.symm ∘ block_mem_lie_algebra_iff v) p q * (ν σ q - ν σ p) ^ 2 * i - b))
end finite_scale_index.bounded_affine_hypersurface_realization.S

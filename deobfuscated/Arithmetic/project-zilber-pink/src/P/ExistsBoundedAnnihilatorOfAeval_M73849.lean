import P.ExistsAlgEquivOfFixedValues_M32383
import P.ExistsRingModelOfGaloisRatFunc_M70898
import P.ExistsAdjoinCoeffsOfValuationCover_M66487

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

section
variable (u v : transform_compatible m ℚ) (u' v' : transform_compatible m ℝ)
theorem of_real_matrix_mul_1 : com_124 (u * v) = com_124 u * com_124 v := Matrix.map_mul (f := Rat.castHom ℂ)
theorem complexify_add : com_124 (u + v) = com_124 u + com_124 v := Matrix.map_add _ Rat.cast_add _ _
theorem complexification_sub : com_124 (u - v) = com_124 u - com_124 v := Matrix.map_sub _ Rat.cast_sub _ _
theorem complexify_zero_3 : com_124 (0 : transform_compatible m ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
theorem complexify_transpose : com_124 uᵀ = (com_124 u)ᵀ := rfl
theorem complexify_quadratic_matrix_injective : Function.Injective (com_124 : transform_compatible m ℚ → _) := map_injective Rat.cast_injective
def exists_nonzero_twisted_power_sum : transform_compatible m ℝ →+* transform_compatible m ℂ := ofRealHom.mapMatrix
theorem matrix_eq_of_twisted_sums : Function.Injective (exists_nonzero_twisted_power_sum : transform_compatible m ℝ → _) := map_injective ofReal_injective
theorem transform_eq_complexification : exists_nonzero_twisted_power_sum (bifiltration_and_deriv_compatibility_of_over u) = com_124 u := Matrix.ext fun _ _ => ofReal_ratCast _
theorem period_relation_of_valuation_exponents : exists_nonzero_twisted_power_sum u'ᵀ = (exists_nonzero_twisted_power_sum u')ᵀ := rfl
theorem trace_transform_eq_trace : (exists_nonzero_twisted_power_sum u').trace = u'.trace := (ofReal_sum _ _).symm
end
theorem complexify_sum_smul (x : complex_coordinate_condition D.n ℚ) : com_124 (∑ k, x k • ϱ k) = eval_comp_const ϱ (exists_homogeneous_polynomial_over_algebra ℂ x) := by ext; simp [com_124, eval_comp_const, exists_homogeneous_polynomial_over_algebra, Matrix.sum_apply]
theorem prescribed_exponents_sum (x : complex_coordinate_condition D.n ℝ) : exists_nonzero_twisted_power_sum (∑ k, x k • bifiltration_and_deriv_compatibility_of_over (ϱ k)) = eval_comp_const ϱ (block_mem_lie_algebra_iff x) := by ext; simp [exists_nonzero_twisted_power_sum, com_124, bifiltration_and_deriv_compatibility_of_over, eval_comp_const, block_mem_lie_algebra_iff, Matrix.sum_apply]
theorem eval_single_eq_complexification (i) : eval_comp_const ϱ (Pi.single i 1) = com_124 (ϱ i) := by simp [eval_comp_const, Pi.single_apply]
theorem coordinate_single_eq_single {k : ℕ} (i : Fin k) : exists_homogeneous_polynomial_over_algebra ℂ (Pi.single i 1) = Pi.single i 1 := funext fun j => by simp [exists_homogeneous_polynomial_over_algebra, Pi.single_apply, apply_ite]
theorem substitution_fixed {k : ℕ} (σ : InvariantTensorStabilizer) (x : complex_coordinate_condition k ℚ) : σ ∘ exists_homogeneous_polynomial_over_algebra ℂ x = exists_homogeneous_polynomial_over_algebra ℂ x := funext fun _ => map_ratCast σ _
theorem automorphism_mul_vec_rational {k l : ℕ} (σ : InvariantTensorStabilizer) (t : Matrix (Fin k) (Fin l) ℚ) (x) : σ ∘ (com_124 t *ᵥ x) = com_124 t *ᵥ σ ∘ x := Top.U.exists_combined_theta_data σ x
theorem matrix_mul_vec_substitution {k l : ℕ} (t : Matrix (Fin k) (Fin l) ℚ) (x) : com_124 t *ᵥ exists_homogeneous_polynomial_over_algebra ℂ x = exists_homogeneous_polynomial_over_algebra ℂ (t *ᵥ x) := Top.U.rat_matrix_mul_vec_scalar_extension t x
theorem complex_coordinates_mul_vec {k l : ℕ} (t : Matrix (Fin k) (Fin l) ℚ) (x) : block_mem_lie_algebra_iff (aeval_eq_zero_iff_of_prime_relation t x) = com_124 t *ᵥ block_mem_lie_algebra_iff x :=
  funext fun i => by simp [block_mem_lie_algebra_iff, aeval_eq_zero_iff_of_prime_relation, com_124, mulVec, dotProduct]
def lie_comparison_of_root_relations (σ : InvariantTensorStabilizer) : InvolutionPreservingRepresentation ι ≃+* InvolutionPreservingRepresentation ι := σ.mapMatrix
theorem tensor_map_eq_lie_comparison (σ : InvariantTensorStabilizer) (Y : InvolutionPreservingRepresentation ι) : Y.map σ = lie_comparison_of_root_relations σ Y := rfl
theorem lie_comparison_smul (σ : InvariantTensorStabilizer) (w : ℂ) (Y : InvolutionPreservingRepresentation ι) : lie_comparison_of_root_relations σ (w • Y) = σ w • lie_comparison_of_root_relations σ Y := Matrix.ext fun _ _ => map_mul σ _ _
theorem root_comparison_symm_cancel (σ : InvariantTensorStabilizer) (Y : InvolutionPreservingRepresentation ι) : lie_comparison_of_root_relations σ (lie_comparison_of_root_relations σ.symm Y) = Y := (lie_comparison_of_root_relations σ).apply_symm_apply Y
theorem reindex_symm_reindex_1 (σ : InvariantTensorStabilizer) (Y : InvolutionPreservingRepresentation ι) : lie_comparison_of_root_relations σ.symm (lie_comparison_of_root_relations σ Y) = Y := (lie_comparison_of_root_relations σ).symm_apply_apply Y
theorem map_lie_diagonal (σ : InvariantTensorStabilizer) (d : ι → ℂ) : lie_comparison_of_root_relations σ (diagonal d) = diagonal fun p => σ (d p) := diagonal_map (map_zero σ)
theorem weighted_derivative_invariant (σ : InvariantTensorStabilizer) (U : Finset ι) : lie_comparison_of_root_relations σ (weighted_derivative_sequence U) = weighted_derivative_sequence U := by simp [weighted_derivative_sequence, map_lie_diagonal, apply_ite σ]
theorem stabilizer_fixes_coefficient_bound (σ : InvariantTensorStabilizer) (d : ι → ℤ) : lie_comparison_of_root_relations σ (coefficient_bound_of_algebraic_independence d) = coefficient_bound_of_algebraic_independence d := by simp [coefficient_bound_of_algebraic_independence, map_lie_diagonal]
theorem trace_galois_action (σ : InvariantTensorStabilizer) (Y : InvolutionPreservingRepresentation ι) : (lie_comparison_of_root_relations σ Y).trace = σ Y.trace := (map_sum σ _ _).symm
theorem map_star_smul_one (w : ℂ) : (w • (1 : InvolutionPreservingRepresentation ι)).map star = star w • 1 := Matrix.ext fun p q => by
  rw [map_apply, Matrix.smul_apply, Matrix.smul_apply, star_smul, one_apply, apply_ite star, star_one, star_zero]
theorem weighted_derivative_idempotent (U : Finset ι) : weighted_derivative_sequence U * weighted_derivative_sequence U = weighted_derivative_sequence U := by
  rw [weighted_derivative_sequence, diagonal_mul_diagonal]; congr; funext p; split_ifs <;> simp
theorem restriction_eq_signed_diagonal (U : Finset ι) : valuation_bound_weighted_family U = 1 - (weighted_derivative_sequence U + weighted_derivative_sequence U) := by
  rw [valuation_bound_weighted_family, weighted_derivative_sequence, ← diagonal_one, diagonal_add, diagonal_sub]; congr; funext p; split_ifs <;> simp
theorem sign_matrix_mul_self (U : Finset ι) : valuation_bound_weighted_family U * valuation_bound_weighted_family U = 1 := by
  rw [valuation_bound_weighted_family, diagonal_mul_diagonal, ← diagonal_one]; congr; funext p; split_ifs <;> simp
theorem commute_involution_iff {U : Finset ι} {Y : InvolutionPreservingRepresentation ι} : Y * valuation_bound_weighted_family U = valuation_bound_weighted_family U * Y ↔ Y * weighted_derivative_sequence U = weighted_derivative_sequence U * Y := by
  rw [restriction_eq_signed_diagonal, mul_sub, sub_mul, mul_one, one_mul, sub_right_inj, mul_add, add_mul, ← two_smul ℂ, ← two_smul ℂ,
    smul_right_inj two_ne_zero]
theorem weighted_derivative_matrix_condition (U : Finset ι) : complex_matrix_condition_9 E (weighted_derivative_sequence U) := fun p q => by
  rw [weighted_derivative_sequence, diagonal_apply]; split_ifs; exacts [one_mem _, zero_mem _, zero_mem _]
theorem complexify_preserves_relation {U : Finset ι} {e : transform_compatible m ℚ} (r : derivation_order_submodule β (weighted_derivative_sequence U) e) : Q β (fun _ => weighted_derivative_sequence U) (com_124 e) := (Q.exists_intermediate_field_with_indep_generators r).congr fun σ => weighted_derivative_invariant σ U
variable (ρ) in
def exi_101 (σ : InvariantTensorStabilizer) (x : complex_coordinate_condition D.n ℂ) : InvolutionPreservingRepresentation ι := lie_comparison_of_root_relations σ (ρ (σ.symm ∘ x))
theorem tensor_transform_eq_basis_sum (σ : InvariantTensorStabilizer) (x) : exi_101 ρ σ x = ∑ k, x k • (ρ (Pi.single k 1)).map σ := by
  simp only [exi_101, ← tensor_map_eq_lie_comparison, map_binary_specialization ρ σ (_ ∘ _), Function.comp_apply, RingEquiv.apply_symm_apply]
theorem annihilator_family_evaluation (r : ∀ k, derivation_order_submodule β (ρ (Pi.single k 1)) (ϱ k)) (x) : Q β (fun σ => exi_101 ρ σ x) (eval_comp_const ϱ x) :=
  (Q.pol_100 (fun k => Q.exists_intermediate_field_with_indep_generators (r k)) x).congr fun σ => (tensor_transform_eq_basis_sum σ x).symm
section
variable (R : HermitianLieRepresentation D J E h ν 𝔪 ρ)
include R
theorem representation_lie_bracket (σ x y) : exi_101 ρ σ (ad D.L ℂ x *ᵥ y) = exi_101 ρ σ x * exi_101 ρ σ y - exi_101 ρ σ y * exi_101 ρ σ x := by
  simp only [exi_101, map_ad_mul_vec, R.lie, map_sub, map_mul]
theorem eq_of_all_components_eq {x y} (e : ∀ σ, exi_101 ρ σ x = exi_101 ρ σ y) : x = y := sub_eq_zero.1 (R.inj _ fun σ => by
  rw [show σ ∘ (x - y) = σ ∘ x - σ ∘ y from funext fun _ => map_sub σ _ _, map_sub]
  exact sub_eq_zero.2 ((lie_comparison_of_root_relations σ.symm).injective (e σ.symm)))
theorem substitution_injective {x y} (e : ρ (exists_homogeneous_polynomial_over_algebra ℂ x) = ρ (exists_homogeneous_polynomial_over_algebra ℂ y)) : x = y := funext fun k => Rat.cast_injective (α := ℂ)
  (congrFun (eq_of_all_components_eq R (x := exists_homogeneous_polynomial_over_algebra ℂ x) (y := exists_homogeneous_polynomial_over_algebra ℂ y) fun σ => by rw [exi_101, exi_101, substitution_fixed, substitution_fixed, e]) k)
theorem diagonal_mul_eq_zero (δ : ℂ) (σ x) : (exi_101 ρ (disjoint_average_norm_dist_bounds σ) x)ᵀ * (diagonal fun p => σ (δ * h p)) + (diagonal fun p => σ (δ * h p)) * exi_101 ρ σ x = 0 := by
  ext p q
  have a := fun k => congrArg σ (congrFun₂ (R.ad_kernel_stable (Pi.single k 1)) p q)
  simp only [Pi.star_single, star_one, Matrix.add_apply, mul_diagonal, diagonal_mul, conjTranspose_apply, map_add, map_mul,
    (R.mem.2.1.2.2 σ _ (R.exists_uniform_residue_bound _ _ _)).2, Matrix.zero_apply, map_zero] at a
  simp only [tensor_transform_eq_basis_sum, Matrix.add_apply, mul_diagonal, diagonal_mul, transpose_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, map_mul, show ∀ w, disjoint_average_norm_dist_bounds σ w = star (σ w) from fun _ => rfl]
  exact Finset.sum_eq_zero fun k _ => by linear_combination x k * σ δ * a k
theorem mem_centralizer_iff_forall_mul_comm {σ : InvariantTensorStabilizer} {C : InvolutionPreservingRepresentation ι} : FilteredCoefficientConditions 𝔪 (lie_comparison_of_root_relations σ.symm C) ↔ ∀ x, C * exi_101 ρ σ x = exi_101 ρ σ x * C := by
  refine ⟨fun k x => by simpa only [map_mul, root_comparison_symm_cancel] using! congrArg (lie_comparison_of_root_relations σ) (k _ (R.ran _)), fun k Y y => ?_⟩
  obtain ⟨x, rfl, -⟩ := R.lift Y y
  simpa only [exi_101, symm_comp_cancel, map_mul, reindex_symm_reindex_1] using congrArg (lie_comparison_of_root_relations σ.symm) (k (σ ∘ x))
theorem index_nonempty_2 : Nonempty ι := not_isEmpty_iff.1 fun _ => R.mem.2.2.1.ne.elim fun _ k => k.2 fun _ _ => Subsingleton.elim _ _
end

variable (J h ν 𝔪 ρ β ϱ ψ a z n K γ α δ) in
structure PrimeAdicLiftingHypotheses : Prop where
  dyadic_quadratic_valuation_bound : PadicComplexRealization J E h ν 𝔪 ρ β ϱ ψ a z n
  f : LT.M.DifferentialGeneratingSystem β γ K
  skew_adjoint_of_hermitian_contraction : Q β (fun σ => σ α • 1) (com_124 a)
  zero_free_polydisc_iff_ring_bifiltration : com_124 ψ = IteratedIdealBounds β (fun σ => diagonal fun p => σ (δ * h p)) K
  al : α ∈ E ∧ star α = -α
  pr : ∀ σ τ : InvariantTensorStabilizer, σ α = τ α → ∀ x ∈ E, σ x = τ x
  sd : ∀ (σ : InvariantTensorStabilizer) p, star (σ (δ * h p)) = -σ (δ * h p)
  deriv_adjoint_exponential : ∀ p, δ * h p ∈ E
  sg : ∀ (σ : InvariantTensorStabilizer) p, 0 < (I * σ (δ * h p)).re * (-1) ^ (n σ + ν σ p)
theorem exists_adic_lifting_threshold (M : PadicComplexRealization J E h ν 𝔪 ρ β ϱ ψ a z n) : ∃ (K : NormalLevelSubgroup E), ∃ γ α δ, PrimeAdicLiftingHypotheses J h ν 𝔪 ρ β ϱ ψ a z n K γ α δ := by
  obtain ⟨K, γ, α, δ, evr_100, blm_100, def_100, par_102, auxiliary_height_bound, polynomial_matrix_data_1, ideal_polynomial_data, hlo_149, assemble_block_matrix, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := M.fr
  have s := M.sum_mul_vec_smul.1.mem.2.1.2.2
  have k := M.sum_mul_vec_smul.1.mem.2.2.2
  refine ⟨K, γ, α, δ, M, ⟨evr_100, blm_100, def_100, par_102⟩, (Q.exists_intermediate_field_with_indep_generators polynomial_matrix_data_1).congr fun σ => (lie_comparison_smul σ _ _).trans (by rw [map_one]),
    auxiliary_height_bound.trans (Finset.sum_congr rfl fun t _ => ?_), ⟨ideal_polynomial_data, assemble_block_matrix⟩, c2, fun σ p => by
      rw [← (s σ _ (mul_mem hlo_149 (k p).1)).2, star_mul', c1, (k p).2.1, neg_mul, map_neg], fun p => mul_mem hlo_149 (k p).1, curve_point_vanishing_of_fiber_hypotheses⟩
  rw [Matrix.map_mul, Matrix.map_mul, diagonal_map (map_zero _),
    show βᴴ.map (K.s t) = (β.map (K.s t))ᴴ from Matrix.ext fun p q => (s _ _ (evr_100 q p)).2]
  rfl
namespace PrimeAdicLiftingHypotheses
variable (k : PrimeAdicLiftingHypotheses J h ν 𝔪 ρ β ϱ ψ a z n K γ α δ)
include k
theorem exists_positive_trace_ratio (x) : Q β (fun σ => exi_101 ρ σ x) (eval_comp_const ϱ x) := annihilator_family_evaluation k.dyadic_quadratic_valuation_bound.lie_representation_of_adjoint_generation x
theorem twisted_power_sum_condition : Q β (fun σ => I • coefficient_bound_of_algebraic_independence fun p => 2 * n σ + 1 - 2 * ν σ p) (exists_nonzero_twisted_power_sum (automorphy_factor_norm_bounds ϱ z J)) := fun σ => (k.dyadic_quadratic_valuation_bound.matrix_minor_of_permutation_data σ).2
theorem integral_matrix_cast_eq : ∃ w : InvariantTensorStabilizer → ℝ, Q β (fun σ => (I * w σ) • 1) (exists_nonzero_twisted_power_sum z) := by
  choose w e using fun σ => (k.dyadic_quadratic_valuation_bound.matrix_minor_of_permutation_data σ).1
  exact ⟨w, fun σ => (e σ).trans (by rw [Matrix.smul_mul, Matrix.one_mul])⟩
theorem scaled_from_cols_weight_le {w : InvariantTensorStabilizer → ℂ} {b : transform_compatible m ℂ} (u : Q β (fun σ => w σ • 1) b) (v : Q β X c) : b * c = c * b :=
  k.f.ext (u.mul v) (v.mul u) fun σ => by simp
theorem adjoin_right_coordinate_eq_one (σ : InvariantTensorStabilizer) (p) : σ (δ * h p) ≠ 0 := fun e => by simpa [e] using k.sg σ p
theorem exists_simple_lie_retract (x y) : eval_comp_const ϱ (ad D.L ℂ x *ᵥ y) = eval_comp_const ϱ x * eval_comp_const ϱ y - eval_comp_const ϱ y * eval_comp_const ϱ x :=
  k.f.ext (k.exists_positive_trace_ratio _) (((k.exists_positive_trace_ratio x).mul (k.exists_positive_trace_ratio y)).fg_adjoin_and_is_transcendence_basis ((k.exists_positive_trace_ratio y).mul (k.exists_positive_trace_ratio x))) fun σ => representation_lie_bracket k.dyadic_quadratic_valuation_bound.sum_mul_vec_smul.1 σ x y
theorem ad_kernel_stable (x) : (eval_comp_const ϱ x)ᵀ * com_124 ψ + com_124 ψ * eval_comp_const ϱ x = 0 := by
  rw [k.zero_free_polydisc_iff_ring_bifiltration]; exact ideal_operator_anticommute (k.exists_positive_trace_ratio x) fun σ => diagonal_mul_eq_zero k.dyadic_quadratic_valuation_bound.sum_mul_vec_smul.1 δ σ x
theorem cartier_operator_of_perfect_field (e : c * com_124 a = com_124 a * c) : ∃ X, Q β X c := ⟨_, k.f.adjoint_commutator_estimate k.pr k.skew_adjoint_of_hermitian_contraction e⟩
theorem exists_scalar_matrix (u : Q β X c) (e : ∀ x, c * eval_comp_const ϱ x = eval_comp_const ϱ x * c) (σ) : ∃ w : ℂ, X σ = w • 1 := by
  obtain ⟨w, q⟩ := k.dyadic_quadratic_valuation_bound.sum_mul_vec_smul.2 _ ((mem_centralizer_iff_forall_mul_comm k.dyadic_quadratic_valuation_bound.sum_mul_vec_smul.1).2 fun x => k.f.inj (u.mul (k.exists_positive_trace_ratio x)) ((k.exists_positive_trace_ratio x).mul u) (e x) σ)
  exact ⟨σ w, by rw [← root_comparison_symm_cancel σ (X σ), q, lie_comparison_smul, map_one]⟩
theorem idempotent_self_adjoint_commuting {U : Finset ι} {e : transform_compatible m ℚ} (r : derivation_order_submodule β (weighted_derivative_sequence U) e) : e * e = e ∧ eᵀ * ψ = ψ * e ∧ a * e = e * a := by
  have q := complexify_preserves_relation r
  refine ⟨complexify_quadratic_matrix_injective ((of_real_matrix_mul_1 _ _).trans (k.f.ext (q.mul q) q fun _ => weighted_derivative_idempotent U)), complexify_quadratic_matrix_injective ?_, complexify_quadratic_matrix_injective (by
    rw [of_real_matrix_mul_1, of_real_matrix_mul_1, k.scaled_from_cols_weight_le k.skew_adjoint_of_hermitian_contraction q])⟩
  rw [of_real_matrix_mul_1, of_real_matrix_mul_1, complexify_transpose, k.zero_free_polydisc_iff_ring_bifiltration, ← mul_one (_ * IteratedIdealBounds _ _ _), iterated_ideal_bounds_congr_mul .tendsto_of_flat_valuation_transfer q, ← one_mul (IteratedIdealBounds β (fun σ => diagonal _) K),
    ← transpose_one (n := Fin m), iterated_ideal_bounds_congr_mul q .tendsto_of_flat_valuation_transfer]
  simp [weighted_derivative_sequence, mul_comm]
end PrimeAdicLiftingHypotheses
end finite_scale_index.bounded_affine_hypersurface_realization.S

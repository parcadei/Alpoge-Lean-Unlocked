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

theorem flat_bound_of_surjective_tests (R : HermitianLieRepresentation D J E h ν 𝔪 ρ) {Y : InvariantTensorStabilizer → InvolutionPreservingRepresentation ι} (d : δ ≠ 0) (e : ∀ σ τ, (∀ x ∈ E, σ x = τ x) → Y σ = Y τ)
    (b : ∀ σ, lie_comparison_of_root_relations σ.symm (Y σ) ∈ 𝔪) (s : ∀ σ, (Y (disjoint_average_norm_dist_bounds σ))ᵀ * (diagonal fun p => σ (δ * h p)) +
      (diagonal fun p => σ (δ * h p)) * Y σ = 0) : ∃ x, ∀ σ, exi_101 ρ σ x = Y σ := by
  have cm := R.mem.2.1
  have := cm.1
  obtain ⟨F, _, hF⟩ := exists_real_subfield E
  obtain ⟨K⟩ := nonempty_normal_level_subgroup F
  choose x u v using fun σ => R.lift _ (b σ)
  refine ⟨∑ t, K.s t ∘ x (K.s t), fun σ => ?_⟩
  obtain ⟨t, a⟩ := K.local_orbit_comparison σ
  have c : ∀ σ τ x, (∀ x ∈ E, σ x = τ x) → exi_101 ρ σ x = exi_101 ρ τ x := fun σ τ x k => by simp only [tensor_transform_eq_basis_sum, matrix_map_eq_of_agree_on_entries (R.exists_uniform_residue_bound _) k]
  have y : exi_101 ρ (K.s t) (K.s t ∘ x (K.s t)) = Y (K.s t) := by rw [exi_101, symm_comp_cancel, u, root_comparison_symm_cancel]
  rw [show exi_101 ρ σ _ = ∑ t, exi_101 ρ σ (K.s t ∘ x (K.s t)) by
    simp only [tensor_transform_eq_basis_sum, Finset.sum_apply, Finset.sum_smul]; exact Finset.sum_comm, Finset.sum_eq_single
    (f := fun t => exi_101 ρ σ (K.s t ∘ x (K.s t))) t (fun t' _ n =>
      (congrArg (lie_comparison_of_root_relations σ) ((v _ ((K.s t').trans σ.symm)).resolve_left fun k => n (NormalLevelSubgroup.paired_splitting_comparison fun w m =>
        (σ.symm_apply_eq.1 (k w ((hF w).1 m).1 ((hF w).1 m).2)).trans (a w m)))).trans (map_zero _)) (by simp)]
  rcases PadicComplexValuation.exists_rescaled_parameter_bounds (σ := K.s t) (ρ := σ) cm fun b u v => (a b ((hF b).2 ⟨u, v⟩)).symm with k | k
  · rw [c _ _ _ k, e _ _ k, y]
  · rw [c σ (disjoint_average_norm_dist_bounds (K.s t)) _ k, e σ (disjoint_average_norm_dist_bounds (K.s t)) k]
    have := add_right_cancel ((y ▸ diagonal_mul_eq_zero R δ (K.s t) (K.s t ∘ x (K.s t))).trans (s (K.s t)).symm)
    refine Matrix.ext fun p q => mul_right_cancel₀ ((K.s t).map_ne_zero_iff.2 (mul_ne_zero d (R.mem.2.2.2 p).2.2)) ?_
    simpa only [mul_diagonal, transpose_apply] using congrFun₂ this q p
section
variable (k : PrimeAdicLiftingHypotheses J h ν 𝔪 ρ β ϱ ψ a z n K γ α δ) {H : IsHypersurfacePresentation} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {J' : complex_coordinate_condition H.n ℝ} {h_arg_1812 : Submodule ℂ (InvolutionPreservingRepresentation ι)}
  (R : HermitianLieRepresentation H J' E h ν h_arg_1812 (ρ ∘ₗ (com_124 φ).mulVecLin))
include k
theorem quadratic_sub_le (x) : Q β (fun σ => exi_101 (ρ ∘ₗ (com_124 φ).mulVecLin) σ x) (eval_comp_const ϱ (com_124 φ *ᵥ x)) := (k.exists_positive_trace_ratio _).congr fun σ => by
  rw [exi_101, exi_101, automorphism_mul_vec_rational]; rfl
theorem induction_on_action_representatives (u : Q β X c) {P : InvariantTensorStabilizer → InvolutionPreservingRepresentation ι → Prop} (e : ∀ σ τ Y, (∀ x ∈ E, σ x = τ x) → P τ Y → P σ Y)
    (b : ∀ t, P (K.s t) (X (K.s t))) (σ) : P σ (X σ) := by
  obtain ⟨t, d⟩ := K.local_orbit_comparison σ
  rw [k.f.eval_sum_elim_eq_algebra_map_mul u, matrix_map_eq_of_agree_on_entries k.f.combine_algebra_blocks d, matrix_map_eq_of_agree_on_entries k.f.scaled_observable_preserves_invariant_tensors d, ← k.f.eval_sum_elim_eq_algebra_map_mul u]
  exact e _ _ _ d (b t)
include R
theorem commute_map_rational_linear (b : c ∈ com_120 ϱ a φ) : ∃ X, Q β X c ∧ ∀ σ, FilteredCoefficientConditions h_arg_1812 (lie_comparison_of_root_relations σ.symm (X σ)) :=
  (k.cartier_operator_of_perfect_field b.1).imp fun _ q => ⟨q, fun σ => (mem_centralizer_iff_forall_mul_comm R).2 fun x => k.f.inj (q.mul (quadratic_sub_le k x)) ((quadratic_sub_le k x).mul q) (b.2 x) σ⟩
theorem mem_compatible_matrix_locus (q : Q β X c) (b : ∀ t, FilteredCoefficientConditions h_arg_1812 (lie_comparison_of_root_relations (K.s t).symm (X (K.s t)))) : c ∈ com_120 ϱ a φ :=
  ⟨(k.scaled_from_cols_weight_le k.skew_adjoint_of_hermitian_contraction q).symm, fun x => k.f.ext' (q.mul (quadratic_sub_le k x)) ((quadratic_sub_le k x).mul q) fun t => (mem_centralizer_iff_forall_mul_comm R).1 (b t) x⟩
theorem exists_spanning_field_generators {G : transform_compatible m ℂ} (q : Q β X G) (s : Gᵀ * com_124 ψ * G = com_124 ψ)
    (b : ∀ t, ∃ G', G' * lie_comparison_of_root_relations (K.s t).symm (X (K.s t)) = 1 ∧ ∀ Y ∈ h_arg_1812, lie_comparison_of_root_relations (K.s t).symm (X (K.s t)) * Y * G' ∈ h_arg_1812) (x) :
    ∃ x', G * eval_comp_const ϱ (com_124 φ *ᵥ x) = eval_comp_const ϱ (com_124 φ *ᵥ x') * G := by
  choose W evr_100 blm_100 using b
  obtain ⟨G', X', q', e⟩ := k.f.definable_exists_bounded_pairs fun t => lie_comparison_of_root_relations (K.s t) (W t)
  have i := k.f.ext' (q'.mul q) .tendsto_of_flat_valuation_transfer fun t => by simpa only [map_mul, root_comparison_symm_cancel, map_one, e] using congrArg (lie_comparison_of_root_relations (K.s t)) (evr_100 t)
  have i' := mul_eq_one_comm.1 i
  have it := congrArg transpose i'
  have u := (q.mul (quadratic_sub_le k (φ := φ) x)).mul q'
  have w := k.ad_kernel_stable (com_124 φ *ᵥ x)
  rw [transpose_mul, transpose_one] at it
  have y : (G * eval_comp_const ϱ (com_124 φ *ᵥ x) * G')ᵀ * com_124 ψ * 1 + 1ᵀ * com_124 ψ * (G * eval_comp_const ϱ (com_124 φ *ᵥ x) * G') = IteratedIdealBounds β (fun _ => 0) K := by
    rw [transpose_mul, transpose_mul, transpose_one, show IteratedIdealBounds β (fun _ => 0) K = 0 by simp [IteratedIdealBounds]]
    generalize eval_comp_const ϱ (com_124 φ *ᵥ x) = r at w
    linear_combination (norm := noncomm_ring) G'ᵀ * w * G' + G'ᵀ * rᵀ * s * G' - G'ᵀ * rᵀ * Gᵀ * com_124 ψ * i' + G'ᵀ * s * r * G' -
      it * com_124 ψ * G * r * G'
  rw [k.zero_free_polydisc_iff_ring_bifiltration, iterated_ideal_bounds_congr_mul .tendsto_of_flat_valuation_transfer u, iterated_ideal_bounds_congr_mul u .tendsto_of_flat_valuation_transfer, ideal_operator_add] at y
  have cg : ∀ σ τ : InvariantTensorStabilizer, (∀ x ∈ E, σ x = τ x) → _ = _ := fun σ τ d => (k.f.eval_sum_elim_eq_algebra_map_mul u σ).trans ((by
    rw [matrix_map_eq_of_agree_on_entries k.f.combine_algebra_blocks d, matrix_map_eq_of_agree_on_entries k.f.scaled_observable_preserves_invariant_tensors d] : _ = _).trans (k.f.eval_sum_elim_eq_algebra_map_mul u τ).symm)
  have := index_nonempty_2 R
  refine (flat_bound_of_surjective_tests R (δ := δ) (left_ne_zero_of_mul (k.adjoin_right_coordinate_eq_one (.refl ℂ) (Classical.arbitrary ι))) cg (induction_on_action_representatives k u
    (P := fun σ Y => lie_comparison_of_root_relations σ.symm Y ∈ h_arg_1812) (fun σ τ Y d y => ?_) fun t => by
      simpa only [map_mul, e, exi_101, reindex_symm_reindex_1] using blm_100 t _ (R.ran _)) fun σ => ?_).imp fun x' v => by
    rw [k.f.ext (quadratic_sub_le k x') u v, mul_assoc _ G', i, mul_one]
  · obtain ⟨w, y, -⟩ := R.lift _ y
    rw [← root_comparison_symm_cancel τ Y, ← y, ← symm_comp_cancel τ w, ← exi_101, tensor_transform_eq_basis_sum]
    simp only [← matrix_map_eq_of_agree_on_entries (R.exists_uniform_residue_bound _) d, ← tensor_transform_eq_basis_sum]
    rw [exi_101, reindex_symm_reindex_1]; exact R.ran _
  · obtain ⟨t, d⟩ := K.local_orbit_comparison σ
    have := congrArg (fun Y => (γ.map (K.s t))ᴴ * Y * γ.map (K.s t)) y
    rw [cg _ _ d, cg (disjoint_average_norm_dist_bounds σ) (disjoint_average_norm_dist_bounds (K.s t)) fun x m => congrArg star (d x m), funext fun p => d _ (k.deriv_adjoint_exponential p)]
    simpa only [k.f.recover_by_conjugation, mul_one, transpose_one, one_mul] using this
variable {U : Finset ι} {e g : transform_compatible m ℂ} (q : Q β (fun _ => weighted_derivative_sequence U) e)
include q
theorem compressed_matrix_commutes (u : ∀ σ C, FilteredCoefficientConditions h_arg_1812 C → weighted_derivative_sequence U * C * weighted_derivative_sequence U * coefficient_bound_of_algebraic_independence (ν σ) = coefficient_bound_of_algebraic_independence (ν σ) * (weighted_derivative_sequence U * C * weighted_derivative_sequence U)) (y : c ∈ com_120 ϱ a φ) :
    e * c * e * eval_comp_const ϱ (block_mem_lie_algebra_iff J) = eval_comp_const ϱ (block_mem_lie_algebra_iff J) * (e * c * e) := by
  obtain ⟨w, integral_matrix_cast_eq⟩ := k.integral_matrix_cast_eq
  obtain ⟨X, v, y⟩ := commute_map_rational_linear k R y
  replace v := (q.mul v).mul q
  have b := k.f.ext (v.mul k.twisted_power_sum_condition) (k.twisted_power_sum_condition.mul v) fun σ => by
    have := congrArg (lie_comparison_of_root_relations σ) (u σ _ (y σ))
    simp only [map_mul, root_comparison_symm_cancel, weighted_derivative_invariant, stabilizer_fixes_coefficient_bound] at this
    generalize weighted_derivative_sequence U * X σ * weighted_derivative_sequence U = Y at this
    ext p p'
    replace this := congrFun₂ this p p'
    simp only [coefficient_bound_of_algebraic_independence, ← diagonal_smul, mul_diagonal, diagonal_mul, Pi.smul_apply, smul_eq_mul] at this ⊢
    push_cast; linear_combination -2 * I * this
  rw [automorphy_factor_norm_bounds, two_smul, map_add, map_add, prescribed_exponents_sum, mul_add, add_mul, k.scaled_from_cols_weight_le integral_matrix_cast_eq v, add_left_inj, mul_add, add_mul, ← two_smul ℂ,
    ← two_smul ℂ] at b
  exact smul_right_injective _ two_ne_zero b
theorem transported_matrix_product_identity (v : Q β X g) (s : ∀ c ∈ com_120 ϱ a φ, e * c * e * g = g * (e * c * e)) (t C) (y : FilteredCoefficientConditions h_arg_1812 C) :
    weighted_derivative_sequence U * C * weighted_derivative_sequence U * lie_comparison_of_root_relations (K.s t).symm (X (K.s t)) = lie_comparison_of_root_relations (K.s t).symm (X (K.s t)) * (weighted_derivative_sequence U * C * weighted_derivative_sequence U) := by
  obtain ⟨c, X', v', b⟩ := k.f.definable_exists_bounded_pairs (Pi.single t (lie_comparison_of_root_relations (K.s t) C))
  have := s c (mem_compatible_matrix_locus k R v' fun t' => by
    rw [b]
    obtain rfl | d := eq_or_ne t' t
    · rwa [Pi.single_eq_same, reindex_symm_reindex_1]
    · rw [Pi.single_eq_of_ne d, map_zero]; exact fun _ _ => by rw [zero_mul, mul_zero])
  replace v' := (q.mul v').mul q
  simpa only [map_mul, b, Pi.single_eq_same, reindex_symm_reindex_1, weighted_derivative_invariant] using congrArg (lie_comparison_of_root_relations (K.s t).symm)
    (k.f.inj (v'.mul v) (v.mul v') this (K.s t))
omit R in
theorem exists_solution_of_commutation_relations (s2 : g * (1 - e) = 1 - e) (s : ∀ c ∈ com_120 ϱ a φ, e * c * e * g = g * (e * c * e)) : ∃ X, Q β X g := by
  have e1 := k.f.ext (q.mul q) q fun _ => weighted_derivative_idempotent U
  have spe_100 := k.scaled_from_cols_weight_le k.skew_adjoint_of_hermitian_contraction q
  have c1 := s 1 ⟨by rw [one_mul, mul_one], fun _ => by rw [one_mul, mul_one]⟩
  have c2 := s _ ⟨rfl, fun x => k.scaled_from_cols_weight_le k.skew_adjoint_of_hermitian_contraction (k.exists_positive_trace_ratio _)⟩
  rw [mul_one, e1] at c1
  rw [mul_assoc e, spe_100, ← mul_assoc e, e1] at c2
  exact k.cartier_operator_of_perfect_field (by linear_combination (norm := noncomm_ring) s2 * com_124 a - com_124 a * s2 - c2 + com_124 a * c1 - spe_100 * g + spe_100)
omit R q in
theorem transport_determinant_one (v : Q β X g) (s : ∀ p ∈ Algebra.adjoin ℂ {com_124 a}, p * p = p → (1 - p + p * g).det = 1) (t) :
    (lie_comparison_of_root_relations (K.s t).symm (X (K.s t))).det = 1 := by
  obtain ⟨p, b⟩ := k.f.map_pow_and_aeval_of_map_mul_right k.pr k.skew_adjoint_of_hermitian_contraction (k.f.mk' (c := γ.map (K.s t) * β.map (K.s t)) fun t' => ⟨if t' = t then 1 else 0, by
    rw [← Matrix.mul_assoc, k.f.definable_vector_combination]; split_ifs with d <;> simp [d]⟩) fun t' => ⟨if t' = t then 1 else 0, by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (β.map _), k.f.definable_vector_combination, k.f.definable_vector_combination]; split_ifs <;> simp_all⟩
  have := s _ (by rw [b]; exact Polynomial.aeval_mem_adjoin_singleton ℂ _) (show γ.map (K.s t) * β.map (K.s t) * _ = _ by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (β.map _), k.f.tendsto_of_flat_valuation_transfer, Matrix.one_mul])
  rw [k.f.det v] at this
  exact ((K.s t).symm.toRingHom.map_det (X (K.s t))).symm.trans (by rw [this, map_one])
omit q in
theorem equivariant_diagonal_form_comparison {G : transform_compatible m ℂ} {Γ : InvolutionPreservingRepresentation ι → InvolutionPreservingRepresentation ι} (v : Q β X g) (h_loc_13291 : Q β (fun σ => Γ (X σ)) G) (s : gᵀ * com_124 ψ * g = com_124 ψ)
    (o : ∀ (σ : InvariantTensorStabilizer) Y, Γ (lie_comparison_of_root_relations σ Y) = lie_comparison_of_root_relations σ (Γ Y)) (y : ∀ t g', g'ᵀ * diagonal h * lie_comparison_of_root_relations (K.s t).symm (X (K.s t)) = diagonal h →
      (Γ g')ᵀ * diagonal h * lie_comparison_of_root_relations (K.s t).symm (Γ (X (K.s t))) = diagonal h) : Gᵀ * com_124 ψ * G = com_124 ψ := by
  rw [k.zero_free_polydisc_iff_ring_bifiltration, iterated_ideal_bounds_congr_mul v v] at s
  rw [k.zero_free_polydisc_iff_ring_bifiltration, iterated_ideal_bounds_congr_mul h_loc_13291 h_loc_13291]
  refine Finset.sum_congr rfl fun t _ => congrArg (fun Y : InvolutionPreservingRepresentation ι => (β.map (K.s t))ᴴ * Y * β.map (K.s t)) ?_
  have b := congrArg (fun Y => (γ.map (K.s t))ᴴ * Y * γ.map (K.s t)) s
  have d : (diagonal fun p => K.s t (δ * h p)) = K.s t δ • lie_comparison_of_root_relations (K.s t) (diagonal h) := by
    rw [map_lie_diagonal, ← diagonal_smul]; exact congrArg _ (funext fun p => map_mul _ _ _)
  have := index_nonempty_2 R
  have tr : ∀ (σ : InvariantTensorStabilizer) (Y : InvolutionPreservingRepresentation ι), lie_comparison_of_root_relations σ Yᵀ = (lie_comparison_of_root_relations σ Y)ᵀ := fun _ _ => rfl
  simp only [k.f.recover_by_conjugation, d, mul_smul_comm, smul_mul_assoc] at b ⊢
  have := congrArg (lie_comparison_of_root_relations (K.s t)) (y t (lie_comparison_of_root_relations (K.s t).symm (X (disjoint_average_norm_dist_bounds (K.s t)))) (by
    simpa only [map_mul, reindex_symm_reindex_1, tr] using congrArg (lie_comparison_of_root_relations (K.s t).symm) (smul_right_injective _ (left_ne_zero_of_mul
      ((map_mul _ _ _).symm.trans_ne (k.adjoin_right_coordinate_eq_one (K.s t) (Classical.arbitrary ι)))) b)))
  simp only [o, map_mul, tr, root_comparison_symm_cancel] at this
  rw [this]
end
theorem map_matrix_polynomial_eval (σ : InvariantTensorStabilizer) (Ψ : Matrix ι ι (MvPolynomial (ι × ι) ℤ)) (Y : InvolutionPreservingRepresentation ι) :
    Ψ.map (MvPolynomial.aeval fun i => Y.map σ i.1 i.2) = (Ψ.map (MvPolynomial.aeval fun i => Y i.1 i.2)).map σ := by
  ext p q
  simpa only [Matrix.map_apply, RingHom.coe_coe] using (polynomial_intertwine_of_linear (σ : ℂ →+* ℂ) (fun i => Y i.1 i.2) (Ψ p q)).symm
theorem exists_universal_support_polynomial : parabolic_automorphism_condition_1 := fun D J E ι _ _ h ν 𝔪 ρ m β ϱ ψ a z n M H H' φ φ' J' invariant_pair_approx h_arg_1812 h_arg_5762 U U' e R' R u r => by
  obtain ⟨K, γ, α, δ, k⟩ := exists_adic_lifting_threshold M
  obtain ⟨e', (r' : derivation_order_submodule β _ e')⟩ := k.f.exists_rational_intertwiner (weighted_derivative_matrix_condition U')
  have q := complexify_preserves_relation r'
  obtain ⟨e1, e2, -⟩ := k.idempotent_self_adjoint_commuting r'
  obtain ⟨u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4⟩ := u.sub
  obtain ⟨h_loc_7115, symmetric_shear_conjugation⟩ := u.ext
  obtain ⟨Ψ, hΨ⟩ := k.f.exists_polynomial_matrix_transport h_loc_7115
  extract_lets Γ at symmetric_shear_conjugation
  replace hΨ : ∀ g X, Q β X g → Q β (fun σ => Γ (X σ)) (Ψ.map (MvPolynomial.aeval fun i => g i.1 i.2)) := hΨ
  have o : ∀ (σ : InvariantTensorStabilizer) Y, Γ (lie_comparison_of_root_relations σ Y) = lie_comparison_of_root_relations σ (Γ Y) := fun σ Y => by simp only [Γ, ← tensor_map_eq_lie_comparison, map_matrix_polynomial_eval]
  clear_value Γ
  refine ⟨e', complexify_quadratic_matrix_injective ((of_real_matrix_mul_1 _ _).trans (k.f.ext (q.mul (complexify_preserves_relation r)) q fun _ => ?_)), fun b y => ?_, ⟨e1, e2, mem_compatible_matrix_locus k R q fun t => by
    rwa [weighted_derivative_invariant], fun x y => R.inj x fun σ => u4 _ (R.ran _) ?_⟩, fun c => compressed_matrix_commutes k R q u.iso, Ψ, fun g G hG s1 s2 mul_vec_eq_zero_of_det_ne_zero determinant_product_equations_of_pos det_102 => ?_⟩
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

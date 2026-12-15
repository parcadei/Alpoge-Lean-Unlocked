import P.ExistsQuarticDuplicationMatrix_M87029

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.fib_100.int_102
open Matrix Module finite_scale_index.L finite_scale_index.IsHypersurfacePresentation

theorem analytic_polynomial_condition_holds_2 : intermediate_field_of_joint_weight_filtration := by
  intro lie_normalizer_reduction_1 m0 k transcendence_basis_specialization_step conjugate_witt_matrix_relation sp hx pc transfer_invariant_valuation_predicate finite_criterion_of_specialization rc D D' C C' σ α y y' y'' u v h m m'
  obtain ⟨U, c, c', t⟩ := (sp D).1
  obtain ⟨a, a', -, eventually_one_le_weighted_norm_sq, -⟩ := C.wf _ _ _ _ m
  obtain ⟨b, b', -⟩ := C'.wf _ _ _ _ m'
  have ho := fun x => finite_criterion_of_specialization D' (graded_matrix_ring C') σ _ _ v x (pc D' D' C' C') m'
  obtain ⟨β, lie_hom_of_commutator, -, li, coeff_add_2, z, r⟩ := exists_quartic_duplication_matrix (T := graded_matrix_ring C) (T' := graded_matrix_ring C') m0 conjugate_witt_matrix_relation hx transfer_invariant_valuation_predicate (pc D D' C C') h m m' c c' t fun x p =>
    (ho _ (centralizes_map h.1 ((c' x).1 p y a))).imp fun _ => And.right
  obtain ⟨v', w, -⟩ := (m0 D' (graded_matrix_ring C') σ _ _ v m').1
  have d := ((lie_normalizer_reduction_1 D U y).2 (t y a).1).2.1
  have im : ∀ (γ : InvolutionPreservingRepresentation D'.n D.n ℚ), ∀ x ∈ D.X, exists_positive_trace_ratio γ *ᵥ x ∈ derivation_residue_set (U.map γ.mulVecLin) := fun γ x p => by
    rw [map_mem_of_generators_mem]; exact ⟨x, (t x p).2.1, rfl⟩
  have c1 : FinitePrefixPermutation v (U.map α.mulVecLin) (U.map β.mulVecLin) := finite_prefix_permutation_of_congruence w.c (by
    rintro _ ⟨x, p, rfl⟩
    rw [mulVecLin_apply, ← skew_adjoint_equivariant, mulVec_mulVec, (scaled_compatibility_iff_intertwines eventually_one_le_weighted_norm_sq w.c).1 li, ← mulVec_mulVec]
    exact mul_vec_mem_degree_bound (fun z q => Submodule.mem_map_of_mem q) ((prefix_permutation_iff eventually_one_le_weighted_norm_sq).1 coeff_add_2 _ (mem_scalar_extension_iff.2 p)))
  let W := LinearMap.ker (toBilin' (scaled_mul_mem_filtration D'.L ℝ) y'')
  have c2 := (transcendence_basis_specialization_step D' v v' w).2.1 (D'.exists_common_valuation_denominator (U.map α.mulVecLin)) ((W.restrictScalars ℚ).comap
      ((Algebra.linearMap ℚ ℝ).compLeft _)) fun x p => by
    have q : centralizes_rational_vector D' (exists_positive_trace_ratio α *ᵥ y) x := mem_centralizer_iff_ad_mul_vec_eq_zero.1 (rational_cast_mem_real_span p) _ (im α y a)
    obtain ⟨x', -, l⟩ := ho x q
    have := rc D' C' σ (exists_positive_trace_ratio α *ᵥ y) _ v x x' m' q l
    rw [((sp D').2 _ b).2.2 _ (closure_stable_under_linear_image h.1 d) _ (im α y a) _ (rational_cast_mem_real_span p), Complex.ofReal_zero, mul_zero, map_zero] at this
    exact ⟨x', (toBilin'_apply' _ _ _).trans (Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left
      Complex.I_ne_zero)), l⟩
  have curve_point_vanishing_of_fiber_hypotheses : derivation_residue_set (D'.exists_common_valuation_denominator (U.map β.mulVecLin)) ≤ W := mul_vec_mem_of_generators.2 fun x p => by
    have := (prefix_permutation_iff w.c).1 c2 _ ((prefix_permutation_iff w.symm.c).1 (k D' v v' w _ _ c1).2.2.2.1 _ (mem_scalar_extension_iff.2 p))
    rwa [w.exists_uniform_adjoint_residual_bound, mem_scalar_extension_iff] at this
  have zc : y'' - exists_positive_trace_ratio β *ᵥ y' ∈ derivation_residue_set (D'.exists_common_valuation_denominator (U.map β.mulVecLin)) := mem_centralizer_iff_ad_mul_vec_eq_zero.2 fun x p => by
    rw [ad_mul_vec_eq_neg_swap, neg_eq_zero]
    exact ad_mem_of_mem_derivation_residue (W := ⊥) (by rintro _ ⟨x, p, rfl⟩; exact z x p) x p
  have e : y'' = exists_positive_trace_ratio β *ᵥ y' := sub_eq_zero.1 (((sp D').2 _ b').2.1 _ (by
    have := ad_mul_vec_self_1 (L := D'.L) (y'' - exists_positive_trace_ratio β *ᵥ y')
    rwa [ad_sub_1, sub_mulVec, mem_centralizer_iff_ad_mul_vec_eq_zero.1 zc _ (im β y' a'), sub_zero] at this) (by
    rw [killing_pairing_ne_zero, sub_dotProduct, ← toBilin'_apply', curve_point_vanishing_of_fiber_hypotheses zc]
    exact (sub_eq_zero.2 (((sp D').2 _ b).2.2 _ (closure_stable_under_linear_image lie_hom_of_commutator d) _ (im β y' a') _ zc).symm).ge))
  exact ⟨β, (r e).1, li, e⟩

end finite_scale_index.fib_100.int_102

import P.InvolutionPreservingRepresentation_M54188
import P.LieWordBoundOfInjectiveSumElim_M63997

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.MatrixSubmodules_5
open Matrix finite_scale_index.Z.Ari_100 differential_independence_3
open finite_scale_index.fib_100 (generated_le_of_subset inverse_action_action)
open finite_scale_index.analytic_on_complex_ball.P (matrix_mul_action_eq_comp_apply one_matrix_action)
open finite_scale_index.H (aeval_preserves_congruence)
open W (aeval_eq_zero_iff_of_prime_relation)
open SiegelGeometry.F (exists_valuation_comparison_family)
variable {D D₁ : IsHypersurfacePresentation} {ι : ThetaOrbitSeparation D D₁} {s M : ℕ} {τ : Fin s → transform_compatible D₁.n ℚ} {x y : complex_coordinate_condition D.n ℝ}
def exists_simple_lie_algebra_realization (ι : ThetaOrbitSeparation D D₁) (τ : Fin s → transform_compatible D₁.n ℚ) : RootCorootAxioms D.n := (fixes_complex_span τ).comap ι.mulVecLin
theorem fixed_of_equivariant_map : y ∈ derivation_residue_set (exists_simple_lie_algebra_realization ι τ) ↔ ∀ j, aeval_preserves_congruence D₁ (τ j) (aeval_eq_zero_iff_of_prime_relation ι y) = aeval_eq_zero_iff_of_prime_relation ι y := by
  rw [← mem_fixed_space_iff, L.mem_real_span_of_rational_duals, L.mem_real_span_of_rational_duals]
  refine forall_congr' fun φ => ?_
  rw [show φ ∘ aeval_eq_zero_iff_of_prime_relation ι y = ι *ᵥ (φ ∘ y) from funext fun i => by simp [aeval_eq_zero_iff_of_prime_relation, mulVec, dotProduct, ← Rat.smul_def]]
  rfl
theorem affine_lie_morphism_of_torsion_fixed (b : ∀ a, ι * ad D.L ℚ a = ad D₁.L ℚ (ι *ᵥ a) * ι) (i : ∀ j, D₁.OrderedFamilyIso D₁ (τ j)) (m : x ∈ D.X) (m₁ : aeval_eq_zero_iff_of_prime_relation ι x ∈ D₁.X)
    (h : ∀ j, aeval_preserves_congruence D₁ (τ j) (aeval_eq_zero_iff_of_prime_relation ι x) = aeval_eq_zero_iff_of_prime_relation ι x) :
    D.SmallRangeSequence (exists_simple_lie_algebra_realization ι τ) x ∧ D.analytic_sequence_of_auxiliary_hypotheses (exists_simple_lie_algebra_realization ι τ) x = {y ∈ D.X | ∀ j, aeval_preserves_congruence D₁ (τ j) (aeval_eq_zero_iff_of_prime_relation ι y) = aeval_eq_zero_iff_of_prime_relation ι y} :=
  ⟨⟨m, fun v a v' a' => show ι *ᵥ ad D.L ℚ v *ᵥ v' ∈ fixes_complex_span τ by
    rw [mulVec_mulVec, b, ← mulVec_mulVec]; exact (small_range_of_fixed_family i m₁ h).2.1 _ a _ a', fixed_of_equivariant_map.2 h⟩,
    Set.ext fun _ => and_congr_right fun _ => (Submodule.sub_mem_iff_left _ (fixed_of_equivariant_map.2 h)).trans fixed_of_equivariant_map⟩
theorem successor_field_condition (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (ch : holds_after_finite_extension.differential_continuity_condition_36) (bounded_aeval_int : absolute_value_hypothesis) (al : alg_of_size_of_invariant_siegel_quot) (ad_mul_vec_eq_inclusion_mul_ad_mul_projection : SiegelGeometry.F.prime_level_subgroup_1) (p2 : SiegelGeometry.F.BinaryPolynomial_1) (S : DerivationEmbeddingInvariance) : even_theta_compatibility_8 S := by
  intro exists_rational_intertwiner_of_weight_vanishing ta re exists_common_pullback_ring D cr
  have is_term_sum : W.valuative_differential_condition D := let ⟨_, _, _, _, _, _, _, _, d⟩ := cr; d.cut.exists_limit_polynomial_system.1
  obtain ⟨n, c₁, ta⟩ := ta D is_term_sum
  obtain ⟨c₂, r, z, exists_rational_intertwiner_of_weight_vanishing⟩ := exists_rational_intertwiner_of_weight_vanishing D cr (n + D.n)
  obtain ⟨w₀, E₀, -⟩ := (exists_rational_intertwiner_of_weight_vanishing D 1 ((scaled_mul_mem_filtration D.L ℤ).det.natAbs + 3) 3 is_term_sum (by omega) ⟨⟨1, one_pos, by omega, fun i j => by
    rw [one_apply]; split_ifs <;> rfl⟩, rank_one.trans (Fintype.card_fin _), fun x => by simp, fun y m => Set.mem_of_eq_of_mem (one_action_eq y) m, by
    push_cast; omega, fun v _ => Submodule.subset_span ⟨1, v, fun _ => by simp, by simp⟩⟩ three_pos dvd_rfl (by omega)).1
  generalize ((scaled_mul_mem_filtration D.L ℤ).det.natAbs + 3 + 2) ^ c₂ = Δ at E₀
  refine ⟨Δ + (3 + c₁ * 2) * D.n ^ 2 + (2 * n * w₀ + (c₁ + 3) * c₂) * W.differential_anticommutes_with_action D ^ 2, fun y U B M₀ a d homogeneous_relation_matrix m0 ad_cube_apply_eq_ad_apply => ?_⟩
  obtain ⟨D₁, ι, X, N, s, τ, s₁, n₁, eval_eq_zero_of_aeval_eq_zero_of_indep, sz, is_compatible_lie_extension, ht, hU, ex⟩ := ta y U B a d homogeneous_relation_matrix
  obtain rfl : U = exists_simple_lie_algebra_realization ι τ := Submodule.ext fun v => (hU v).trans mem_stabilizer_of_le.symm
  obtain ⟨w, E, -⟩ := (exists_rational_intertwiner_of_weight_vanishing D₁ ι (X + 3) 3 s₁ (by omega) ⟨eval_eq_zero_of_aeval_eq_zero_of_indep.1.imp fun _ p => ⟨p.1, by omega, p.2.2⟩, eval_eq_zero_of_aeval_eq_zero_of_indep.2.1, eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.1, eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.2.1,
    eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.2.2.1.trans (by push_cast; omega), eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.2.2.2⟩ three_pos dvd_rfl (by omega)).1
  obtain ⟨e, j, e0, en, eventually_eq_of_equal_invariants, re⟩ := re D D₁ ι X X is_term_sum s₁ eval_eq_zero_of_aeval_eq_zero_of_indep
  obtain ⟨c, -⟩ := ch D₁
  obtain ⟨M, hM⟩ : ∃ M, M = 3 * N ^ 2 * M₀ := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; positivity
  have lie_word_functional_list : 3 ∣ M := hM ▸ ad_cube_apply_eq_ad_apply.mul_left _
  obtain ⟨_, θ, 𝒯, b⟩ := bounded_aeval_int D M M0 lie_word_functional_list
  obtain ⟨K, G⟩ := exists_projective_graded_generators b
  have A := al D M _ θ 𝒯 M0 lie_word_functional_list b
  have I := fun j => ordered_family_iso_of_lift (ht j).2.2.1.isUnit (ht j).1.1 (ht j).1.2
  have l : ∀ j, ∀ γ ∈ D₁.norm_kronecker_eq_mul M, ∃ β ∈ D₁.norm_kronecker_eq_mul 3, τ j * inv_height_bound_iff_mul_mem γ = inv_height_bound_iff_mul_mem β * τ j := fun j γ g => by
    obtain ⟨P, P', p, p'⟩ := (ht j).2.2.2
    obtain ⟨S, s1, s2⟩ := affine_relation_arithmetic_action (I j) ⟨_, p.trans (Nat.cast_smul_eq_nsmul _ _ _)⟩ ⟨_, p'.trans (Nat.cast_smul_eq_nsmul _ _ _)⟩
      ⟨_, hM⟩ (exists_entry_sub_one_eq_mul g)
    obtain ⟨β, evr_100, blm_100⟩ := exists_witness_of_equiv_pullbacks (ordered_family_iso_mul_1 (ordered_family_iso_mul_1 (I j) (congruence_subgroup_decomposition g)) (ordered_family_iso_inv (I j))) s1 s2
    exact ⟨β, evr_100, by rw [blm_100, nonsing_inv_mul_cancel_right _ _ (is_unit_det_of_ordered_family_iso (I j))]⟩
  obtain ⟨T, u, v⟩ := exists_equations_for_integral_candidates I l cn c E lie_word_functional_list
  have im := eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.2.1
  have up : ∀ β ∈ D.norm_kronecker_eq_mul M, ∃ β₁ ∈ D₁.norm_kronecker_eq_mul 3, (∀ x, aeval_eq_zero_iff_of_prime_relation ι (arithmeticAction_1 β x) = arithmeticAction_1 β₁ (aeval_eq_zero_iff_of_prime_relation ι x)) ∧ ∀ j, ∃ ε ∈ D₁.norm_kronecker_eq_mul 3, ∀ x,
      aeval_preserves_congruence D₁ (τ j) (arithmeticAction_1 β₁ x) = arithmeticAction_1 ε (aeval_preserves_congruence D₁ (τ j) x) := fun β g => by
    obtain ⟨β₁, p, q⟩ := ex M M0 lie_word_functional_list β g
    refine ⟨β₁, generated_le_of_subset lie_word_functional_list p, fun x => ?_, fun j => (l j β₁ p).imp fun ε t => ⟨t.1, fun x => ?_⟩⟩
    · rw [← eval_mul_arithmetic_action, ← eval_mul_arithmetic_action]
      exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x) ((L.matrix_transform_mul_1 _ _).symm.trans ((congrArg exists_positive_trace_ratio q).trans (L.matrix_transform_mul_1 _ _)))).trans
        (mulVec_mulVec _ _ _).symm)
    · rw [← eval_mul_arithmetic_action, ← eval_mul_arithmetic_action, ← paired_matrix_action_mul, t.2, paired_matrix_action_mul]
  have h := fixed_of_equivariant_map.1 a.2.2
  have ws := (affine_lie_morphism_of_torsion_fixed eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.1 I a.1 (im y a.1) h).2
  have finite_type_countable_fibre_relations : ∀ x, x ∈ {x ∈ D.X | ∀ f ∈ (fun f x => j x ^ (w + w) * f (aeval_eq_zero_iff_of_prime_relation ι x)) '' T, f x = 0} ↔ x ∈ D.X ∧ aeval_eq_zero_iff_of_prime_relation ι x ∈ integral_matrix_candidates τ := fun x =>
    and_congr_right fun m => by
      rw [← v, Set.forall_mem_image]
      exact ⟨fun p => ⟨im x m, fun f q => (mul_eq_zero.1 (p q)).resolve_left (pow_ne_zero _ (eventually_eq_of_equal_invariants x m))⟩,
        fun p f q => mul_eq_zero_of_right _ (p.2 f q)⟩
  obtain ⟨t1, t2⟩ := A ⊤ D.y₀ ⟨analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients, fun _ _ _ _ => trivial, fun _ _ => L.mem_derivation_residue_set_top⟩
  rw [show mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (D.analytic_sequence_of_auxiliary_hypotheses ⊤ D.y₀) = D.X from Set.Subset.antisymm (by rintro _ ⟨γ, g, y, n, rfl⟩; exact rescaled_vector_mem g n.1)
    fun y n => mem_orbit_closure_of_mem ⟨n, L.mem_derivation_residue_set_top⟩] at t1 t2
  replace t2 : SiegelGeometry.F.dim D.X (exists_valuation_comparison_family θ) D.X = W.differential_anticommutes_with_action D := by rw [t2, IsHypersurfacePresentation.dyadic_quadratic_valuation_bound, inf_eq_right.2 fun _ _ => L.mem_derivation_residue_set_top]; rfl
  obtain ⟨-, -, -, wei_121, wd⟩ := E.pos
  refine fun k => local_bound_mono (exists_common_pullback_ring _ _ _ θ 𝒯 _ K G _ _ (e * (w + w)) w₀ (Δ * M ^ D.n ^ 2) _ t1 (fun k f a => by_contra fun n => ?_)
    (Set.image_subset_iff.2 fun f q => re _ (generated_le_of_subset lie_word_functional_list) _ (generated_le_of_subset lie_word_functional_list) (ex M M0 lie_word_functional_list) _ f (u q)) (by positivity) E₀.pos.2.2.2.1
    (fun y n => ?_) k) (analytic_tests_antitone (generated_le_of_subset ⟨_, hM.trans (mul_comm _ _)⟩)) (fun x m => ⟨_, ⟨(A _ _ (L.lie_compatible_of_small_range a)).2,
      ⟨(A _ _ (L.lie_compatible_of_small_range a)).1, ?_⟩, fun W ⟨sigma_mem_subring, le⟩ ge => ?_⟩, mem_orbit_closure_of_mem m⟩) (Nat.mul_le_mul_right _ ?_)
  · refine (E₀.dim M k _ f M0 a (Fintype.linearIndependent_iff.2 fun t e => congrFun (by_contra fun t0 => n ⟨t, t0, fun y m =>
      (Finset.sum_apply (⟨y, m⟩ : D.X) Finset.univ fun i => t i • fun y : D.X => f i y).symm.trans (congrFun e _)⟩))).not_gt ?_
    rw [t2]; exact Nat.lt_succ_self _
  · obtain ⟨a, a0⟩ := Function.ne_iff.1 fun e : z D 3 y = 0 => (E₀.exists_nilpotent_stabilizer y n).elim fun a h => h.1 (by rw [e, dotProduct_zero])
    exact ⟨_, analytic_tests_antitone (generated_le_of_subset lie_word_functional_list) (E₀.exists_valuation_comparison_family a), a0⟩
  · rintro _ ⟨β, g, x, n, rfl⟩
    obtain ⟨β₁, p, q, t⟩ := up β g
    refine (finite_type_countable_fibre_relations _).2 ⟨rescaled_vector_mem g n.1, im _ (rescaled_vector_mem g n.1), fun j => ?_⟩
    obtain ⟨ε, t1, t2⟩ := t j
    exact ⟨ε * β₁⁻¹, mul_mem t1 (inv_mem p), by rw [q, t2, (ws.subset n).2, matrix_mul_action_eq_comp_apply, inverse_action_action]⟩
  · haveI : Countable (transform_compatible D₁.n ℤ) := inferInstanceAs (Countable (Fin D₁.n → Fin D₁.n → ℤ))
    haveI : Countable (matrix_transformation_group D₁.n) := Units.val_injective.countable
    obtain ⟨_, ⟨γ, ⟨g, -⟩, rfl⟩, sub⟩ := lie_102 ad_mul_vec_eq_inclusion_mul_ad_mul_projection p2 b.model sigma_mem_subring ((Set.to_countable {γ : Fin s → matrix_transformation_group D₁.n | (∀ j, γ j ∈ D₁.norm_kronecker_eq_mul 3) ∧
        ∃ y ∈ D.X, ∀ j, aeval_preserves_congruence D₁ (inv_height_bound_iff_mul_mem (γ j) * τ j) (aeval_eq_zero_iff_of_prime_relation ι y) = aeval_eq_zero_iff_of_prime_relation ι y}).image fun γ => mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M)
          {y ∈ D.X | ∀ j, aeval_preserves_congruence D₁ (inv_height_bound_iff_mul_mem (γ j) * τ j) (aeval_eq_zero_iff_of_prime_relation ι y) = aeval_eq_zero_iff_of_prime_relation ι y}) (by
      rintro _ ⟨γ, ⟨g, y, n, e⟩, rfl⟩
      obtain ⟨p, q⟩ := affine_lie_morphism_of_torsion_fixed eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.1 (fun j => ordered_family_iso_mul_1 (congruence_subgroup_decomposition (g j)) (I j)) n (im y n) e
      beta_reduce
      rw [← q]
      exact (A _ _ (L.lie_compatible_of_small_range p)).1.1) fun y n => by
      obtain ⟨p, -, q⟩ := (finite_type_countable_fibre_relations y).1 (le n)
      choose γ g e using q
      have : ∀ j, aeval_preserves_congruence D₁ (inv_height_bound_iff_mul_mem (γ j)⁻¹ * τ j) (aeval_eq_zero_iff_of_prime_relation ι y) = aeval_eq_zero_iff_of_prime_relation ι y := fun j => by rw [paired_matrix_action_mul, e, eval_mul_arithmetic_action, inverse_action_action]
      exact ⟨_, ⟨fun j => (γ j)⁻¹, ⟨fun j => inv_mem (g j), y, p, this⟩, rfl⟩, mem_orbit_closure_of_mem ⟨p, this⟩⟩
    obtain ⟨β, u, x', n, e'⟩ := sub (ge (mem_orbit_closure_of_mem (mem_own_neighborhood a.1)))
    obtain ⟨β₁, p, q, t⟩ := up β u
    refine sub.trans ?_
    rintro _ ⟨β', u', y', n', rfl⟩
    refine ⟨β' * β⁻¹, mul_mem u' (inv_mem u), _, ws.superset ⟨rescaled_vector_mem u n'.1, fun j => ?_⟩, by rw [matrix_mul_action_eq_comp_apply, inverse_action_action]⟩
    obtain ⟨ε, t1, t2⟩ := t j
    have k : ∀ y, aeval_preserves_congruence D₁ (inv_height_bound_iff_mul_mem (γ j) * τ j) y = y → arithmeticAction_1 (β₁ * γ j) (aeval_preserves_congruence D₁ (τ j) y) = arithmeticAction_1 β₁ y := fun y a => by
      rw [matrix_mul_action_eq_comp_apply, ← eval_mul_arithmetic_action (γ j), ← paired_matrix_action_mul, a]
    rw [q, t2, arithmetic_action_free t1 (mul_mem p (g j)) (mul_vec_apply_mem_subring (I j) (im _ n.1)) (by rw [← t2, k _ (n.2 j), ← q, ← e', h j]), k _ (n'.2 j)]
  · obtain ⟨Y, hY⟩ : ∃ Y, Y = B + M₀ + 2 := ⟨_, rfl⟩
    have p : ∀ k, k + 1 ≤ Y ^ k := fun k => Nat.lt_pow_self (by omega)
    have q : X + N ≤ Y ^ c₁ := sz.trans (Nat.pow_le_pow_left (by omega) _)
    have h_le_4472 : 6 ≤ Y ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ Y by omega) 3)
    have q' : w ≤ Y ^ ((c₁ + 3) * c₂) := by
      rw [pow_mul, pow_add]; exact le_trans (by omega) (wd.trans (Nat.pow_le_pow_left (by nlinarith) _))
    rw [t2, ← hY, pow_add, pow_add, pow_mul, pow_mul Y (_ + _), pow_add, pow_add, pow_mul Y c₁, hM, mul_right_comm 3]
    refine Nat.mul_le_mul (Nat.mul_le_mul (by linarith [p Δ]) (Nat.pow_le_pow_left (Nat.mul_le_mul ?_
      (Nat.pow_le_pow_left (by omega) _)) _)) (Nat.pow_le_pow_left (le_trans ?_ (Nat.mul_le_mul (p _) q')) _)
    · rw [pow_succ]; exact Nat.mul_le_mul (p 2) (by omega)
    · nlinarith [Nat.mul_le_mul_right ((w + w) * w₀) (en.trans n₁)]

end finite_scale_index.indexed_polynomial_row.MatrixSubmodules_5

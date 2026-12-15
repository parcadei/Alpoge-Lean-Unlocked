import P.IntegerRingCriterionOfSaturation_M57578

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.fib_100.analytic_derivative_condition_6
open Matrix Module finite_scale_index.IsHypersurfacePresentation
open SiegelGeometry.F (exists_valuation_comparison_family prime_degree_bounds_map_cast_int_matrix)
open finite_scale_index.L (canonical_heights)
open finite_scale_index.local_approximation_bound (subset_group_saturation mem_analytic_sequence_of_transform chart_fiber_eq)

theorem dvd_mul_vec_of_dvd_entries_1 {n : ℕ} {N : ℤ} (A : transform_compatible n ℤ) {w : complex_coordinate_condition n ℤ} (h : ∀ j, N ∣ w j) (i : Fin n) : N ∣ (A *ᵥ w) i := by
  unfold mulVec dotProduct
  exact Finset.dvd_sum fun j _ => (h j).mul_left _

theorem sta_101 (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (coordinate_bound_of_growth : F.mv_polynomial_elimination_property) {D : IsHypersurfacePresentation} {U V : RootCorootAxioms D.n} {x y : complex_coordinate_condition D.n ℝ} (ht : D.ultrafilter_bounded U y)
    (hn : D.lie_subspace_compatible V x) (s : D.analytic_sequence_of_auxiliary_hypotheses U y ⊆ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) (D.analytic_sequence_of_auxiliary_hypotheses V x)) (r : finrank ℚ V ≤ finrank ℚ U) :
    ∃ γ ∈ D.norm_kronecker_eq_mul 3, V.map (inv_height_bound_iff_mul_mem γ).mulVecLin = U ∧ arithmeticAction_1 γ '' D.analytic_sequence_of_auxiliary_hypotheses V x = D.analytic_sequence_of_auxiliary_hypotheses U y := by
  obtain ⟨γ, a, h⟩ := (coordinate_bound_of_growth D V x hn).2 3 U y ht.1 s
  obtain ⟨b, e, -⟩ := local_approximation_bound.trdeg_of_independent_coordinate_polynomials canonical_heights lie_compatible_arithmetic_action (algebraic_adjoin_of_dimension_gap a) hn
  rw [e] at h
  obtain rfl := Submodule.eq_of_le_of_finrank_le (((lie_normalizer_reduction_1 D U y).2 ht).2.2 _ _ b h) ((minor_rank_image_eq γ V).le.trans r)
  exact ⟨γ, a, rfl, e.trans (chart_fiber_eq (h (mem_analytic_sequence_of_transform ht.1.1)).2).symm⟩

theorem matrix_reduction_of_auxiliary_bounds (base : absolute_value_hypothesis) (alg : alg_of_size_of_invariant_siegel_quot) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (coordinate_bound_of_growth : F.mv_polynomial_elimination_property) (c2 : F.card_common_zeros_le_of_not_dvd) (k : K)
    (m0 : integer_exponent_data) (tr : analytic_polynomial_condition_92) (integer_ring_criterion_of_saturation : exists_small_kernel_vector_3) (valuation_extension_of_approximation : degree_bound_of_mem_box_1) : differential_continuity_condition_35 := by
  intro D T σ y y' u U co m ht
  have rk : ∀ {σ a b u} {V V' : RootCorootAxioms D.n}, T.GaloisLevelCompatibility σ a b u → FinitePrefixPermutation u V V' → finrank ℚ V ≤ finrank ℚ V' := fun m c =>
    let ⟨_, w, _⟩ := (m0 D T _ _ _ _ m).1; (k D _ _ w _ _ c).1
  obtain ⟨U', ht', r, d, lie_comparison_of_sequence_inclusion⟩ : ∃ U', D.ultrafilter_bounded U' y' ∧ finrank ℚ U' = finrank ℚ U ∧ D.dyadic_quadratic_valuation_bound U' y' = D.dyadic_quadratic_valuation_bound U y ∧
      T.analytic_set_comparison σ u (D.analytic_sequence_of_auxiliary_hypotheses U y) (D.analytic_sequence_of_auxiliary_hypotheses U' y') := by
    obtain ⟨_, θ, 𝒯, b⟩ := base D 3 three_pos dvd_rfl
    obtain ⟨u', m', fl⟩ := adjoin_generator_comparison m0 m
    obtain ⟨U₁, x₁, _, _, t₁, -, m₁, k₁, s₁⟩ := valuation_extension_of_approximation D T σ.symm y' y u' U y co m' ht
    obtain ⟨U₂, x₂, _, _, t₂, -, m₂, k₂, s₂⟩ := valuation_extension_of_approximation D T σ y y' u U₁ x₁ co m t₁
    have z := alg D 3 _ θ 𝒯 three_pos dvd_rfl b U y ht.1
    have z₁ := alg D 3 _ θ 𝒯 three_pos dvd_rfl b U₁ x₁ t₁.1
    have ch := (tr D 3 _ θ 𝒯 three_pos dvd_rfl b T _ _ _ _ co m' _ z₁.1.1).2.2.2
    rw [← fl 3 three_pos] at s₁ ch
    have s₀ : mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) (D.analytic_sequence_of_auxiliary_hypotheses U y) ⊆ prime_degree_bounds_map_cast_int_matrix (flip (T.conjugate_orbit_condition σ u 3)) (mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) (D.analytic_sequence_of_auxiliary_hypotheses U₁ x₁)) := fun p a =>
      (T.tot 3 σ y y' u three_pos dvd_rfl m p (closed_subset z.1.1 a)).imp fun _ r => ⟨s₁ ⟨p, a, r⟩, r⟩
    have r₁ := rk m₁ k₁
    have r₂ := rk m₂ k₂
    obtain ⟨γ, a, e₀, e⟩ := sta_101 lie_normalizer_reduction_1 lie_compatible_arithmetic_action coordinate_bound_of_growth ht t₂.1 (((subset_group_saturation _ _).trans s₀).trans s₂) (r₂.trans r₁)
    rw [← period_domain_image_eq (S := D.analytic_sequence_of_auxiliary_hypotheses U₂ x₂) a, e] at s₂
    rw [← s₀.antisymm s₂] at ch
    obtain ⟨δ, a', h, lie_comparison_of_sequence_inclusion⟩ := integer_ring_criterion_of_saturation D T σ y y' u U₁ x₁ _ co m t₁.1 (mem_analytic_sequence_of_transform ht.1.1) (fun _ => And.left)
      (count_le_succ_height_mul_pi D U y ht.1).2.2.2.2.2.2.2.1 fun p a => s₀ (subset_group_saturation _ _ a)
    obtain ⟨c, e', d, -, t⟩ := lie_compatible_arithmetic_action D D _ U₁ x₁ ((canonical_heights D 3).2 δ (algebraic_adjoin_of_dimension_gap a')) t₁.1
    rw [← local_approximation_bound.action_matrix_mul_vec, e'] at h lie_comparison_of_sequence_inclusion
    exact ⟨_, ((lie_normalizer_reduction_1 D _ _).2 (t t₁)).1 y' h, (minor_rank_image_eq δ U₁).trans (r₁.antisymm (e₀ ▸ (minor_rank_image_eq γ U₂).trans_le r₂)),
      ((polynomial_continuity_2 D _ _ c).1 y' h).2.trans (d.trans (z₁.2.symm.trans ((congrArg sSup ch.symm).trans z.2))), chart_fiber_eq h.2 ▸ lie_comparison_of_sequence_inclusion⟩
  refine ⟨U', ht', ?_, r, d, fun x a => ?_⟩
  · obtain ⟨V, x'', x, v, t, hg, m₂, k₂, s⟩ := valuation_extension_of_approximation D T σ y y' u U' y' co m ht'
    obtain ⟨γ, a, rfl, e⟩ := sta_101 lie_normalizer_reduction_1 lie_compatible_arithmetic_action coordinate_bound_of_growth ht t.1 (fun p a => let ⟨q, b, r⟩ := lie_comparison_of_sequence_inclusion 3 three_pos p a
      s ⟨q, subset_group_saturation _ _ b, r⟩) ((rk m₂ k₂).trans r.le)
    rintro N p A ⟨s, s1, s2⟩
    obtain ⟨_, b, w, m₁, c⟩ := lie_comparison_of_sequence_inclusion N p _ (e.subset ⟨x'', mem_analytic_sequence_of_transform t.1.1, rfl⟩)
    obtain ⟨β, a', rfl, c'⟩ := (m0 D T σ x'' x v m₂).2.1 γ a _ w m₁
    obtain ⟨B, evr_100, blm_100⟩ := k₂ N p (γ⁻¹.1 *ᵥ A) (by
      rwa [local_approximation_bound.int_mul_vec_cast_rat, ← s2, mulVecLin_apply, mulVec_mulVec, inv_height_bound_iff_mul_mem, (L.lift_mul_inv_and_inv_mul γ).2, one_mulVec])
    refine ⟨β.1 *ᵥ B, (c2 D U' y' β a' ht' (hg.2 β a' b)).1.le ⟨_, evr_100, (local_approximation_bound.int_mul_vec_cast_rat _ B).symm⟩, fun i => ?_⟩
    have := dvd_add (dvd_mul_vec_sub_1 (conjugate_period_lattice_trans (conjugate_period_lattice_mul (is_symm_congr c) conjugate_period_lattice_refl) (c' N p)) (γ⁻¹.1 *ᵥ A) i)
      (dvd_mul_vec_of_dvd_entries_1 β.1 blm_100 i)
    rwa [mulVec_mulVec, Units.mul_inv_cancel_right, ← Pi.add_apply, mulVec_sub, ← mulVec_mulVec, sub_add_sub_cancel] at this
  obtain ⟨q, -, v, m₀, -⟩ := lie_comparison_of_sequence_inclusion 1 one_pos x a
  obtain ⟨Y, -, h⟩ := SiegelGeometry.scaled_corrections_mem_valuation_subring.exists_small_relation_of_card_bound ((coordinate_bound_of_growth D U' y' ht'.1).1 {q} (Set.singleton_subset_iff.2 (T.wf _ _ _ _ m₀).2.1)
    isCompact_singleton) (fun Y n => ∃ β ∈ D.norm_kronecker_eq_mul 3, arithmeticAction_1 β⁻¹ '' D.analytic_sequence_of_auxiliary_hypotheses U' y' = Y ∧ arithmeticAction_1 β q ∈ D.analytic_sequence_of_auxiliary_hypotheses U' y' ∧ ConjugatePeriodLattice n (β.1 * v n) (u n))
    (fun Y n n' p d ⟨β, a, e, b, c⟩ => ⟨β, a, e, b, conjugate_period_lattice_trans (conjugate_period_lattice_mul conjugate_period_lattice_refl ((T.wf _ _ _ _ m₀).2.2.2.1 n n' p d))
      (conjugate_period_lattice_trans (conjugate_period_lattice_of_dvd_1 d c) (is_symm_congr ((T.wf _ _ _ _ m).2.2.2.1 n n' p d)))⟩) fun n p => by
      obtain ⟨z, b, w, m₁, c⟩ := lie_comparison_of_sequence_inclusion n p x a
      obtain ⟨β, a', rfl, c'⟩ := (m0 D T σ x q v m₀).2.1 1 (one_mem _) z w (by rwa [local_approximation_bound.one_matrix_action])
      exact ⟨_, ⟨⟨β⁻¹, algebraic_adjoin_of_dimension_gap (inv_mem a'), rfl⟩, q, ⟨_, b, inverse_arithmetic_action_cancel β q⟩, rfl⟩, β, a', rfl, b,
        conjugate_period_lattice_trans (is_symm_congr (c' n p)) (by rwa [Units.val_one, mul_one])⟩
  obtain ⟨β, a', e, b, -⟩ := h 1 one_pos
  refine ⟨_, b, _, ((m0 D T σ x q v m₀).2.2.1 β a').1, fun N p => ?_⟩
  obtain ⟨β', a'', e', -, c⟩ := h N p
  have := conjugate_period_lattice_mul (conjugate_period_lattice_refl (A := (β * β'⁻¹).1)) c
  rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel_right] at this
  exact ⟨_, mul_mem a' (inv_mem a''), by rw [L.matrix_mul_action_eq_comp_apply, e', inverse_action_image_eq e], this⟩

end finite_scale_index.fib_100.analytic_derivative_condition_6

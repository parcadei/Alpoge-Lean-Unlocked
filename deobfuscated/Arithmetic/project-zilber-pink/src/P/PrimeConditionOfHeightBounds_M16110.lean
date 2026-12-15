import P.IntegralCentroidExtension_M38436

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.lie_matrix_subgroup.LocalArithmetic
open Matrix finite_scale_index.L finite_scale_index.IsHypersurfacePresentation finite_scale_index.H finite_scale_index.lie_matrix_subgroup.Ab
open finite_scale_index.local_approximation_bound (int_mul_vec_cast_rat derivation_residue_set_mono_1)
open finite_scale_index.fib_100 (transcendental_div_of_algebraic_independent)
open finite_scale_index.fib_100.bounded_integral_flat_relation (mem_centralizer_bot_iff adjoint_int_cast)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data GeneratedSublattice)
open SiegelGeometry.weighted_degree_sequence_condition.G (normalized_inverse_mono bounded_one)
open ArithmeticMatrix (hypersurface_transform_relation)

theorem level_hom_comparison (lv : F.CanonicalHeights_1) (frobenius_semilinear_generation : polynomial_relation_condition_16) (cg : ArithmeticMatrix.finite_place_condition_10) (D : IsHypersurfacePresentation) : ∃ c : ℕ, ∀ (G H : Type) [Group G] [Group H] (ρ : Bool → G →* D.norm_kronecker_eq_mul 3) 𝒯,
    Inv_100 ρ 𝒯 → ∀ s ∈ 𝒯, ∀ (σ σ' : H →* D.norm_kronecker_eq_mul 3) (A : Set H) y (B : ℝ) U N v x, 2 ≤ B → has_normalized_inverse_data B y → HomogeneousMonomialCircuit σ A B → HomogeneousMonomialCircuit σ' A B → D.lie_subspace_compatible U (s false) →
    D.HomogeneousMetricData U N v → Stab (DomainScaleBound (s false) (s false)) (exists_indicator_witnesses σ σ' A y) → PositiveTraceInvolution (ρ false) (ρ false) (exists_indicator_witnesses σ σ' A y) → Int_101 (exists_indicator_witnesses σ σ' A y) x →
    ad D.L ℝ (s false) *ᵥ x ≠ 0 → ValuationPullbackBounds 𝒯 v (s false) ∨ ∃ (w : _) (m : ℕ), hypersurface_transform_relation D (s false) v w ∧ 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
      ∀ l : ℕ, l.Prime → (∀ z ∈ exists_indicator_witnesses σ σ' A y, Commute (pow_100 l z) (pow_100 l w)) → l ∣ m := by
  obtain ⟨c₁, frobenius_semilinear_generation⟩ := frobenius_semilinear_generation D
  obtain ⟨c₂, cg⟩ := cg D
  refine ⟨(c₁ * (c₁ + 1) + 1) * c₂, fun G H _ _ ρ 𝒯 F s hs σ σ' A y B U N v x hB hy sh h_loc_730 hn hp st exists_uniform_adjoint_residual_bound eval_eq_zero_of_aeval_eq_zero_of_indep ne => ?_⟩
  obtain ⟨b, n, w, -, hw, -, sp⟩ := frobenius_semilinear_generation H σ σ' A y B hB hy sh h_loc_730
  obtain ⟨sub, e⟩ := is_transcendence_basis_sum_elim hw sp
  obtain ⟨V, t, k, o⟩ := cg U _ N v n ((fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1) ∘ w) (B ^ (c₁ * (c₁ + 1) + 1)) hn hp
    (hB.trans (translated_subobject_le hB _)) (fun i => normalized_inverse_mono (b c₁ _ (hw i)).1 (by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega))) (by unfold Stab; rwa [e])
  rw [← pow_mul] at o
  exact o.imp (siegel_lattice_integrality lv F hs exists_uniform_adjoint_residual_bound st t (fun a p => (k a p).trans (forall_congr' fun z => imp_congr_left
    ⟨fun h u m => exists_field_containing_roots (Set.forall_mem_range.2 h) u (e.ge m), fun h i => h _ (mem_generated_submodule (sub ⟨i, rfl⟩))⟩)) eval_eq_zero_of_aeval_eq_zero_of_indep ne)
    fun ⟨w, m, h0, h1, h2, h3⟩ => ⟨w, m, h0, h1, h2, fun l q hl => h3 l q fun i => hl _ (sub ⟨i, rfl⟩)⟩

def commuting_primes_common_multiple_bound : Prop := paired_action_criterion fun D c _ _ ρ 𝒯 A B => ∀ s ∈ 𝒯, ∀ U N v, D.lie_subspace_compatible U (s false) → D.HomogeneousMetricData U N v → HomogeneousMonomialCircuit (ρ false) A B → ¬ ValuationPullbackBounds 𝒯 v (s false) →
  (HomogeneousMonomialCircuit (ρ true) A B → (∃ b, (fun _ => b) ∈ 𝒯) → s true ≠ s false → ∃ (w : _) (m : ℕ), hypersurface_transform_relation D (s false) v w ∧ 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
    ∀ l : ℕ, l.Prime → (∀ γ, Commute (pow_100 l (ρ true γ * (ρ false γ)⁻¹).1.1) (pow_100 l w)) → l ∣ m) ∧
  ∀ T, has_normalized_inverse_data B (ρ false T).1.1 → ρ false T ≠ 1 → ∃ (w : _) (m : ℕ), hypersurface_transform_relation D (s false) v w ∧ 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
    ∀ l : ℕ, l.Prime → (∀ γ, Commute (pow_100 l (ρ false (γ * T * γ⁻¹)).1.1) (pow_100 l w)) → l ∣ m
theorem prime_condition_of_height_bounds (lv : F.CanonicalHeights_1) (eq : analytic_differential_hypothesis_2) (un : siegel_family_polynomial_condition) (frobenius_semilinear_generation : polynomial_relation_condition_16) (cg : ArithmeticMatrix.finite_place_condition_10) : commuting_primes_common_multiple_bound := fun D => by
  obtain ⟨c, rr⟩ := level_hom_comparison lv frobenius_semilinear_generation cg D
  obtain ⟨e, eq⟩ := eq D
  refine ⟨c, fun G _ ρ 𝒯 A B F gen hB s hs U N v hn hp sh not_countable_image_ball => ⟨fun h_loc_730 ⟨b, hb⟩ ne => ?_, fun T hT h1 => ?_⟩⟩
  · have st := conjugate_mem_matrix_span (ρ := ρ) gen
    have exists_subst_hom_preserving_constant : Stab (DomainScaleBound b b) (integral_transformation_set ρ A) := map_span_mem_of_generators _ _ (matrix_submodule_induction
      (by rw [solution_span_one, domain_scale_eq_ad_sub, mul_one, one_mul, sub_self]; exact zero_mem _) fun j a y hy ih => conjugate_mem_real_lattice_span lv F (st j) hb hy ih a)
    obtain ⟨w, m, m0, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := (rr G _ ρ 𝒯 F s hs _ _ (exists_field_endomorphism_of_stable_prime ρ A) 1 B U N v (s true - s false) hB (normalized_inverse_mono bounded_one (by linarith))
      (by rintro _ ⟨_ | _, a, h, rfl⟩; exacts [sh a h, h_loc_730 a h]) (by rintro _ ⟨j, a, h, rfl⟩; exact sh a h) hn hp
      (fun y hy => domain_scale_sub_add _ _ b b y ▸ add_mem (F.key false false _ (st false) s hs _ hb y hy) (exists_subst_hom_preserving_constant y hy)) (st false)
      (fun z h => sub_eq_zero.2 (h _ (by
        have := F.key false true _ (st true) s hs _ hb _ (mem_generated_submodule mem_indicator_witnesses)
        rwa [solution_span_one, domain_scale_eq_ad_sub, mul_one, one_mul, ← ad_sub_1, sub_sub_sub_cancel_right] at this)))
      fun k => ne (((eq _ hn.1).2 _ ((F.mem s hs).1 _)).1 (by rwa [mulVec_sub, ad_mul_vec_self_1, sub_zero] at k)).symm).resolve_left not_countable_image_ball
    exact ⟨w, m, m0, m1, dot_product_singleton_words, fun l q hl => ad_cube_apply_eq_ad_apply l q (commutator_is_relative_derivation_1 hl)⟩
  · have top : ∀ γ, γ ∈ Submonoid.closure A := fun γ => gen ▸ Submonoid.mem_top γ
    have st : PositiveTraceInvolution (ρ false) (ρ false) (exists_indicator_witnesses (ρ false) (ρ false) A (ρ false T).1.1) := fun γ => indicator_witness_conjugation (top γ)
    have exists_alg_equiv_of_fixed_values : ∀ γ, (ρ false γ).1.1 * (ρ false T).1.1 * (ρ false γ)⁻¹.1.1 = (ρ false (γ * T * γ⁻¹)).1.1 := fun γ => by
      rw [map_mul, map_mul, map_inv]; rfl
    have is_semisimple_ad_of_commuting : Stab (DomainScaleBound (s false) (s false)) (exists_indicator_witnesses (ρ false) (ρ false) A (ρ false T).1.1) := map_span_mem_of_generators _ _ fun z hz => by
      obtain ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := F.split
      rw [← domain_scale_sub_add _ _ Z Z]
      refine add_mem (determinant_product_equations_of_fintype _ st s hs _ (mem_generated_submodule hz)) ?_
      obtain ⟨γ, -, rfl⟩ := hz
      have := adjoint_action_conjugation lv (ρ false (γ * T * γ⁻¹)) Z
      rw [map_zeta_ratio_inv_action] at this
      simp only [exists_alg_equiv_of_fixed_values]
      rw [domain_scale_eq_ad_sub, congrArg (· * etale_solution_span_pow _) this, mul_assoc, res_100, mul_one, sub_self]
      exact zero_mem _
    refine ((rr G G ρ 𝒯 F s hs _ _ A _ B U N v (s false - arithmeticAction_1 (ρ false T).1 (s false)) hB hT sh sh hn hp is_semisimple_ad_of_commuting st
      (fun z h => sub_eq_zero.2 ?_) fun k => h1 ?_).resolve_left not_countable_image_ball).imp fun w ⟨m, m0, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ =>
        ⟨m, m0, m1, dot_product_singleton_words, fun l q hl => ad_cube_apply_eq_ad_apply l q ?_⟩
    · have m' : Commute (etale_solution_span_pow (ρ false T)⁻¹.1.1) z := inv_mem (show ρ false T ∈ exists_field_of_contains_special_linear z from h _ (mem_generated_submodule mem_indicator_witnesses))
      have := (h _ (is_semisimple_ad_of_commuting _ (mem_generated_submodule mem_indicator_witnesses))).mul_left m'
      rw [domain_scale_eq_ad_sub, sub_mul, mul_assoc (ad D.L ℝ _), m768693, mul_one, ← adjoint_action_conjugation lv, ← ad_sub_1] at this
      exact this
    · rw [mulVec_sub, ad_mul_vec_self_1, zero_sub, neg_eq_zero] at k
      have e1 := ((eq _ hn.1).2 _ (local_approximation_bound.aeval_mem_valuation_subring_2 (algebraic_adjoin_of_dimension_gap lv _) hn.1)).1 k
      have exists_uniform_valuation_bound_of_is_algebraic : ∀ k : ℕ, s false = arithmeticAction_1 ((ρ false T).1 ^ k) (s false) := fun k => by
        induction k with
        | zero => exact (local_approximation_bound.one_matrix_action _).symm
        | succ k ih => rw [pow_succ, local_approximation_bound.matrix_mul_action_eq_comp_apply, ← e1, ← ih]
      refine Subtype.ext (Units.ext ((un _ _ (max 2 ‖s false‖ ^ e) 0 (F.four false T) fun k => ?_).2 rfl))
      rw [pow_zero, mul_one, ← Units.val_pow_eq_pow_val]
      exact (((((eq _ hn.1).2 _ hn.1).2 1 fun _ => ⟨(one_mul _).ge, (one_mul _).ge⟩).2 _ (le_max_left _ _)
        (one_le_two.trans (le_max_left _ _)) (le_max_right _ _)).2 _ (pow_mem (ρ false T).2 k) (exists_uniform_valuation_bound_of_is_algebraic k)).1
    · rintro _ ⟨γ, -, rfl⟩
      simpa only [exists_alg_equiv_of_fixed_values] using hl γ

theorem homogeneous_metric_of_coordinates (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (eval_eq_zero_of_mapped_theta_vanishing : minimal_prime_count_and_generator_bounds) (D : IsHypersurfacePresentation) : ∃ c : ℕ, ∀ (𝒯 : Set (Bool → complex_coordinate_condition D.n ℝ)) (B : ℝ), 2 ≤ B → ∀ s ∈ 𝒯, ∀ τ ∈ 𝒯,
    ∀ U N v U' (N' : ℕ), root_coordinate_condition D U (s false) → D.HomogeneousMetricData U N v → ValuationPullbackBounds 𝒯 v (s false) → root_coordinate_condition D U' (τ false) → D.subalgebra_compatibility U' N' → (N' : ℝ) ≤ B →
      D.lie_subspace_compatible U' (s false) → projective_point_field_condition D (s false) (B ^ c) := by
  obtain ⟨c, eval_eq_zero_of_mapped_theta_vanishing⟩ := eval_eq_zero_of_mapped_theta_vanishing D
  refine ⟨2 * c, fun 𝒯 B hB s hs τ hτ U N v U' N' ha p ⟨V, W, mul_106, ne, shifted_commutator_sandwich_eq_zero, scaled_product_le_scaled_sq, exists_spanning_field_generators, z⟩ ha' hd hN hn => ?_⟩
  have ana_103 : ∀ {U y}, D.lie_subspace_compatible U y → D.SmallRangeSequence (transcendental_div_of_algebraic_independent D U U) y := fun o => ⟨o.1, self_product_subspace, mem_derivation_residue_iff_ad_stable.2 o.2.2⟩
  have pf := ((lie_normalizer_reduction_1 D V _).2 mul_106).2.1
  have m1 : V ≤ D.subobject_of_weighted_submodule (s false) := mul_106.2 _ (small_range_sequence_of_det hn.1).2.1 ((inf_le_inf_right _ fun a m =>
    mem_derivation_residue_iff_ad_stable.2 ((domain_scale_zero_iff_ad_stable p (lie_compatible_of_small_range ha.1) _).1 (z a m))).trans (paired_bounds_of_parity_reduction ha.1 ha.2))
  have o' := lie_compatible_of_small_range ha'.1
  have m0 := (((polynomial_continuity_2 D U' _ o').2.1 _ (lie_compatible_of_small_range (ana_103 o')) fun _ m => ⟨m.1, derivation_residue_set_mono_1 (fun a q => mem_centralizer_bot_iff.2 fun b r => o'.2.1 b r a q) m.2⟩).2
    (Nat.div_le_div_right (Submodule.finrank_mono (le_inf (paired_bounds_of_parity_reduction ha'.1 o'.2.1) inf_le_right)))).ge
      ⟨hn.1, sub_mem (ana_103 hn).2.2 (ana_103 o').2.2⟩
  have dot_product_singleton_words : V ≤ U' := m1.trans (sInf_le ⟨o'.2.1, sub_add_cancel (s false) (τ false) ▸ add_mem m0.2 ha'.1.2.2⟩)
  have ad_cube_apply_eq_ad_apply : D.subobject_of_weighted_submodule (τ false) ≤ transcendental_div_of_algebraic_independent D W W := sInf_le (ana_103 (exists_spanning_field_generators τ hτ)).2
  obtain ⟨M, n1, power_growth_estimate_of_le_pow⟩ := eval_eq_zero_of_mapped_theta_vanishing U' V _ N' hn mul_106.1 dot_product_singleton_words (fun z q => ad_mem_of_subspace_descent pf le_rfl fun a h => invariant_domain_sequence_criterion mul_106 (exists_spanning_field_generators s hs) shifted_commutator_sandwich_eq_zero scaled_product_le_scaled_sq
    (ad_mem_of_subspace_descent pf shifted_commutator_sandwich_eq_zero (fun a h => ad_cube_apply_eq_ad_apply (ha'.2 z q a (dot_product_singleton_words h))) a h)) pf hd
  refine ⟨V, M, ne, mul_106, m1, power_growth_estimate_of_le_pow, (Nat.cast_le.2 n1).trans ?_⟩
  push_cast
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) c

end finite_scale_index.lie_matrix_subgroup.LocalArithmetic

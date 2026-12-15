import P.TrdegOfIndependentCoordinatePolynomial_M14075
import P.IsTranscendenceBasisSumElim_M34773

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.lie_matrix_subgroup.Ab
open PolynomialMethods.H PolynomialMethods.H.G
open PolynomialMethods.K (Sc ScaleDominates o097893)
variable {s : Sc} {D : IsHypersurfacePresentation} {c c₁ c₂ i j : ℕ}
open Matrix finite_scale_index.IsHypersurfacePresentation finite_scale_index.H
open finite_scale_index.L hiding one_matrix_action matrix_mul_action_eq_comp_apply
open finite_scale_index.local_approximation_bound (int_mul_vec_cast_rat matrix_mul_action_eq_comp_apply one_matrix_action derivation_residue_set_mono_1)
open finite_scale_index.fib_100 (transcendental_div_of_algebraic_independent)
open finite_scale_index.fib_100.bounded_integral_flat_relation (mem_centralizer_bot_iff adjoint_int_cast)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data GeneratedSublattice)
open SiegelGeometry.weighted_degree_sequence_condition.G (normalized_inverse_mono bounded_one)
theorem homogeneous_metric_parameter_bound (frobenius_semilinear_generation : polynomial_relation_witness_predicate D c₁) (cg : presentation_matrix D c₂) : ∀ (G : Type) [Group G] (σ σ' : G →* D.norm_kronecker_eq_mul 3) (A : Set G) y (B : ℝ) U τ N v,
    2 ≤ B → has_normalized_inverse_data B y → HomogeneousMonomialCircuit σ A B → HomogeneousMonomialCircuit σ' A B → D.lie_subspace_compatible U τ → D.HomogeneousMetricData U N v → (N : ℝ) ≤ B → Stab (DomainScaleBound τ τ) (exists_indicator_witnesses σ σ' A y) →
      (∀ z ∈ real_span_of_lattice (exists_indicator_witnesses σ σ' A y), Commute z (etale_solution_span_pow v)) ∨
        ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ ((c₁ * (c₁ + 1) + 1) * c₂) ∧ ∀ l, (∀ z ∈ exists_indicator_witnesses σ σ' A y, Commute (pow_100 l z) (pow_100 l v)) → l ∣ m := by
  intro G _ σ σ' A y B U τ N v hB hy s s' hn hp hN st
  obtain ⟨b, n, w, -, hw, li, sp⟩ := frobenius_semilinear_generation G σ σ' A y B hB hy s s'
  obtain ⟨sub, e⟩ := is_transcendence_basis_sum_elim hw sp
  have := cg U τ N v n ((fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1) ∘ w) (B ^ (c₁ * (c₁ + 1) + 1)) hn hp (hB.trans (translated_subobject_le hB _))
    (hN.trans (translated_subobject_le hB _)) (fun i => normalized_inverse_mono (b c₁ _ (hw i)).1 (by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega))) li (by unfold Stab; rwa [e])
  rw [e, ← pow_mul] at this
  exact this.imp_right fun ⟨m, h1, h2, h3⟩ => ⟨m, h1, h2, fun l hl => h3 l fun i => hl _ (sub ⟨i, rfl⟩)⟩
theorem composite_complexity_bound (lv : F.CanonicalHeights_1) (eq : analytic_differential_hypothesis_2) (un : siegel_family_polynomial_condition) (frobenius_semilinear_generation : polynomial_relation_witness_predicate D c₁) (cg : presentation_matrix D c₂) : hypersurface_chart D ((c₁ * (c₁ + 1) + 1) * c₂) := by
  have rr := homogeneous_metric_parameter_bound frobenius_semilinear_generation cg
  generalize (c₁ * (c₁ + 1) + 1) * c₂ = c at rr ⊢
  obtain ⟨e, eq⟩ := eq D
  refine fun G _ ρ 𝒯 A B F gen hB s hs U N v hn hp hN sh => ⟨fun h_loc_730 ⟨b, hb⟩ ne => ?_, fun T hT h1 => ?_⟩
  · have st := conjugate_mem_matrix_span (ρ := ρ) gen
    have exists_subst_hom_preserving_constant : Stab (DomainScaleBound b b) (integral_transformation_set ρ A) := map_span_mem_of_generators _ _ (matrix_submodule_induction
      (by rw [solution_span_one, domain_scale_eq_ad_sub, mul_one, one_mul, sub_self]; exact zero_mem _) fun j a y hy ih => conjugate_mem_real_lattice_span lv F (st j) hb hy ih a)
    refine (rr _ _ _ (exists_field_endomorphism_of_stable_prime ρ A) 1 B U _ N v hB (normalized_inverse_mono bounded_one (by linarith)) (by rintro _ ⟨_ | _, a, h, rfl⟩; exacts [sh a h, h_loc_730 a h])
      (by rintro _ ⟨j, a, h, rfl⟩; exact sh a h) hn hp hN fun y hy => domain_scale_sub_add _ _ b b y ▸
        add_mem (F.key false false _ (st false) s hs _ hb y hy) (exists_subst_hom_preserving_constant y hy)).imp
      (fun h => ⟨s true - s false, fun γ => sub_eq_zero.2 (h _ ?_), fun k => ne (((eq _ hn.1).2 _ ((F.mem s hs).1 _)).1 (by
        rwa [mulVec_sub, ad_mul_vec_self_1, sub_zero] at k)).symm⟩) fun ⟨m, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ => ⟨m, m1, dot_product_singleton_words, fun l v' hl => ad_cube_apply_eq_ad_apply l (commutator_is_relative_derivation_1 hl)⟩
    rw [adjoint_action_conjugation lv]
    refine lattice_span_mul_mem (st false γ) _ ?_
    have := F.key false true _ (st true) s hs _ hb _ (mem_generated_submodule mem_indicator_witnesses)
    rwa [solution_span_one, domain_scale_eq_ad_sub, mul_one, one_mul, ← ad_sub_1, sub_sub_sub_cancel_right] at this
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
    refine (rr G _ _ A _ B U _ N v hB hT sh sh hn hp hN is_semisimple_ad_of_commuting).imp (fun h => ⟨s false - arithmeticAction_1 (ρ false T).1 (s false),
      fun γ => sub_eq_zero.2 ?_, fun k => h1 ?_⟩) fun ⟨m, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ => ⟨m, m1, dot_product_singleton_words, fun l hl => ad_cube_apply_eq_ad_apply l ?_⟩
    · have m : ρ false γ * ρ false T * (ρ false γ)⁻¹ ∈ exists_field_of_contains_special_linear (etale_solution_span_pow v) := h _ (mem_generated_submodule ⟨γ, top γ, rfl⟩)
      have m' : Commute (etale_solution_span_pow ((ρ false γ).1.1 * (ρ false T)⁻¹.1.1 * (ρ false γ)⁻¹.1.1)) (etale_solution_span_pow v) := by
        have := inv_mem m
        rw [conj_inv] at this
        exact this
      have := (h _ (lattice_span_mul_mem (st γ) _ (is_semisimple_ad_of_commuting _ (mem_generated_submodule mem_indicator_witnesses)))).mul_left m'
      rw [homogeneous_eval_mul, homogeneous_eval_mul, domain_scale_eq_ad_sub, ← mul_assoc, ← mul_assoc, mul_assoc _ _ (etale_solution_span_pow (ρ false γ).1.1), res_100, mul_one,
        mul_assoc (etale_solution_span_pow (ρ false γ).1.1), sub_mul, mul_assoc (ad D.L ℝ _), m768693, mul_one, ← adjoint_action_conjugation lv, ← ad_sub_1, ← adjoint_action_conjugation lv] at this
      exact this
    · rw [mulVec_sub, ad_mul_vec_self_1, zero_sub, neg_eq_zero] at k
      have e1 := ((eq _ hn.1).2 _ (local_approximation_bound.aeval_mem_valuation_subring_2 (algebraic_adjoin_of_dimension_gap lv _) hn.1)).1 k
      have exists_uniform_valuation_bound_of_is_algebraic : ∀ k : ℕ, s false = arithmeticAction_1 ((ρ false T).1 ^ k) (s false) := fun k => by
        induction k with
        | zero => exact (one_matrix_action _).symm
        | succ k ih => rw [pow_succ, matrix_mul_action_eq_comp_apply, ← e1, ← ih]
      refine Subtype.ext (Units.ext ((un _ _ (max 2 ‖s false‖ ^ e) 0 (F.four false T) fun k => ?_).2 rfl))
      rw [pow_zero, mul_one, ← Units.val_pow_eq_pow_val]
      exact (((((eq _ hn.1).2 _ hn.1).2 1 fun _ => ⟨(one_mul _).ge, (one_mul _).ge⟩).2 _ (le_max_left _ _)
        (one_le_two.trans (le_max_left _ _)) (le_max_right _ _)).2 _ (pow_mem (ρ false T).2 k) (exists_uniform_valuation_bound_of_is_algebraic k)).1
    · rintro _ ⟨γ, -, rfl⟩
      simpa only [exists_alg_equiv_of_fixed_values] using hl γ
theorem arithmetic_polynomial_of_submodule_condition (lv : F.CanonicalHeights_1) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (eval_eq_zero_of_mapped_theta_vanishing : presentation_norm D c) : finite_family_index_1 D (2 * c) := by
  refine fun G _ ρ 𝒯 _ B F _ hB s hs τ hτ U N v U' N' ha p ⟨x, deformed_anticommutator, cubic_parameter_bound⟩ ha' hd hN hn => ?_
  have ana_103 : ∀ {U y}, D.lie_subspace_compatible U y → D.SmallRangeSequence (transcendental_div_of_algebraic_independent D U U) y := fun o => ⟨o.1, self_product_subspace, mem_derivation_residue_iff_ad_stable.2 o.2.2⟩
  obtain ⟨W, le, mem, exists_spanning_field_generators⟩ := exists_quartic_duplication_matrix lv F hs (ana_103 (lie_compatible_of_small_range ha.1))
  obtain ⟨V, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := (lie_normalizer_reduction_1 D W _).1 (exists_spanning_field_generators s hs)
  have pf := ((lie_normalizer_reduction_1 D V _).2 mul_106).2.1
  have scaled_product_le_scaled_sq : derivation_residue_set W ⊓ D.pp (s false) ≤ derivation_residue_set V := (Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (derivation_residue_set_mono_1 shifted_commutator_sandwich_eq_zero)) (by
    rw [finrank_residue_inf_plane (exists_spanning_field_generators s hs), finrank_residue_inf_plane mul_106.1]
    exact Nat.mul_le_mul_left 2 ((polynomial_continuity_2 D W _ (exists_spanning_field_generators s hs)).2.1 V mul_106.1 ad_mul_vec_eq_inclusion_mul_ad_mul_projection.ge).1)).ge.trans inf_le_left
  have m1 : V ≤ D.subobject_of_weighted_submodule (s false) := mul_106.2 _ (small_range_sequence_of_det hn.1).2.1 ((inf_le_inf_right _ (derivation_residue_set_mono_1 (shifted_commutator_sandwich_eq_zero.trans le))).trans (paired_bounds_of_parity_reduction ha.1 ha.2))
  have o' := lie_compatible_of_small_range ha'.1
  have m0 := (((polynomial_continuity_2 D U' _ o').2.1 _ (lie_compatible_of_small_range (ana_103 o')) fun _ m => ⟨m.1, derivation_residue_set_mono_1 (fun a q => mem_centralizer_bot_iff.2 fun b r => o'.2.1 b r a q) m.2⟩).2
    (Nat.div_le_div_right (Submodule.finrank_mono (le_inf (paired_bounds_of_parity_reduction ha'.1 o'.2.1) inf_le_right)))).ge
      ⟨hn.1, sub_mem (ana_103 hn).2.2 (ana_103 o').2.2⟩
  have dot_product_singleton_words : V ≤ U' := m1.trans (sInf_le ⟨o'.2.1, sub_add_cancel (s false) (τ false) ▸ add_mem m0.2 ha'.1.2.2⟩)
  have ad_cube_apply_eq_ad_apply : D.subobject_of_weighted_submodule (τ false) ≤ transcendental_div_of_algebraic_independent D W W := sInf_le (ana_103 (exists_spanning_field_generators τ hτ)).2
  obtain ⟨M, n1, power_growth_estimate_of_le_pow⟩ := eval_eq_zero_of_mapped_theta_vanishing U' V _ N' hn mul_106.1 dot_product_singleton_words (fun z q => ad_mem_of_subspace_descent pf le_rfl fun a h => invariant_domain_sequence_criterion mul_106 (exists_spanning_field_generators s hs) shifted_commutator_sandwich_eq_zero scaled_product_le_scaled_sq
    (ad_mem_of_subspace_descent pf shifted_commutator_sandwich_eq_zero (fun a h => ad_cube_apply_eq_ad_apply (ha'.2 z q a (dot_product_singleton_words h))) a h)) pf hd
  refine ⟨V, M, fun h0 => cubic_parameter_bound ?_, mul_106, m1, power_growth_estimate_of_le_pow, (Nat.cast_le.2 n1).trans ?_⟩
  · refine (mul_vec_mem_of_generators (U := V) (W := ⊥)).2 (fun w k => ?_) (scaled_product_le_scaled_sq ⟨local_approximation_bound.ad_mul_vec_mem_2 (exists_spanning_field_generators s hs) (mem x fun γ =>
      mem_derivation_residue_iff_ad_stable.2 ((domain_scale_zero_iff_ad_stable p (lie_compatible_of_small_range ha.1) _).1 (deformed_anticommutator γ))), _, rfl⟩)
    rw [h0, Submodule.mem_bot] at k
    exact k ▸ funext fun _ => Rat.cast_zero
  · push_cast
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) c
end finite_scale_index.lie_matrix_subgroup.Ab

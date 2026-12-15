import P.PowerBasisDifferentBound_M94213

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace scaled_corrections_mem_valuation_subring

theorem lie_eq_of_le_of_finrank_le {𝔩 𝔪 : Lie g} (h : 𝔩 ≤ 𝔪) (r : Module.finrank ℚ 𝔪 ≤ Module.finrank ℚ 𝔩) : 𝔩 = 𝔪 :=
  LieSubalgebra.toSubmodule_injective
    (Submodule.eq_of_le_of_finrank_le (S₁ := 𝔩.toSubmodule) (S₂ := 𝔪.toSubmodule) h r)
theorem lie_finrank_mono {𝔩 𝔪 : Lie g} (h : 𝔩 ≤ 𝔪) : Module.finrank ℚ 𝔩 ≤ Module.finrank ℚ 𝔪 :=
  Submodule.finrank_mono (s := 𝔩.toSubmodule) (t := 𝔪.toSubmodule) h
theorem auxiliary_set_mono {𝔩 𝔪 : Lie g} (h : 𝔩 ≤ 𝔪) (τ : WittCoordinateLift g) : analytic_sequence_of_auxiliary_hypotheses 𝔩 τ ⊆ analytic_sequence_of_auxiliary_hypotheses 𝔪 τ :=
  fun _ a => ⟨a.1, Submodule.span_mono (Set.image_mono h) a.2⟩
theorem exists_inverse_mod_level (c0 : uniformized_torsion_subgroup) {ρ : ℂ ≃+* ℂ} {a b : WittCoordinateLift g} {u : ℕ → upper_half_plane_relation g ℤ} (m : GaloisLevelCompatibility ρ a b u) :
    ∀ N, 0 < N → ∃ v, congruent_at_prime N (u N * v) 1 :=
  let ⟨u', _, h⟩ := (c0 g ρ a b u m).1
  fun N hN => ⟨u' N, (h N hN).2.1⟩
theorem finrank_le_lie_finrank (c0 : uniformized_torsion_subgroup) (curve_point_vanishing_of_fiber_hypotheses : vanishing_of_many_curve_points_2) {ρ : ℂ ≃+* ℂ} {a b : WittCoordinateLift g} {u : ℕ → upper_half_plane_relation g ℤ} (m : GaloisLevelCompatibility ρ a b u)
    {𝔩 h_arg_6425 : Lie g} (c : FinitePrefixPermutation u h_arg_6425 𝔩) : Module.finrank ℚ h_arg_6425 ≤ Module.finrank ℚ 𝔩 :=
  (curve_point_vanishing_of_fiber_hypotheses g u m.cyclotomic_exponents_compatible (exists_inverse_mod_level c0 m) h_arg_6425.toSubmodule 𝔩.toSubmodule c).1
theorem congruent_at_prime_of_dvd {ρ : ℂ ≃+* ℂ} {a b x y : WittCoordinateLift g} {u v : ℕ → upper_half_plane_relation g ℤ} (m : GaloisLevelCompatibility ρ a b u) (mv : GaloisLevelCompatibility ρ x y v)
    {N N' : ℕ} (h0 : 0 < N') (d : N ∣ N') (c : congruent_at_prime N' (v N') (u N')) : congruent_at_prime N (v N) (u N) :=
  congruent_at_prime_trans (mv.cyclotomic_exponents_compatible N N' h0 d) (congruent_at_prime_trans (congruent_of_dvd d c) (congruent_at_prime_symm (m.cyclotomic_exponents_compatible N N' h0 d)))

theorem sta_101 (h2 : nondegenerate_matrix_conditions) (h_loc_102 : polynomial_continuity_condition_17) (hlo_156 : lie_normalizer_reduction_2) (h12 : continuous_polynomial_condition_36) (coordinate_bound_of_growth : mv_polynomial_elimination_property) {𝔩 𝔪 : Lie g} {τ x : WittCoordinateLift g}
    {Γ : Subgroup (GermExpressionBound g)} (ht : ultrafilter_bounded 𝔩 τ) (hm : lie_subspace_compatible 𝔪 x) (s : analytic_sequence_of_auxiliary_hypotheses 𝔩 τ ⊆ mem_of_iterate_smul_relation Γ (analytic_sequence_of_auxiliary_hypotheses 𝔪 x))
    (r : Module.finrank ℚ 𝔪 ≤ Module.finrank ℚ 𝔩) : ∃ γ ∈ Γ, RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension γ.1) 𝔪 𝔩 ∧
      arithmeticAction_1 γ.1 '' analytic_sequence_of_auxiliary_hypotheses 𝔪 x = analytic_sequence_of_auxiliary_hypotheses 𝔩 τ ∧ Module.finrank ℚ 𝔩 = Module.finrank ℚ 𝔪 := by
  obtain ⟨γ, hγ, h⟩ := ((coordinate_bound_of_growth g 𝔪 x hm).2 Γ).2 𝔩 τ ht.1 s
  obtain ⟨h_arg_1812, c, r', h'⟩ := move h2 h12 γ 𝔪
  obtain ⟨n, -, e, -⟩ := h' x hm.1
  rw [e] at h
  have : 𝔩 = h_arg_1812 := lie_eq_of_le_of_finrank_le (((hlo_156 g 𝔩 τ).2 ht).2.2 h_arg_1812 _ (n hm) h) (r'.le.trans r)
  subst this
  exact ⟨γ, hγ, c, e.trans ((h_loc_102 g 𝔩 _ (n hm)).2.1 τ (h (h_loc_102 g 𝔩 τ ht.1).1)).2.1.symm, r'⟩

theorem polynomial_reduction_of_finite_count (h2 : nondegenerate_matrix_conditions) (h_loc_102 : polynomial_continuity_condition_17) (hlo_156 : lie_normalizer_reduction_2) (h12 : continuous_polynomial_condition_36) (coordinate_bound_of_growth : mv_polynomial_elimination_property) (alg : multivariate_polynomial_system_condition) (c0 : uniformized_torsion_subgroup) (c1 : exists_dvd_of_box_dimension) (curve_point_vanishing_of_fiber_hypotheses : vanishing_of_many_curve_points_2)
    (integer_ring_criterion_of_saturation : exists_small_kernel_vector_3) (valuation_extension_of_approximation : degree_bound_of_mem_box_1) (tr : F.monomial_parameter_count_condition) : exists_small_irreducible_factor_set_1 := by
  intro g M σ τ τ' u 𝔩 exists_ring_maps_with_nilpotent_images sum_range_mul_projector mk ht
  obtain ⟨𝒯, l⟩ := exists_ring_maps_with_nilpotent_images.2 M exists_ring_maps_with_nilpotent_images.1 dvd_rfl
  have p0 : 0 < 2 * M ^ 2 := by have := exists_ring_maps_with_nilpotent_images.1; positivity
  obtain ⟨u', mk', hu'⟩ := (c0 g σ τ τ' u mk).1
  have fl : flip (conjugate_orbit_condition σ.symm u' (2 * M ^ 2)) = conjugate_orbit_condition σ u (2 * M ^ 2) := by
    funext a b; exact propext ((hu' _ p0).2.2 a b).symm
  obtain ⟨h_arg_1111, x₁, y₁, u₁, t₁, -, m₁, k₁, s₁⟩ := valuation_extension_of_approximation g M σ.symm τ' τ u' 𝔩 τ exists_ring_maps_with_nilpotent_images sum_range_mul_projector mk' ht
  obtain ⟨h_arg_8577, x₂, y₂, finite_index_system_data, t₂, -, m₂, k₂, s₂⟩ := valuation_extension_of_approximation g M σ τ τ' u h_arg_1111 x₁ exists_ring_maps_with_nilpotent_images sum_range_mul_projector mk t₁
  rw [fl] at s₁
  have co := tr _ _ _ _ (c1 g σ τ τ' u M _ mk p0 dvd_rfl)
  have int_109 := (alg g M 𝒯 l).1 𝔩 τ ht.1
  have h_loc_16244 := (alg g M 𝒯 l).1 h_arg_1111 x₁ t₁.1
  have s₀ : mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ) ⊆ F.prime_degree_bounds_map_cast_int_matrix (flip (conjugate_orbit_condition σ u (2 * M ^ 2))) (mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (analytic_sequence_of_auxiliary_hypotheses h_arg_1111 x₁)) := by
    intro p hp
    rw [← (co.2 _ int_109.1.1).2.2.1] at hp
    obtain ⟨q, hq, r⟩ := hp
    exact ⟨q, s₁ hq, r⟩
  have r₁ := finrank_le_lie_finrank c0 curve_point_vanishing_of_fiber_hypotheses m₁ k₁
  have r₂ := finrank_le_lie_finrank c0 curve_point_vanishing_of_fiber_hypotheses m₂ k₂
  obtain ⟨γ, hγ, -, e, r⟩ := sta_101 h2 h_loc_102 hlo_156 h12 coordinate_bound_of_growth ht t₂.1 (((subset_group_saturation h2 _ _).trans s₀).trans s₂) (r₂.trans r₁)
  rw [← period_domain_image_eq h2 hγ (analytic_sequence_subset_cone h_arg_8577 x₂), e] at s₂
  have ch := ((tr _ _ _ _ co.1).2 _ h_loc_16244.1.1).2.2.2.2
  rw [← Set.Subset.antisymm s₀ s₂] at ch
  have em : dyadic_quadratic_valuation_bound h_arg_1111 x₁ = dyadic_quadratic_valuation_bound 𝔩 τ := by
    rw [← int_109.2, ← h_loc_16244.2]; exact congrArg sSup ch.symm
  obtain ⟨δ, -, hδ, lie_comparison_of_sequence_inclusion⟩ := integer_ring_criterion_of_saturation g M σ τ τ' u h_arg_1111 x₁ (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ) exists_ring_maps_with_nilpotent_images mk t₁.1 (h_loc_102 g 𝔩 τ ht.1).1
    (fun M' a b => let ⟨h_arg_14064, l'⟩ := exists_ring_maps_with_nilpotent_images.2 M' a b; (alg g M' h_arg_14064 l').2 𝔩 τ ht.1)
    fun p hp => s₀ (subset_group_saturation h2 _ _ hp)
  obtain ⟨h_arg_6425, -, r', h'⟩ := move h2 h12 δ h_arg_1111
  obtain ⟨-, t, e', d⟩ := h' x₁ t₁.1.1
  rw [e'] at hδ lie_comparison_of_sequence_inclusion
  obtain ⟨-, e₂, d₂⟩ := (h_loc_102 g h_arg_6425 _ (t t₁).1).2.1 τ' hδ
  exact ⟨h_arg_6425, ((hlo_156 g h_arg_6425 _).2 (t t₁)).1 τ' hδ, by omega, by omega, e₂ ▸ lie_comparison_of_sequence_inclusion⟩

theorem polynomial_criterion_of_valuation_bounds (h2 : nondegenerate_matrix_conditions) (h_loc_102 : polynomial_continuity_condition_17) (hlo_156 : lie_normalizer_reduction_2) (h12 : continuous_polynomial_condition_36) (coordinate_bound_of_growth : mv_polynomial_elimination_property) (c0 : uniformized_torsion_subgroup) (c2 : card_common_zeros_le_of_not_dvd) (curve_point_vanishing_of_fiber_hypotheses : vanishing_of_many_curve_points_2) (valuation_extension_of_approximation : degree_bound_of_mem_box_1) :
    curve_critical_locus_bound := by
  intro g M σ τ τ' u 𝔩 h_arg_6425 exists_ring_maps_with_nilpotent_images sum_range_mul_projector mk ht ht' rk lie_comparison_of_sequence_inclusion
  have p0 : 0 < 2 * M ^ 2 := by have := exists_ring_maps_with_nilpotent_images.1; positivity
  have hX' := analytic_sequence_subset_cone h_arg_6425 τ'
  constructor
  · obtain ⟨𝔪, x'', x, finite_index_system_data, t₂, gen, m₂, k₂, s₂⟩ := valuation_extension_of_approximation g M σ τ τ' u h_arg_6425 τ' exists_ring_maps_with_nilpotent_images sum_range_mul_projector mk ht'
    obtain ⟨γ, -, exists_alg_equiv_of_fixed_values, e, -⟩ := sta_101 h2 h_loc_102 hlo_156 h12 coordinate_bound_of_growth ht t₂.1 (Γ := trace_span_of_paired_scalars g M)
      (fun p hp => let ⟨q, hq, r⟩ := lie_comparison_of_sequence_inclusion _ p0 p hp; s₂ ⟨q, subset_group_saturation h2 _ _ hq, r⟩)
      ((finrank_le_lie_finrank c0 curve_point_vanishing_of_fiber_hypotheses m₂ k₂).trans rk.le)
    intro N hN A hA
    obtain ⟨q, hq, u₁, m₁, c₁⟩ := lie_comparison_of_sequence_inclusion N hN (arithmeticAction_1 γ.1 x'') (e ▸ ⟨x'', (h_loc_102 g 𝔪 x'' t₂.1).1, rfl⟩)
    obtain ⟨β, rfl, cβ⟩ := (c0 g σ x'' x finite_index_system_data m₂).2 γ q u₁ m₁
    have valuation_det_le_of_span := (c2 g h_arg_6425 τ' β ht' (gen.2 β hq)).1
    have eA : γ.1 * ((γ⁻¹).1 * A * γ.1) * (γ⁻¹).1 = A := by
      rw [← mul_assoc, ← mul_assoc, val_mul_inv_val, one_mul, mul_assoc, val_mul_inv_val, mul_one]
    obtain ⟨B, hB, coordinate_transform⟩ := k₂ N hN ((γ⁻¹).1 * A * γ.1) ((exists_alg_equiv_of_fixed_values _).2 (by
      rw [inverse_matrix_mul_self, ← germ_value_mul, ← germ_value_mul, eA]; exact hA))
    refine ⟨β.1 * B * (β⁻¹).1, ?_, ?_⟩
    · have := (valuation_det_le_of_span _).1 hB
      rwa [inverse_matrix_mul_self, ← germ_value_mul, ← germ_value_mul] at this
    · have e1 := congruent_iff_eq_add_smul.1 c₁
      have e2 := congruent_iff_eq_add_smul.1 (cβ N hN)
      have spe_100 := congruent_iff_eq_add_smul.1 coordinate_transform
      have finite_prime_condition_of_max_valuation_diff := congrArg (pow_100 N) (val_mul_inv_val γ)
      have integral_polynomial_hypothesis_of_aux_conditions := congrArg (pow_100 N) (inv_val_mul_val β)
      have eval_zero_combination_eq_sq := congrArg (pow_100 N) eA
      rw [congruent_iff_eq_add_smul]
      simp only [map_mul, map_one] at *
      rw [e1] at e2
      generalize pow_100 N (γ⁻¹).1 * pow_100 N A * pow_100 N γ.1 = A' at *
      calc pow_100 N (u N) * pow_100 N A = pow_100 N (u N) * pow_100 N γ.1 * A' * pow_100 N (γ⁻¹).1 := by
            rw [← eval_zero_combination_eq_sq]; simp only [mul_assoc]
        _ = pow_100 N β.1 * (pow_100 N (finite_index_system_data N) * A') * pow_100 N (γ⁻¹).1 := by rw [e2]; simp only [mul_assoc]
        _ = pow_100 N β.1 * pow_100 N B * (pow_100 N (β⁻¹).1 * pow_100 N β.1) * pow_100 N (finite_index_system_data N) * pow_100 N (γ⁻¹).1 := by
            rw [spe_100, integral_polynomial_hypothesis_of_aux_conditions]; simp only [mul_assoc, one_mul, mul_one]
        _ = pow_100 N β.1 * pow_100 N B * pow_100 N (β⁻¹).1 * (pow_100 N β.1 * pow_100 N (finite_index_system_data N)) * pow_100 N (γ⁻¹).1 := by
            simp only [mul_assoc]
        _ = _ := by rw [← e2]; simp only [mul_assoc, finite_prime_condition_of_max_valuation_diff, mul_one]
  · intro τ₁ h₁
    obtain ⟨q₀, -, u₀, m₀, -⟩ := lie_comparison_of_sequence_inclusion 1 one_pos τ₁ h₁
    obtain ⟨Y, -, h⟩ := exists_small_relation_of_card_bound ((coordinate_bound_of_growth g h_arg_6425 τ' ht'.1).1 {q₀} (Set.singleton_subset_iff.2 m₀.tgt) isCompact_singleton)
      (fun Y n => ∃ β : GermExpressionBound g, arithmeticAction_1 (β⁻¹).1 '' analytic_sequence_of_auxiliary_hypotheses h_arg_6425 τ' = Y ∧ ∃ q ∈ analytic_sequence_of_auxiliary_hypotheses h_arg_6425 τ', ∃ v, GaloisLevelCompatibility σ τ₁ q v ∧
        (∀ K, 0 < K → congruent_at_prime K (v K) (β.1 * u₀ K)) ∧ congruent_at_prime n (v n) (u n))
      (fun Y n n' a b ⟨β, e, q, hq, v, mv, c, d⟩ => ⟨β, e, q, hq, v, mv, c, congruent_at_prime_of_dvd mk mv a b d⟩)
      (fun n hn => by
        obtain ⟨q, hq, v, mv, c⟩ := lie_comparison_of_sequence_inclusion n hn τ₁ h₁
        obtain ⟨β, e, cβ⟩ := (c0 g σ τ₁ q₀ u₀ m₀).2 1 q v (by rwa [one_matrix_action h2])
        refine ⟨_, ⟨⟨β⁻¹, rfl⟩, q₀, ⟨q, hq, by rw [e, inverse_arithmetic_action_cancel h2 _ m₀.tgt]⟩, rfl⟩, β, rfl, q, hq, v, mv,
          fun K hK => ?_, c⟩
        have := cβ K hK
        rwa [show v K * (1 : GermExpressionBound g).1 = v K from mul_one _] at this)
    obtain ⟨β, e, q, hq, v, mv, c, d⟩ := h 4 (by norm_num)
    refine ⟨q, hq, v, mv, fun N hN => ?_⟩
    have transpose_mul_form_eq_form_mul : 0 < 4 * N := by omega
    obtain ⟨β', e', q', -, v', h_mem_2556, c', d'⟩ := h (4 * N) transpose_mul_form_eq_form_mul
    have key : ∀ K, 0 < K → K ∣ 4 * N → congruent_at_prime K (v K) ((β * β'⁻¹).1 * u K) := fun K hK hd => by
      refine congruent_at_prime_trans (c K hK) ?_
      have := congruent_intertwiner_mul (congruent_at_prime_refl K (β * β'⁻¹).1) (congruent_at_prime_trans (congruent_at_prime_symm (c' K hK)) (congruent_at_prime_of_dvd mk h_mem_2556 transpose_mul_form_eq_form_mul hd d'))
      rwa [← mul_assoc, show (β * β'⁻¹).1 * β'.1 = β.1 from congrArg Subtype.val (inv_mul_cancel_right β β')] at this
    refine ⟨β * β'⁻¹, ?_, ?_, key N hN (Dvd.intro_left 4 rfl)⟩
    · obtain ⟨w, hw⟩ := exists_inverse_mod_level c0 mk 4 (by norm_num)
      have a := congruent_intertwiner_mul (congruent_at_prime_trans (congruent_at_prime_symm d) (key 4 (by norm_num) (Dvd.intro N rfl))) (congruent_at_prime_refl 4 w)
      have b := congruent_intertwiner_mul (congruent_at_prime_refl 4 (β * β'⁻¹).1) hw
      rw [mul_one, ← mul_assoc] at b
      exact congruent_at_prime_trans (congruent_at_prime_symm b) (congruent_at_prime_trans (congruent_at_prime_symm a) hw)
    · have := inverse_action_image_eq h2 hX' e
      rw [inv_inv] at this
      rw [arithmetic_action_mul_image h2 _ _ hX', e', this]

theorem conj : unlikely_intersection_height_reduction := by
  intro lv sum_range_mul_projector h4 h_loc_102 hlo_156 h_loc_5274 h_lt_190 h_lt_382 c0 curve_point_vanishing_of_fiber_hypotheses polynomial_reduction_of_finite_count polynomial_criterion_of_valuation_bounds polynomial_elimination_of_local_criteria g
  obtain ⟨M₀, p₀, l₀⟩ := lv g
  obtain ⟨M₁, p₁, l₁⟩ := sum_range_mul_projector g
  have exists_ring_maps_with_nilpotent_images : FilteredNilpotentSystem g (M₀ * M₁) := ⟨Nat.mul_pos p₀ p₁, fun M' a b => l₀ M' a ((Dvd.intro M₁ rfl).trans b)⟩
  have h_loc_17176 : genus_polynomial_bound g (M₀ * M₁) := l₁ _ exists_ring_maps_with_nilpotent_images.1 (Dvd.intro_left M₀ rfl)
  have adm : ∀ τ ∈ exi_130 g, SmallRangeSequence (subobject_of_weighted_submodule τ) τ := fun τ h => ((h4 g).2.2.2.2 τ h).1
  have mat_110 : ∀ σ (τ τ' : WittCoordinateLift g) u, GaloisLevelCompatibility σ τ τ' u → ∃ h_arg_5483 h_arg_1952 𝔥 : Lie g, lie_subspace_compatible h_arg_5483 τ ∧ analytic_sequence_of_auxiliary_hypotheses h_arg_5483 τ = analytic_sequence_of_auxiliary_hypotheses (subobject_of_weighted_submodule τ) τ ∧
      ultrafilter_bounded h_arg_1952 τ' ∧ FinitePrefixPermutation u h_arg_5483 h_arg_1952 ∧ SmallRangeSequence 𝔥 τ' ∧ analytic_sequence_of_auxiliary_hypotheses h_arg_1952 τ' ⊆ analytic_sequence_of_auxiliary_hypotheses 𝔥 τ' ∧ dyadic_quadratic_valuation_bound 𝔥 τ' ≤ sd τ := by
    intro σ τ τ' u mk
    obtain ⟨n, mollify_support_and_fderiv, -⟩ := (h_loc_5274 g τ).2.1 _ (adm τ mk.src)
    obtain ⟨h_arg_5483, -, t, e, -⟩ := (hlo_156 g _ τ).1 n
    obtain ⟨h_arg_1952, t', r, d, lie_comparison_of_sequence_inclusion⟩ := polynomial_reduction_of_finite_count g _ σ τ τ' u h_arg_5483 exists_ring_maps_with_nilpotent_images h_loc_17176 mk t
    obtain ⟨x, hx, cm⟩ := Set.Nonempty.of_closure ⟨τ, h_lt_190 g _ τ (adm τ mk.src)⟩
    obtain ⟨x', hx', v, mv, -⟩ := lie_comparison_of_sequence_inclusion 1 one_pos x (by rw [e, ← mollify_support_and_fderiv]; exact hx)
    obtain ⟨n', e', d'⟩ := (h_loc_102 g h_arg_1952 τ' t'.1).2.1 x' hx'
    obtain ⟨𝔥, a, s, -, d''⟩ := (h_loc_5274 g x').2.2.1 h_arg_1952 n'
    obtain ⟨arithmetic_lie_lift, is_homogeneous_det_1, -, padic_series_coeff, -⟩ := (h_loc_5274 g x').2.1 𝔥 a
    rw [e'] at s
    have mem := s (h_loc_102 g h_arg_1952 τ' t'.1).1
    obtain ⟨-, e₂, d₂⟩ := (h_loc_102 g 𝔥 x' arithmetic_lie_lift).2.1 τ' (is_homogeneous_det_1 ▸ mem)
    have z := (h_lt_382 g).2 x' (polynomial_elimination_of_local_criteria g σ x x' v mv cm)
    have le : dyadic_quadratic_valuation_bound h_arg_5483 τ ≤ sd τ := (((h_loc_102 g h_arg_5483 τ t.1).2.2.2.1 _ n).2 e.subset).1
    exact ⟨h_arg_5483, h_arg_1952, 𝔥, t.1, e, t', (polynomial_criterion_of_valuation_bounds g _ σ τ τ' u h_arg_5483 h_arg_1952 exists_ring_maps_with_nilpotent_images h_loc_17176 mk t t' r lie_comparison_of_sequence_inclusion).1, (padic_series_coeff τ').1 mem,
      by rw [e₂, ← is_homogeneous_det_1]; exact s, by omega⟩
  have le : ∀ σ (τ τ' : WittCoordinateLift g) u, GaloisLevelCompatibility σ τ τ' u → sd τ' ≤ sd τ := fun σ τ τ' u mk =>
    let ⟨_, _, 𝔥, _, _, _, _, a, _, d⟩ := mat_110 σ τ τ' u mk
    ((h_loc_5274 g τ').2.1 𝔥 a).2.2.2.2.1.trans d
  intro σ τ τ' u mk
  obtain ⟨u', mk', -⟩ := (c0 g σ τ τ' u mk).1
  have eval_sum_smul_basis : sd τ' = sd τ := le_antisymm (le _ _ _ _ mk) (le _ _ _ _ mk')
  refine ⟨eval_sum_smul_basis, fun 𝔩 t => ?_⟩
  obtain ⟨h_arg_6425, t', r, d, lie_comparison_of_sequence_inclusion⟩ := polynomial_reduction_of_finite_count g _ σ τ τ' u 𝔩 exists_ring_maps_with_nilpotent_images h_loc_17176 mk t
  obtain ⟨k, last⟩ := polynomial_criterion_of_valuation_bounds g _ σ τ τ' u 𝔩 h_arg_6425 exists_ring_maps_with_nilpotent_images h_loc_17176 mk t t' r lie_comparison_of_sequence_inclusion
  refine ⟨h_arg_6425, t', k, r, d, fun hl => ?_, last⟩
  obtain ⟨h_arg_5483, h_arg_1952, 𝔥, n₀, e₀, t₀, k₀, a, s, is_homogeneous_det_1⟩ := mat_110 σ τ τ' u mk
  have n' := ((h_loc_5274 g τ').2.1 _ (adm τ' mk.tgt)).1
  have e₁ : analytic_sequence_of_auxiliary_hypotheses (subobject_of_weighted_submodule τ') τ' = analytic_sequence_of_auxiliary_hypotheses 𝔥 τ' :=
    (((h_loc_102 g _ τ' n').2.2.2.1 𝔥 ((h_loc_5274 g τ').2.1 𝔥 a).1).2
      (auxiliary_set_mono (((h4 g).2.2.2.2 τ' mk.tgt).2 𝔥 a.2.2) τ')).2 (is_homogeneous_det_1.trans eval_sum_smul_basis.ge)
  have l1 : h_arg_1952 ≤ subobject_of_weighted_submodule τ' := ((hlo_156 g h_arg_1952 τ').2 t₀).2.2 _ τ' n' (e₁ ▸ s)
  have exists_square_decomposition_of_quartic : 𝔩 ≤ h_arg_5483 := ((hlo_156 g 𝔩 τ).2 t).2.2 _ τ n₀ (e₀ ▸ auxiliary_set_mono hl τ)
  have k₁ : FinitePrefixPermutation u 𝔩 (h_arg_6425 ⊓ h_arg_1952 : Lie g) :=
    (curve_point_vanishing_of_fiber_hypotheses g u mk.cyclotomic_exponents_compatible (exists_inverse_mod_level c0 mk) 𝔩.toSubmodule h_arg_6425.toSubmodule k).2.1 h_arg_1952.toSubmodule
      fun N hN A hA => k₀ N hN A (exists_square_decomposition_of_quartic hA)
  have := lie_eq_of_le_of_finrank_le (inf_le_left : h_arg_6425 ⊓ h_arg_1952 ≤ h_arg_6425) (r.le.trans (finrank_le_lie_finrank c0 curve_point_vanishing_of_fiber_hypotheses mk k₁))
  exact this ▸ inf_le_right.trans l1

end scaled_corrections_mem_valuation_subring
end SiegelGeometry

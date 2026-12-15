import Mathlib
import P.AnalyticDifferentialConditionHolds_M50568
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem exists_product_ratio_preserving_choice {A κ : Type} {θ : A → κ → ℂ} (c₀ : κ) (𝒰 : Finset κ) {T T' : A} (h : HomogeneousEliminationData (θ T) (θ T')) :
    (∏ k ∈ 𝒰, θ T k ≠ 0 → ∏ k ∈ 𝒰, θ T' k ≠ 0) ∧ coe_div_eq_coeff_div θ c₀ 𝒰 T' = coe_div_eq_coeff_div θ c₀ 𝒰 T := by
  obtain ⟨s, hs, h⟩ := h
  have h1 : ∏ k ∈ 𝒰, θ T' k = s ^ 𝒰.card * ∏ k ∈ 𝒰, θ T k := by
    simp only [h, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const]
  refine ⟨fun h0 => h1 ▸ mul_ne_zero (pow_ne_zero _ hs) h0, funext ?_⟩
  rintro (_ | k)
  · show θ T' c₀ ^ _ / _ = θ T c₀ ^ _ / _
    rw [h1, h, Pi.smul_apply, smul_eq_mul, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ hs)]
  · show θ T' k / θ T' c₀ = θ T k / θ T c₀
    rw [h, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ hs]

theorem analytic_derivative_condition_holds_3 : analytic_derivative_condition_45 := by
  intro exists_square_decomposition_of_quartic analytic_map_condition_holds h_arg_11318 analytic_continuation_of_nondegenerate_matrix h_arg_9854 analytic_criterion combine_algebra_blocks cl analytic_finite_family_condition_1 bracket_map_of_fixed_vector homogeneous_relation_matrix g r M c 𝒯 hG
  classical
  have hB := combine_algebra_blocks g r M c 𝒯 hG
  obtain ⟨pri_108, h_le_1258, 𝓗, hH, -, -, h_loc_3150, -⟩ := homogeneous_relation_matrix g r
  have hA : ∀ k, AnalyticOnNhd ℂ (fun v => co M (sym v) k) (commutator_eq_pairing_smul g r) := fun k => ((hH _).1 (h_loc_3150 M k)).1
  have exists_chart_for_parameter_fiber : ∀ c₀, ∀ v ∈ commutator_eq_pairing_smul g r, co M (sym v) c₀ ≠ 0 → ∃ f : right_index_finset (g + r) → is_admissible_complex_matrix g r M,
      Function.Injective (fderiv ℂ (fun y p => F.exists_intermediate_field_with_indep_generators (co M) c₀ (sym y) (f p)) v) := fun c₀ v wed_100 h0 => by
    have hR : ∀ k, DifferentiableAt ℂ (fun y => F.exists_intermediate_field_with_indep_generators (co M) c₀ (sym y) k) v := fun k =>
      ((hA k v wed_100).div (hA c₀ v wed_100) h0).differentiableAt
    obtain ⟨f, hf⟩ := exists_separating_subfamily
      (fun k => (fderiv ℂ (fun y => F.exists_intermediate_field_with_indep_generators (co M) c₀ (sym y) k) v : invariant_forms_submodule (g + r) →ₗ[ℂ] ℂ)) fun z hz => by
        refine sym_injective_1 ((hB.scalar_eq_zero_of_tangent_relation (sym v) wed_100 (sym z) (fderiv ℂ (fun y => co M (sym y) c₀) v z / co M (sym v) c₀)
          (symmetrization_symmetric z) fun k => ?_).trans invariant_form_coordinates_1.map_zero.symm)
        have h1 := deriv_sym_line (hA k v wed_100).differentiableAt (sym z)
        have h2 : ∀ t : ℂ, sym (scalar_tower_polynomial_comparison (sym v + t • sym z)) = sym v + t • sym z := fun t =>
          sym_of_symmetric (by rw [transpose_add, transpose_smul, symmetrization_symmetric, symmetrization_symmetric])
        have h3 : (fun y => co M (sym y) k) =ᶠ[𝓝 v] (fun y => F.exists_intermediate_field_with_indep_generators (co M) c₀ (sym y) k) * fun y => co M (sym y) c₀ :=
          ((hA c₀ v wed_100).continuousAt.eventually_ne h0).mono fun y hy => (div_mul_cancel₀ _ hy).symm
        simp only [h2, comparison_sym] at h1
        rw [h1, h3.fderiv_eq, fderiv_mul (hR k) (hA c₀ v wed_100).differentiableAt]
        have h4 : fderiv ℂ (fun y => F.exists_intermediate_field_with_indep_generators (co M) c₀ (sym y) k) v z = 0 := hz k
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, h4]
        unfold F.exists_intermediate_field_with_indep_generators
        ring
    refine ⟨f, ?_⟩
    rw [fderiv_pi fun p => hR (f p)]
    exact (injective_iff_map_eq_zero _).2 fun z hz => hf z fun p => congrFun hz p
  refine ⟨exists_chart_for_parameter_fiber, fun 𝒰 h_loc_15676 c₀ hc₀ => ?_⟩
  set Ω : Set (invariant_forms_submodule (g + r)) := sym ⁻¹' coordinate_locus (theta_coordinate_value_pow_four_transform g r) (co M) 𝒰 with h_mem_2487
  have hπ : AnalyticOnNhd ℂ (fun v => ∏ k ∈ 𝒰, co M (sym v) k) (commutator_eq_pairing_smul g r) := ((hH _).1 (finset_prod_mem _ fun k => h_loc_3150 M k)).1
  have eva_108 : ∀ v ∈ Ω, co M (sym v) c₀ ≠ 0 := fun v wed_100 => Finset.prod_ne_zero_iff.1 wed_100.2 _ hc₀
  have hden : ∀ γ ∈ iterated_ratio_analytic_criterion g r M, ∀ v ∈ commutator_eq_pairing_smul g r, (den γ.1 (sym v)).det ≠ 0 := fun γ hγ v wed_100 => by
    obtain ⟨-, γ₀, -, -, h, -⟩ := (analytic_map_condition_holds g r).2.2.1 γ ((hB.mem γ).1 hγ).1
    rw [(h_arg_11318 g r).2.2.1 γ ((hB.mem γ).1 hγ).1, ← h]
    exact (((exists_square_decomposition_of_quartic g).2.1 γ₀).2 _ wed_100.2).1
  have hst : ∀ γ ∈ iterated_ratio_analytic_criterion g r M, ∀ v ∈ Ω, act_on_analytic_coordinates γ v ∈ Ω ∧ coe_div_eq_coeff_div (co M) c₀ 𝒰 (sym (act_on_analytic_coordinates γ v)) = coe_div_eq_coeff_div (co M) c₀ 𝒰 (sym v) := by
    intro γ hγ v wed_100
    obtain ⟨h1, h2⟩ := (hB.mem γ).1 hγ
    obtain ⟨h3, h4⟩ := exists_product_ratio_preserving_choice c₀ 𝒰 (h2 _ wed_100.1)
    rw [h_mem_2487, Set.mem_preimage, ((analytic_criterion _ v).2 γ (hden γ hγ v wed_100.1)).2.1]
    refine ⟨⟨?_, h3 wed_100.2⟩, h4⟩
    rw [(exists_square_decomposition_of_quartic _).1]
    exact ((analytic_continuation_of_nondegenerate_matrix g r _ wed_100.1).2.2.2 _ ((analytic_map_condition_holds g r).2.2.1 γ h1).1).1
  have h_loc_16502 : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, scalar_tower_polynomial_comparison T ∈ commutator_eq_pairing_smul g r := fun T h => by show sym _ ∈ theta_coordinate_value_pow_four_transform g r; rwa [sym_of_symmetric h.1]
  refine ⟨⟨iterated_ratio_analytic_criterion g r M, Ω, fun v => coe_div_eq_coeff_div (co M) c₀ 𝒰 (sym v),
    isOpen_iff_mem_nhds.2 fun v wed_100 => Filter.Eventually.and (pri_108.mem_nhds wed_100.1)
      ((hπ v wed_100.1).continuousAt.eventually_ne wed_100.2), fun γ hγ v wed_100 => hden γ hγ v wed_100.1, hst,
    fun v wed_100 => analyticAt_pi_iff.2 ?_, fun v wed_100 => (exists_chart_for_parameter_fiber c₀ v wed_100.1 (eva_108 v wed_100)).elim fun f hf => ⟨fun p => some (f p), hf⟩,
    fun K hK => ?_⟩, ⟨rfl, rfl, rfl⟩, ⟨fun γ hγ => ⟨((hB.mem γ).1 hγ).1, ?_⟩, fun v wed_100 => wed_100.1, ?_,
      fun v wed_100 v' hv' h => ?_, analytic_finite_family_condition_1 _ _ _ pri_108 h_le_1258 hπ⟩, fun h_ne_zero_348 => ?_⟩
  · rintro (_ | k)
    exacts [((hA c₀ v wed_100.1).pow _).div (hπ v wed_100.1) wed_100.2, (hA k v wed_100.1).div (hA c₀ v wed_100.1) (eva_108 v wed_100)]
  · obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    obtain ⟨K', hK1, hK2, h_loc_1336⟩ := hB.proper {y ∈ closedBall 0 R | 1 ≤ R * ‖∏ k ∈ 𝒰, y k‖}
      ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_closedBall.isClosed_le (by fun_prop) (by fun_prop))
        fun _ h => h.1) fun y hy => uniform_polynomial_of_prod_ne_zero h_loc_15676 fun h0 => by
          have := hy.2
          rw [h0, norm_zero, mul_zero] at this
          exact absurd this (by norm_num)
    have hc : IsCompact (scalar_tower_polynomial_comparison '' K') := hK2.image (continuous_pi fun p => continuous_apply_apply p.1.1 p.1.2)
    have hsub : scalar_tower_polynomial_comparison '' K' ⊆ commutator_eq_pairing_smul g r := by
      rintro _ ⟨T, hT, rfl⟩
      exact h_loc_16502 T (hK1 hT)
    refine ⟨{v ∈ scalar_tower_polynomial_comparison '' K' | ‖co M (sym v)‖ ^ 𝒰.card ≤
      ((2 + R) ^ (𝒰.card + 1)) ^ 𝒰.card * ‖∏ k ∈ 𝒰, co M (sym v) k‖}, fun v wed_100 => ⟨hsub wed_100.1, fun h0 => ?_⟩,
      hc.of_isClosed_subset (hc.isClosed.isClosed_le
        (((continuousOn_pi.2 fun k => (hA k).continuousOn.mono hsub).norm).pow _)
        (continuousOn_const.mul (hπ.continuousOn.mono hsub).norm)) fun _ h => h.1, fun v wed_100 hx => ?_⟩
    · obtain ⟨j, hj⟩ := (hB.off _ (hsub wed_100.1)).2 none
      have := wed_100.2
      rw [h0, norm_zero, mul_zero] at this
      exact absurd this (not_le.2 (pow_pos (norm_pos_iff.2 fun h => hj (congrFun h _)) _))
    · have hle : ∀ j, ‖coe_div_eq_coeff_div (co M) c₀ 𝒰 (sym v) j‖ ≤ R := fun j => (norm_le_pi_norm _ j).trans (hR _ hx)
      obtain ⟨γ, hγ, T, hT, h1⟩ := h_loc_1336 _ wed_100.1 (co M (sym v) c₀)⁻¹ ⟨by
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hR _ hx))]
        exact fun k => (congrArg norm (div_eq_inv_mul _ _)).symm.trans_le (hle (some k)), by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hle none) (norm_nonneg _))
        have h2 := eva_108 v wed_100
        have h3 := wed_100.2
        rw [← norm_mul, ← norm_one (α := ℂ)]
        congr 1
        simp only [coe_div_eq_coeff_div, Option.elim, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, inv_pow]
        field_simp⟩
      have h2 : act_on_analytic_coordinates γ⁻¹ v = scalar_tower_polynomial_comparison T := by
        have h3 := (analytic_criterion _ (scalar_tower_polynomial_comparison T)).2 γ (hden γ hγ _ (h_loc_16502 T (hK1 hT)))
        rw [sym_injective_1 (v := v) (h1.trans (by rw [h3.2.1, sym_of_symmetric (hK1 hT).1])), ← (h3.2.2.2 γ⁻¹).2, inv_mul_cancel,
          (analytic_criterion _ _).1]
      obtain ⟨h4, h5⟩ := hst γ⁻¹ ((iterated_ratio_analytic_criterion g r M).inv_mem hγ) v wed_100
      refine ⟨γ⁻¹, (iterated_ratio_analytic_criterion g r M).inv_mem hγ, ⟨T, hT, h2.symm⟩, ?_⟩
      rw [norm_prod, ← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k hk => 
        ((theta_norm_bounds (X := theta_coordinate_value_pow_four_transform g r) (θ := co M) (T := sym (act_on_analytic_coordinates γ⁻¹ v)) hc₀ h4).2 k hk).trans ?_
      rw [h5]
      gcongr
      exact hR _ hx
  · have hd : ((4 : ℕ) : ℤ) ∣ ((2 * M : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 (hG.field_tower_polynomial_criterion.2.1.mul_left 2)
    exact (hB.symplectic_phase_eq γ hγ).1.imp (fun h i j => hd.trans (h i j)) fun h i j => hd.trans (h.2 i j)
  · obtain ⟨C, hC⟩ := hB.scaled_span_pow_mul_mem
    refine ⟨C * (((𝒰.card + 1) * 4 ^ g : ℕ) : ℝ), fun v wed_100 i j => ?_⟩
    obtain ⟨-, h2⟩ := theta_norm_bounds (X := theta_coordinate_value_pow_four_transform g r) (θ := co M) (T := sym v) hc₀ wed_100
    obtain ⟨T, hT, hT'⟩ := h_loc_15676.1
    rw [mul_assoc, ← Real.log_pow]
    have h_le_389 : 2 ≤ 2 + ‖coe_div_eq_coeff_div (co M) c₀ 𝒰 (sym v)‖ := le_add_of_nonneg_right (norm_nonneg _)
    refine hC _ wed_100.1 T hT _ (h_le_389.trans (le_self_pow₀ (by linarith) (by positivity))) ?_ (fun o => ?_) i j
    · rw [pow_mul, ← hG.base.card T hT, norm_prod, ← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj => h2 _ (hT' j hj)
    · obtain ⟨j, hj⟩ := h_loc_15676.2 o
      exact (h2 _ hj).trans (mul_le_mul (pow_le_pow_right₀ (by linarith) (Nat.le_mul_of_pos_right _ (by positivity)))
        (norm_le_pi_norm (fun c => co M (sym v) (o, c)) j) (norm_nonneg _) (by positivity))
  · obtain ⟨γ, hγ, h1⟩ := hB.sep _ wed_100.1 _ hv'.1 ⟨co M (sym v') c₀ / co M (sym v) c₀,
      div_ne_zero (eva_108 _ hv') (eva_108 _ wed_100), funext fun k => by
        have h3 : co M (sym v) k / _ = co M (sym v') k / _ := congrFun h (some k)
        rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, h3, div_mul_cancel₀ _ (eva_108 _ hv')]⟩
    exact ⟨γ, hγ, by rw [act_on_analytic_coordinates, ← h1, comparison_sym]⟩
  · obtain ⟨v0, height_cons_one_le_sum : v0 ∈ Ω⟩ := h_ne_zero_348
    obtain ⟨𝔭, -, h_prime_4⟩ := (h_arg_9854 g r).2.1
    obtain ⟨P, hP, int_109, hiff⟩ := (bracket_map_of_fixed_vector _ _ (theta_coordinate_value_pow_four_transform g r) (co M) 𝒰 _ hc₀).2 (fun x hx0 hrel => by
      have := (cl g r M c 𝒯 hG 𝔭 _ (h_prime_4 _ height_cons_one_le_sum.1).1).2.2.2 x (uniform_polynomial_of_prod_ne_zero h_loc_15676 hx0)
      rw [(h_prime_4 _ height_cons_one_le_sum.1).2.1] at this
      exact this hrel) (theta_coordinate_value_pow_four_transform g r) ⟨⟨∅, Set.empty_subset _, by simp⟩, ⟨_, height_cons_one_le_sum.1⟩, by
        rintro _ _ ⟨𝒴, h_arg_1822, rfl⟩ ⟨𝒵, h_mem_1222, rfl⟩ hU
        refine or_iff_not_imp_left.2 fun hn T' hT' => ⟨hT', fun Φ' h_analytic_55 => ?_⟩
        obtain ⟨T, hT, hn⟩ := Set.not_subset.1 hn
        obtain ⟨Φ, hΦ, h0⟩ : ∃ Φ ∈ 𝒴, Φ T ≠ 0 := by
          by_contra h
          exact hn ⟨hT, fun Φ hΦ => by_contra fun h1 => h ⟨Φ, hΦ, h1⟩⟩
        have han : ∀ Ψ ∈ F.exists_valuation_comparison_family (co (g := g) (r := r) M), AnalyticOnNhd ℂ (fun v => Ψ (sym v)) (commutator_eq_pairing_smul g r) := by
          rintro _ ⟨k, Q, -, -, rfl⟩ v wed_100
          exact AnalyticAt.aeval_mvPolynomial (fun k => hA k v wed_100) Q
        have := (han Φ' (h_mem_1222 h_analytic_55)).eqOn_zero_of_preconnected_of_eventuallyEq_zero h_le_1258.isPreconnected (h_loc_16502 T hT) (by
          filter_upwards [pri_108.mem_nhds (h_loc_16502 T hT), (han Φ (h_arg_1822 hΦ) _ (h_loc_16502 T hT)).continuousAt.eventually_ne
            (by rwa [sym_of_symmetric hT.1])] with y h1 h2
          exact ((hU h1).resolve_left fun h3 => h2 (h3.2 Φ hΦ)).2 Φ' h_analytic_55) (h_loc_16502 T' hT')
        rw [← sym_of_symmetric hT'.1]
        exact this⟩ ⟨_, height_cons_one_le_sum.1, height_cons_one_le_sum⟩
    refine ⟨P, hP, Set.Subset.antisymm (fun z hz => ?_) ?_⟩
    · obtain ⟨T, hT, rfl⟩ := int_109 hz
      exact ⟨scalar_tower_polynomial_comparison T, by show sym _ ∈ coordinate_locus _ _ _; rwa [sym_of_symmetric hT.1.1], by simp only [sym_of_symmetric hT.1.1]⟩
    · rintro _ ⟨v, wed_100, rfl⟩
      exact (hiff _ wed_100).2 wed_100.1

end is_admissible_matrix.holds_for_admissible_forms

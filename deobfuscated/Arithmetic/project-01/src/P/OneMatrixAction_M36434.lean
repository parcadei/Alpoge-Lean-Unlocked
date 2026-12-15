import Mathlib
import P.AnalyticLocalSection_M21610
import P.ExistsCommonPolynomialDenominator_M63649
import P.ReducedPeriodMatrixMonotone_M57080
import P.OneMatrixAction_M96409

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry
open Matrix Complex

variable {g : ℕ}

private theorem matrix_mul_action_eq_comp_apply (γ δ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    arithmeticAction_1 (γ * δ).1 τ = arithmeticAction_1 γ.1 (arithmeticAction_1 δ.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := nondegenerate_matrix_conditions_hold g
  have hmul : exists_derivation_over_algebraic_extension (γ * δ).1 = exists_derivation_over_algebraic_extension γ.1 * exists_derivation_over_algebraic_extension δ.1 := by
    exact Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [h1, h1, h1, hmul, ((h4 _ (h2 δ).1).2 τ hτ).2.2 _ (h2 γ).1]

private theorem one_matrix_action (τ : WittCoordinateLift g) : arithmeticAction_1 (1 : GermExpressionBound g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := nondegenerate_matrix_conditions_hold g
  have bounded_field_representation_one : exists_derivation_over_algebraic_extension (1 : GermExpressionBound g).1 = 1 := by simp [exists_derivation_over_algebraic_extension]
  rw [h1, bounded_field_representation_one, (h3 τ).1]

private theorem matrix_action_mem_of_maps_le (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) : arithmeticAction_1 γ.1 τ ∈ exi_130 g := by
  obtain ⟨h1, h2, -, h4⟩ := nondegenerate_matrix_conditions_hold g
  rw [h1]
  exact ((h4 _ (h2 γ).1).2 τ hτ).1

private theorem continuous_on_arithmetic_action (γ : GermExpressionBound g) : ContinuousOn (arithmeticAction_1 γ.1) (exi_130 g) := by
  obtain ⟨h1, h2, -, h4⟩ := nondegenerate_matrix_conditions_hold g
  have : arithmeticAction_1 γ.1 = upper_half_plane_action (exists_derivation_over_algebraic_extension γ.1) := funext fun τ => h1 γ.1 τ
  rw [this]
  exact (h4 _ (h2 γ).1).1

private theorem norm_evaluation_le_of_perm_unit {M : ℕ} {σ τ : WittCoordinateLift g} (π : FiniteRelationWitnesses g M ≃ FiniteRelationWitnesses g M) (ζ : FiniteRelationWitnesses g M → ℂ)
    (hζ : ∀ i, ‖ζ i‖ = 1) (s : ℂ) (h : ∀ i, number_field_evaluation_estimate M σ (π i) = s * ζ i * number_field_evaluation_estimate M τ i)
    (T : Finset (FiniteRelationWitnesses g M)) :
    ‖number_field_evaluation_estimate M σ‖ ≤ ‖s‖ * ‖number_field_evaluation_estimate M τ‖ ∧
      ‖exists_bounded_eliminant_of_invariant_family M (T.map π.toEmbedding) σ‖ = ‖s‖ ^ T.card * ‖exists_bounded_eliminant_of_invariant_family M T τ‖ := by
  constructor
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    rw [← π.apply_symm_apply j, h, norm_mul, norm_mul, hζ, mul_one]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (norm_nonneg _)
  · simp only [exists_bounded_eliminant_of_invariant_family, Finset.prod_map, Equiv.coe_toEmbedding, h, norm_prod, norm_mul, hζ,
      Finset.prod_mul_distrib, Finset.prod_const, norm_pow, one_pow, mul_one]

theorem differential_continuity_condition_holds : signed_level_compact_cover_criterion := by
  intro g M 𝒯 hL ε hε
  obtain ⟨-, hnormal, hfin, -⟩ := binary_map_spec g M 𝒯 hL
  obtain ⟨hM, -, c, c', -, hc', hcc, -, h_loc_10644, -, hB⟩ := hL
  obtain ⟨-, h_loc_3218, h_loc_9134, -, -⟩ := lie_comparison_witness g
  obtain ⟨C, δ, hδ, h_mem_1416⟩ := hB.decay
  set R : ℝ := -Real.log (ε * δ ^ 4 ^ g / C) / δ with hR
  set K₀ : Set (WittCoordinateLift g) := {σ | Med_100 c' σ ∧ witt_lift_scale σ ≤ R}
  have h_subset_28 : K₀ ⊆ exi_130 g := fun σ hσ => hσ.1.1
  set reps : Set (GermExpressionBound g) := Set.range fun q : GermExpressionBound g ⧸ trace_span_of_paired_scalars g M => q.out
  have h_finite_93 : reps.Finite := Set.finite_range _
  refine ⟨⋃ r ∈ reps, arithmeticAction_1 r.1 '' K₀, ?_, ?_, ?_⟩
  · exact Set.iUnion₂_subset fun r _ => Set.image_subset_iff.2 fun σ hσ => matrix_action_mem_of_maps_le r (h_subset_28 hσ)
  · exact h_finite_93.isCompact_biUnion fun r _ =>
      (h_loc_9134 c' R hc').image_of_continuousOn ((continuous_on_arithmetic_action r).mono h_subset_28)
  intro T hT τ hτ hineq
  obtain ⟨γ, hγ⟩ := h_loc_10644 τ hτ
  have hσ : Med_100 c' (arithmeticAction_1 γ.1 τ) := h_loc_3218 c c' _ hc' hcc hγ
  obtain ⟨π, ζ, hζ, h_loc_16457, hs⟩ := hB.mono γ
  obtain ⟨s, -, hsi⟩ := hs τ hτ
  have h_loc_9076 : ∀ i, ‖ζ i‖ = 1 := fun i =>
    norm_eq_one_of_pow_eq_one (hζ i) (mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne'))
  obtain ⟨hnorm, h_loc_15538⟩ := norm_evaluation_le_of_perm_unit π ζ h_loc_9076 s hsi T
  rw [hB.card T hT] at h_loc_15538
  have h_loc_12721 : ε * ‖number_field_evaluation_estimate M (arithmeticAction_1 γ.1 τ)‖ ^ 4 ^ g ≤ ‖exists_bounded_eliminant_of_invariant_family M (T.map π.toEmbedding) (arithmeticAction_1 γ.1 τ)‖ := by
    rw [h_loc_15538]
    calc ε * ‖number_field_evaluation_estimate M (arithmeticAction_1 γ.1 τ)‖ ^ 4 ^ g ≤ ε * (‖s‖ * ‖number_field_evaluation_estimate M τ‖) ^ 4 ^ g := by gcongr
      _ = ‖s‖ ^ 4 ^ g * (ε * ‖number_field_evaluation_estimate M τ‖ ^ 4 ^ g) := by ring
      _ ≤ ‖s‖ ^ 4 ^ g * ‖exists_bounded_eliminant_of_invariant_family M T τ‖ := by gcongr
  obtain ⟨⟨i, hi⟩, -, h_arg_1631⟩ := h_mem_1416 _ hσ
  have hei_109 : ε * δ ^ 4 ^ g ≤ C * Real.exp (-(δ * witt_lift_scale (arithmeticAction_1 γ.1 τ))) := by
    calc ε * δ ^ 4 ^ g ≤ ε * ‖number_field_evaluation_estimate M (arithmeticAction_1 γ.1 τ)‖ ^ 4 ^ g := by
          gcongr
          exact hi.trans (norm_le_pi_norm _ i)
      _ ≤ _ := h_loc_12721
      _ ≤ _ := h_arg_1631 _ (h_loc_16457 T hT)
  have hpos : 0 < ε * δ ^ 4 ^ g := by positivity
  have hC : 0 < C := by
    by_contra hC
    have : C * Real.exp (-(δ * witt_lift_scale (arithmeticAction_1 γ.1 τ))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hC) (Real.exp_pos _).le
    linarith
  have trace_bound_of_entry_bounds : witt_lift_scale (arithmeticAction_1 γ.1 τ) ≤ R := by
    have h1 : ε * δ ^ 4 ^ g / C ≤ Real.exp (-(δ * witt_lift_scale (arithmeticAction_1 γ.1 τ))) := by
      rw [div_le_iff₀ hC]; linarith
    have h2 := Real.log_le_log (div_pos hpos hC) h1
    rw [Real.log_exp] at h2
    rw [hR, le_div_iff₀ hδ]
    linarith
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (trace_span_of_paired_scalars g M) γ⁻¹
  set r : GermExpressionBound g := (QuotientGroup.mk γ⁻¹ : GermExpressionBound g ⧸ trace_span_of_paired_scalars g M).out
  refine ⟨r * h⁻¹ * r⁻¹, hnormal.conj_mem _ (inv_mem h.2) r, arithmeticAction_1 r.1 (arithmeticAction_1 γ.1 τ),
    Set.mem_biUnion ⟨_, rfl⟩ ⟨_, ⟨hσ, trace_bound_of_entry_bounds⟩, rfl⟩, ?_⟩
  have h_ne_zero_788 : arithmeticAction_1 γ.1 τ ∈ exi_130 g := hσ.1
  rw [← matrix_mul_action_eq_comp_apply _ _ h_ne_zero_788, ← matrix_mul_action_eq_comp_apply _ _ hτ]
  have : r * h⁻¹ * r⁻¹ * r * γ = 1 := by rw [hh, Subgroup.coe_inv]; group
  rw [this, one_matrix_action]

end SiegelGeometry

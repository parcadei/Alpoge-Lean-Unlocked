import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone

namespace prime_index_condition

variable {A : MaskedCoefficientBounds} {n : ℕ}

theorem residue_mem_integral_filtration (U : A.M.Sub Unit) : weighted_atlas_transform.is_bounded_integral_filtration (Mri_100.algebraic_independent_of_adjoin_eq_top U : A.M.F) 1 := by
  refine ⟨fun a => ?_, Mri_100.step_eq_top_of_nonpos U (by norm_num),
    Mri_100.step_eq_bot_of_one_lt U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [Mri_100.single_step_apply, h₀, h₁]

theorem degree_nat_smul (N : ℕ) (y : A.M.F) : A.D ((N : ℝ≥0) • y) = N * A.D y := by
  have e := A.density_shift_smul (N : ℝ≥0) 0 y
  rw [Mri_100.scalar_action_zero] at e
  rw [e, NNReal.coe_natCast]

theorem norm_action_invariant (g : configuration_permutation_subgroup) (y : A.M.F) : isi_100 (A.toNormalizedMeasureAction.aeval_preserves_congruence g y).exists_maximal_ideal_of_valuation = isi_100 y.exists_maximal_ideal_of_valuation := by
  have e : (A.toNormalizedMeasureAction.aeval_preserves_congruence g y).exists_maximal_ideal_of_valuation = A.toNormalizedMeasureAction.aeval_preserves_congruence g y.exists_maximal_ideal_of_valuation := by
    rw [Mri_100.exists_maximal_ideal_of_valuation, A.toNormalizedMeasureAction.projection_coloring_invariant]; rfl
  rw [e, MetricCone.isi_100, MetricCone.isi_100, ← (A.toNormalizedMeasureAction.isometry_configuration_permutation g).dist_eq y.exists_maximal_ideal_of_valuation 0,
    A.toNormalizedMeasureAction.eventually_bounded_scaled_displacement]

end prime_index_condition

namespace BlockMatrixModel.ScaleSeparationBounds_1
variable {A : MaskedCoefficientBounds} {n : ℕ} {K : BlockMatrixModel A n} (h : K.ScaleSeparationBounds_1)
include h

private theorem integral_bound_le_threshold : K.S.scaled_observable_preserves_invariant_tensors ≤ K.D₀ :=
  h.scaled_observable_preserves_invariant_tensors.trans ((div_le_self h.scale_j_pos.le (h.one_le_relation_prime_pow 60)).trans h.low.2.2.1)

private theorem subspace_condition_of_small_complexity {c : ℕ} {y : A.M.F} (hy : K.sequence_level_condition c y) (hc : c ≤ K.Q ^ 200) :
    K.S.wit_100 y := by
  obtain ⟨exists_map_of_commuting_action, hI, hD⟩ := hy
  have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 200 := by exact_mod_cast hc
  have h_loc_7310 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.one_le_power_representation
  refine ⟨exists_map_of_commuting_action, hI.mono ((Nat.mul_le_mul_right _ hc).trans h.low.1), hD.trans ?_⟩
  calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.D₀ := mul_le_mul_of_nonneg_right hc' h.base_constant_pos.le
    _ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.prime_pow_pos 200).le h_loc_7310) h.base_constant_pos.le
    _ ≤ K.S.auxiliary_matrix_minor := h.low.2.1

private theorem projector_mem_poly_subspace {y : A.M.F} (hy : K.AdjointInvariantProjector y) : K.S.wit_100 y := by
  obtain ⟨exists_map_of_commuting_action, hI, hD⟩ := hy
  have family_projection_1 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have q : K.Q ^ 10 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by have := h.hundred_le_Q; omega) (by norm_num)
  refine ⟨exists_map_of_commuting_action, hI.mono ((Nat.mul_le_mul_right _ q).trans h.low.1), hD.trans ?_⟩
  calc (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.base_pow_mono (by norm_num)) family_projection_1)
          h.base_constant_pos.le
    _ ≤ K.S.auxiliary_matrix_minor := h.low.2.1

private theorem projector_criteria_of_height_transfer (transfer : HeightTransfer_1) : SmallHeightProjectorCriteria K := by
  have padic_field_derivation := h.base_constant_pos
  have family_projection_1 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have h_loc_7310 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.one_le_power_representation
  have scaled_observable_preserves_invariant_tensors := h.integral_bound_le_threshold
  refine ⟨fun c y hy hc => h.subspace_condition_of_small_complexity hy hc, ?mid, fun y hy => h.projector_mem_poly_subspace hy, ?mono, ?mv, ?box,
    ?smul, ?dist_segment_le_max, ?step, ?ind, ?zero⟩
  case mid =>
    intro c y hy hc
    obtain ⟨exists_map_of_commuting_action, hI, hD⟩ := hy
    have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 10 := by exact_mod_cast hc
    refine ⟨exists_map_of_commuting_action, hI.mono (Nat.mul_le_mul_right _ hc), hD.trans ?_⟩
    calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.D₀ := mul_le_mul_of_nonneg_right hc' padic_field_derivation.le
      _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.prime_pow_pos 10).le h_loc_7310) padic_field_derivation.le
  case mono =>
    intro c c' y hy hcc
    obtain ⟨exists_map_of_commuting_action, hI, hD⟩ := hy
    exact ⟨exists_map_of_commuting_action, hI.mono (Nat.mul_le_mul_right _ hcc),
      hD.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcc) padic_field_derivation.le)⟩
  case mv =>
    intro g y exists_map_of_commuting_action
    have hD : A.D (g • y) = A.D y := A.degree_invariant_of_weight_parity g exists_map_of_commuting_action
    refine ⟨hD, prime_index_condition.norm_action_invariant g y, fun c hy => ?_, fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨-, hI, hlo_117⟩ := hy
      exact ⟨exists_map_of_commuting_action.aeval_preserves_congruence g, RealScaleEstimates.bounded_filtration_permute hI g, hD ▸ hlo_117⟩
    · obtain ⟨-, hI, hlo_117⟩ := hy
      exact ⟨exists_map_of_commuting_action.aeval_preserves_congruence g, RealScaleEstimates.bounded_filtration_permute hI g, hD ▸ hlo_117⟩
    · obtain ⟨-, hI, hlo_117⟩ := hy
      exact ⟨exists_map_of_commuting_action.aeval_preserves_congruence g, RealScaleEstimates.bounded_filtration_permute hI g, hD ▸ hlo_117⟩
  case box =>
    intro c c' y y' hy hy' hcc
    have q : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by have := h.hundred_le_Q; omega) (by norm_num)
    have hc : c ≤ K.Q ^ 200 := by omega
    have hc' : c' ≤ K.Q ^ 200 := by omega
    have hB := (transfer K.S y y' (h.subspace_condition_of_small_complexity hy hc) (h.subspace_condition_of_small_complexity hy' hc')).1
    obtain ⟨exists_map_of_commuting_action, hI, hD⟩ := hy
    obtain ⟨h_loc_5030, hI', hD'⟩ := hy'
    refine ⟨exists_map_of_commuting_action.box h_loc_5030, (hI.box hI').mono ?_, ?_⟩
    · rw [← add_mul]
      exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    push_cast
    linarith
  case smul =>
    intro N c y hy
    obtain ⟨exists_map_of_commuting_action, hI, hD⟩ := hy
    refine ⟨exists_map_of_commuting_action.smul _, by rw [mul_assoc]; exact hI.smul N, ?_⟩
    rw [prime_index_condition.degree_nat_smul, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg N)
  case dist_segment_le_max =>
    intro y hy
    obtain ⟨exists_map_of_commuting_action, hI, hD⟩ := hy
    refine ⟨exists_map_of_commuting_action.smul _, (hI.smul K.k).mono (by rw [one_mul]; exact h.nodes.2.1), ?_⟩
    rw [Nat.cast_one, one_mul, prime_index_condition.degree_nat_smul]
    exact (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _)).trans h.nodes.2.2.1
  case step =>
    intro c y l hy
    obtain ⟨exists_map_of_commuting_action, hI, hD⟩ := hy
    exact ⟨exists_map_of_commuting_action.2 l, (K.S.exists_bihomogeneous_coordinates.box.step y _ l exists_map_of_commuting_action hI).trans hD⟩
  case ind =>
    intro N T x hT exists_weighted_homogeneous_monic_relation hN hx
    have h_le_2899 := h.subspace_condition_of_small_complexity hx (h.one_le_q_pow 200)
    obtain ⟨fx, h_loc_23475, hne_103⟩ := hx
    have transform_polynomial_pair : A.type_a_weight_parity_condition ((N : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T) := (MaskedCoefficientBounds.type_a_weight_parity_condition.algebraic_independent_of_adjoin_eq_top hT).smul _
    have h_loc_15040 : weighted_atlas_transform.is_bounded_integral_filtration ((N : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T : A.M.F) (N * 1) :=
      (prime_index_condition.residue_mem_integral_filtration T).smul N
    have hN' : (N : ℝ) ≤ K.ρ := by exact_mod_cast hN
    have h_loc_2431 : (0 : ℝ) ≤ (K.Q : ℝ) ^ 9 * K.D₀ := mul_nonneg (h.prime_pow_pos 9).le padic_field_derivation.le
    have h_loc_14607 : A.D ((N : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T) ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by
      rw [prime_index_condition.degree_nat_smul, A.residual_rank_eq_neg]
      calc (N : ℝ) * -A.finrank_adjoin_le_card_of_galois_labels T ≤ N * ((K.Q : ℝ) ^ 9 * K.D₀) :=
            mul_le_mul_of_nonneg_left exists_weighted_homogeneous_monic_relation (Nat.cast_nonneg _)
        _ ≤ K.ρ * ((K.Q : ℝ) ^ 9 * K.D₀) := mul_le_mul_of_nonneg_right hN' h_loc_2431
        _ = (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
    have h_le_6935 : (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.base_pow_mono (by norm_num)) family_projection_1) padic_field_derivation.le
    have h_le_5239 : 2 ≤ K.Q ^ 10 :=
      le_trans (by norm_num) (h.mul_pow_le_geometric_moment (i := 0) (j := 10) (by norm_num))
    have h_le_6633 : K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.le_mul_of_pos_left _ (by omega)
    have h_loc_8730 : K.AdjointInvariantProjector ((N : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T) :=
      ⟨transform_polynomial_pair, h_loc_15040.mono (by rw [mul_one]; exact hN.trans h_le_6633), h_loc_14607.trans h_le_6935⟩
    refine ⟨h_loc_8730, ?_⟩
    have hB := (transfer K.S x _ h_le_2899 (h.projector_mem_poly_subspace h_loc_8730)).1
    have two : 2 * K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.mul_le_mul_right _ h_le_5239
    refine ⟨fx.box transform_polynomial_pair, (h_loc_23475.box h_loc_15040).mono (by omega), ?_⟩
    have scaled_corrections_mem_valuation_subring : K.D₀ ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ :=
      le_mul_of_one_le_left padic_field_derivation.le (one_le_mul_of_one_le_of_one_le (h.one_le_relation_prime_pow 9) h_loc_7310)
    have h_loc_20740 : 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := by
      have e := h.mul_pow_le_of_mul_le (i := 9) (j := 10) (by norm_num)
      calc 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) = 100 * (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
        _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e family_projection_1) padic_field_derivation.le
    rw [Nat.cast_one, one_mul] at hne_103
    linarith
  case zero =>
    refine ⟨MaskedCoefficientBounds.type_a_weight_parity_condition.exists_bounded_local_ideal_expansion, by rw [zero_mul]; exact weighted_atlas_transform.is_bounded_integral_filtration.exists_bounded_local_ideal_expansion, ?_⟩
    rw [A.degree_zero_1, Nat.cast_zero, zero_mul]

end BlockMatrixModel.ScaleSeparationBounds_1

theorem core_assumption_holds : core_assumption_1 := fun transfer _ _ _ h => h.projector_criteria_of_height_transfer transfer

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

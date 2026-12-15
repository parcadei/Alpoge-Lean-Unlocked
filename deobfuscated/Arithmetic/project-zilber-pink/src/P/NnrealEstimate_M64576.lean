import P.ModelLiftingPrinciples_M74246
import P.PrimePowPos_M66878

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ}

theorem residue_mem_integral_filtration (U : A.M.Sub Unit) : weighted_atlas_transform.is_bounded_integral_filtration (Mri_100.algebraic_independent_of_adjoin_eq_top U : A.M.F) 1 := by
  refine ⟨fun a => ?_, Mri_100.step_eq_top_of_nonpos U (by norm_num), Mri_100.step_eq_bot_of_one_lt U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [Mri_100.single_step_apply, h₀, h₁]

theorem degree_nat_smul (N : ℕ) (y : A.M.F) : d.D ((N : ℝ≥0) • y) = N * d.D y := by
  have e := d.density_shift_smul (N : ℝ≥0) 0 y
  rw [Mri_100.scalar_action_zero] at e
  rw [e, NNReal.coe_natCast]

theorem neg_step_degree_le_total {y : A.M.F} {R : ℕ} (exists_map_of_commuting_action : A.type_a_weight_parity_condition y) (hy : weighted_atlas_transform.is_bounded_integral_filtration y R) (l : ℤ) :
    -d.deg (y.step l) ≤ d.D y := by
  have sum := d.divisor_weight_eq_neg_sum (DenseRationalPlaceSystem.LocalDivisorSpaces.triv A) exists_map_of_commuting_action hy
  simp only [d.log_triv_eq_degree, d.trivial_divisor_degree] at sum
  rw [sum, ← Finset.sum_neg_distrib]
  by_cases hl : l ∈ Finset.Ioc (-(R : ℤ)) R
  · exact Finset.single_le_sum (f := fun i : ℤ => -d.deg (y.step i))
      (fun i _ => neg_nonneg.2 (d.nonpos _ (exists_map_of_commuting_action.2 _))) hl
  · have zero : -d.deg (y.step l) = 0 := by
      rcases le_or_gt l (-(R : ℤ)) with hle | hgt
      · have mono := y.anti (show ((l : ℤ) : ℝ) ≤ -(R : ℝ) by exact_mod_cast hle)
        rw [hy.2.1] at mono
        rw [top_le_iff.1 mono, d.degree_top_1, neg_zero]
      · have hR : (R : ℤ) + 1 ≤ l := by
          by_contra hc
          exact hl (Finset.mem_Ioc.2 ⟨hgt, by omega⟩)
        have mono := y.anti (show (R : ℝ) + 1 ≤ ((l : ℤ) : ℝ) by exact_mod_cast hR)
        rw [hy.2.2] at mono
        rw [le_bot_iff.1 mono, d.degree_bound_of_coordinates_mem, neg_zero]
    rw [zero]
    exact Finset.sum_nonneg fun i _ => neg_nonneg.2 (d.nonpos _ (exists_map_of_commuting_action.2 _))

theorem complexity_sum_le_1 {C : ℝ} (hC : d.measure_bound_condition C) {y z : A.M.F} {R : ℕ} (hR : 1 ≤ R) (exists_map_of_commuting_action : A.type_a_weight_parity_condition y) (finite_of_separating_valuations : A.type_a_weight_parity_condition z)
    (hy : weighted_atlas_transform.is_bounded_integral_filtration y R) (hz : weighted_atlas_transform.is_bounded_integral_filtration z R) :
    d.D (y ⊞₂ z) ≤ d.D y + d.D z + C * R * Real.log (2 * R / 1) := by
  have h := d.local_divisor_weight_add_le (DenseRationalPlaceSystem.LocalDivisorSpaces.triv A) hC one_pos (by exact_mod_cast hR) exists_map_of_commuting_action finite_of_separating_valuations (scale_radius_one_iff.2 hy)
    (scale_radius_one_iff.2 hz)
  simpa only [d.log_triv_eq_degree] using h

namespace BlockMatrixModel.ScaleSeparationBounds_1
variable {K : BlockMatrixModel d n} (h : K.ScaleSeparationBounds_1)
include h

theorem sum_log_bounds_le : K.S.c₀ * K.S.ThetaAdditionLaw * Real.log (2 * K.S.ThetaAdditionLaw / 1) ≤ K.D₀ := by
  have c0 : 0 ≤ K.S.c₀ := K.S.hA.nonneg
  have maximal_valuation_difference : (1 : ℝ) ≤ K.S.ThetaAdditionLaw := by exact_mod_cast K.S.one_le
  have eta_100 : Real.log (2 * K.S.ThetaAdditionLaw / 1) ≤ 2 * K.S.ThetaAdditionLaw := by
    rw [div_one]
    exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h_loc_9347 : K.J / (K.Q : ℝ) ^ 60 ≤ K.J := div_le_self h.scale_j_pos.le (h.one_le_relation_prime_pow 60)
  calc K.S.c₀ * K.S.ThetaAdditionLaw * Real.log (2 * K.S.ThetaAdditionLaw / 1) ≤ K.S.c₀ * K.S.ThetaAdditionLaw * (2 * K.S.ThetaAdditionLaw) :=
        mul_le_mul_of_nonneg_left eta_100 (mul_nonneg c0 (Nat.cast_nonneg _))
    _ = 2 * K.S.c₀ * (K.S.ThetaAdditionLaw : ℝ) ^ 2 := by ring
    _ ≤ K.D₀ := h.scaled_observable_preserves_invariant_tensors.trans (h_loc_9347.trans h.low.2.2.1)

theorem bounded_integral_filtration_at_level {y : A.M.F} {c : ℕ} (hy : weighted_atlas_transform.is_bounded_integral_filtration y (c * K.ρ)) (hc : c ≤ K.Q ^ 60) : weighted_atlas_transform.is_bounded_integral_filtration y K.S.ThetaAdditionLaw :=
  hy.mono ((Nat.mul_le_mul_right _ hc).trans h.low.1)

theorem mul_scale_le_auxiliary_minor {c : ℕ} (hc : c ≤ K.Q ^ 60) : (c : ℝ) * K.D₀ ≤ K.S.auxiliary_matrix_minor := by
  have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 60 := by exact_mod_cast hc
  have h_loc_7310 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.one_le_power_representation
  calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 60 * K.D₀ := mul_le_mul_of_nonneg_right hc' h.base_constant_pos.le
    _ ≤ (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.prime_pow_pos 60).le h_loc_7310) h.base_constant_pos.le
    _ ≤ K.S.auxiliary_matrix_minor := h.low.2.1

theorem projector_criteria_of_height_transfer : SmallHeightProjectorCriteria K := by
  have padic_field_derivation := h.base_constant_pos
  have family_projection_1 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have h_loc_7310 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.one_le_power_representation
  refine ⟨?low, ?mid, ?h_arg_11202, ?mono, ?mv, ?box, ?smul, ?dist_segment_le_max, ?step, ?ind, ?zero⟩
  case low =>
    intro c y hy hc
    obtain ⟨exists_map_of_commuting_action, hI, hD⟩ := hy
    exact ⟨exists_map_of_commuting_action, h.bounded_integral_filtration_at_level hI hc, hD.trans (h.mul_scale_le_auxiliary_minor hc)⟩
  case mid =>
    intro c y hy hc
    obtain ⟨exists_map_of_commuting_action, hI, hD⟩ := hy
    have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 10 := by exact_mod_cast hc
    refine ⟨exists_map_of_commuting_action, hI.mono (Nat.mul_le_mul_right _ hc), hD.trans ?_⟩
    calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.D₀ := mul_le_mul_of_nonneg_right hc' padic_field_derivation.le
      _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.prime_pow_pos 10).le h_loc_7310) padic_field_derivation.le
  case h_arg_11202 =>
    intro y hy
    obtain ⟨exists_map_of_commuting_action, hI, hD⟩ := hy
    have q : K.Q ^ 10 ≤ K.Q ^ 60 := Nat.pow_le_pow_right (by have := h.hundred_le_Q; omega) (by norm_num)
    refine ⟨exists_map_of_commuting_action, h.bounded_integral_filtration_at_level hI q, hD.trans ?_⟩
    calc (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.base_pow_mono (by norm_num)) family_projection_1) padic_field_derivation.le
      _ ≤ K.S.auxiliary_matrix_minor := h.low.2.1
  case mono =>
    intro c c' y hy hcc
    obtain ⟨exists_map_of_commuting_action, hI, hD⟩ := hy
    exact ⟨exists_map_of_commuting_action, hI.mono (Nat.mul_le_mul_right _ hcc),
      hD.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcc) padic_field_derivation.le)⟩
  case mv =>
    intro g y exists_map_of_commuting_action
    have hD : d.D (g • y) = d.D y := d.degree_invariant_of_weight_parity g exists_map_of_commuting_action
    refine ⟨hD, coprime_power_twist_height_bound.norm_action_invariant g y, fun c hy => ?_, fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨-, hI, hlo_117⟩ := hy
      exact ⟨exists_map_of_commuting_action.aeval_preserves_congruence g, RealScaleEstimates.bounded_filtration_permute hI g, hD ▸ hlo_117⟩
    · obtain ⟨hI, hlo_117⟩ := hy
      exact ⟨RealScaleEstimates.bounded_filtration_permute hI g, hD ▸ hlo_117⟩
    · obtain ⟨-, hI, hlo_117⟩ := hy
      exact ⟨exists_map_of_commuting_action.aeval_preserves_congruence g, RealScaleEstimates.bounded_filtration_permute hI g, hD ▸ hlo_117⟩
  case box =>
    intro c c' y y' hy hy' hcc
    obtain ⟨exists_map_of_commuting_action, hI, hD⟩ := hy
    obtain ⟨h_loc_5030, hI', hD'⟩ := hy'
    have hc : c ≤ K.Q ^ 60 := le_trans (Nat.le_add_right _ _) hcc
    have hc' : c' ≤ K.Q ^ 60 := le_trans (Nat.le_add_left _ _) hcc
    have hB := complexity_sum_le_1 K.S.hA.box K.S.one_le exists_map_of_commuting_action h_loc_5030 (h.bounded_integral_filtration_at_level hI hc) (h.bounded_integral_filtration_at_level hI' hc')
    refine ⟨exists_map_of_commuting_action.box h_loc_5030, (hI.box hI').mono (by rw [← add_mul]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)), ?_⟩
    have scaled_observable_preserves_invariant_tensors := h.sum_log_bounds_le
    push_cast
    linarith
  case smul =>
    intro N c y hy
    obtain ⟨exists_map_of_commuting_action, hI, hD⟩ := hy
    refine ⟨exists_map_of_commuting_action.smul _, by rw [mul_assoc]; exact hI.smul N, ?_⟩
    rw [degree_nat_smul, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg N)
  case dist_segment_le_max =>
    intro y exists_map_of_commuting_action hy
    obtain ⟨hI, hD⟩ := hy
    refine ⟨exists_map_of_commuting_action.smul _, (hI.smul K.k).mono (by rw [one_mul]; exact h.nodes.2.1), ?_⟩
    rw [Nat.cast_one, one_mul, degree_nat_smul]
    exact (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _)).trans h.nodes.2.2
  case step =>
    intro c y l hy
    obtain ⟨exists_map_of_commuting_action, hI, hD⟩ := hy
    exact ⟨exists_map_of_commuting_action.2 l, (neg_step_degree_le_total exists_map_of_commuting_action hI l).trans hD⟩
  case ind =>
    intro N T x hT exists_weighted_homogeneous_monic_relation hN hx
    obtain ⟨fx, h_loc_23475, hne_103⟩ := hx
    have transform_polynomial_pair : A.type_a_weight_parity_condition ((N : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T) := (DenseRationalPlaceSystem.type_a_weight_parity_condition.algebraic_independent_of_adjoin_eq_top hT).smul _
    have h_loc_15040 : weighted_atlas_transform.is_bounded_integral_filtration ((N : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T : A.M.F) (N * 1) := (residue_mem_integral_filtration T).smul N
    have hN' : (N : ℝ) ≤ K.ρ := by exact_mod_cast hN
    have h_loc_2431 : (0 : ℝ) ≤ (K.Q : ℝ) ^ 9 * K.D₀ := mul_nonneg (h.prime_pow_pos 9).le padic_field_derivation.le
    have h_loc_14607 : d.D ((N : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T) ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by
      rw [degree_nat_smul, d.residual_rank_eq_neg]
      calc (N : ℝ) * -d.deg T ≤ N * ((K.Q : ℝ) ^ 9 * K.D₀) := mul_le_mul_of_nonneg_left exists_weighted_homogeneous_monic_relation (Nat.cast_nonneg _)
        _ ≤ K.ρ * ((K.Q : ℝ) ^ 9 * K.D₀) := mul_le_mul_of_nonneg_right hN' h_loc_2431
        _ = (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
    have h_le_6935 : (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.base_pow_mono (by norm_num)) family_projection_1) padic_field_derivation.le
    have h_le_5239 : 2 ≤ K.Q ^ 10 := le_trans (by norm_num) (h.mul_pow_le_geometric_moment (i := 0) (j := 10) (by norm_num))
    have h_le_6633 : K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.le_mul_of_pos_left _ (by omega)
    refine ⟨⟨transform_polynomial_pair, h_loc_15040.mono (by rw [mul_one]; exact hN.trans h_le_6633), h_loc_14607.trans h_le_6935⟩, ?_⟩
    have hq : (1 : ℕ) ≤ K.Q ^ 60 := h.one_le_q_pow 60
    have h_le_8132 : K.ρ ≤ K.S.ThetaAdditionLaw := le_trans (Nat.le_mul_of_pos_left _ hq) h.low.1
    have hB := complexity_sum_le_1 K.S.hA.box K.S.one_le fx transform_polynomial_pair (h_loc_23475.mono (by rw [one_mul]; exact h_le_8132))
      (h_loc_15040.mono (by rw [mul_one]; exact hN.trans h_le_8132))
    have two : 2 * K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.mul_le_mul_right _ h_le_5239
    refine ⟨fx.box transform_polynomial_pair, (h_loc_23475.box h_loc_15040).mono (by omega), ?_⟩
    have scaled_observable_preserves_invariant_tensors := h.sum_log_bounds_le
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
    refine ⟨DenseRationalPlaceSystem.type_a_weight_parity_condition.exists_bounded_local_ideal_expansion, by rw [zero_mul]; exact weighted_atlas_transform.is_bounded_integral_filtration.exists_bounded_local_ideal_expansion, ?_⟩
    rw [d.degree_zero_1, Nat.cast_zero, zero_mul]

end BlockMatrixModel.ScaleSeparationBounds_1

theorem nnreal_estimate : prime_index_condition := by
  intro A d n K h
  exact h.projector_criteria_of_height_transfer

theorem core_assumption_holds : core_assumption_1 := fun _ => nnreal_estimate

end w_arith.E.RationalUltrascale

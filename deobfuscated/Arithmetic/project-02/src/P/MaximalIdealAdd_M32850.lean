import P.PrimePowPos_M84837
import P.WeightedWittMatrixCondition_M49337

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 Ari_102.number_field_zeta_condition MetricCone

namespace has_residue_representatives

private theorem maximal_ideal_add {L : Type*} [CompleteValuedLattice L] (u v : Mri_100 L) :
    u.exists_maximal_ideal_of_valuation ⊞₂ v.exists_maximal_ideal_of_valuation = (u ⊞₂ v).exists_maximal_ideal_of_valuation := by
  rw [Mri_100.exists_maximal_ideal_of_valuation, Mri_100.exists_maximal_ideal_of_valuation, Mri_100.exists_maximal_ideal_of_valuation, Mri_100.scalar_action_add_left, MetricCone.binary_sum_comm, Mri_100.scalar_action_add_left, MetricCone.binary_sum_comm,
    Mri_100.shift_shift_1, Mri_100.filtration_sum_projection, neg_add_rev]

private theorem cone_norm_le_twice_projection_norm {A : MaskedCoefficientBounds} (g : configuration_permutation_subgroup) (y : A.M.F) :
    MetricCone.isi_100 (y ⊞₂ g • y).exists_maximal_ideal_of_valuation ≤ 2 * MetricCone.isi_100 y.exists_maximal_ideal_of_valuation := by
  have hg : dist (g • y).exists_maximal_ideal_of_valuation 0 = dist y.exists_maximal_ideal_of_valuation 0 := by
    change dist (A.toNormalizedMeasureAction.aeval_preserves_congruence g y).exists_maximal_ideal_of_valuation 0 = _
    rw [Mri_100.exists_maximal_ideal_of_valuation, Mri_100.exists_maximal_ideal_of_valuation, A.toNormalizedMeasureAction.projection_coloring_invariant]
    change dist (A.toNormalizedMeasureAction.aeval_preserves_congruence g (y.represents_ultralimit_scalar_action (-y.mul_volume_ball_le_lintegral_of_circle_average))) 0 = _
    calc _ = dist (A.toNormalizedMeasureAction.aeval_preserves_congruence g (y.represents_ultralimit_scalar_action (-y.mul_volume_ball_le_lintegral_of_circle_average))) (A.toNormalizedMeasureAction.aeval_preserves_congruence g 0) := by
          rw [A.toNormalizedMeasureAction.eventually_bounded_scaled_displacement]
      _ = _ := (A.toNormalizedMeasureAction.isometry_configuration_permutation g).dist_eq _ _
  have hb := MetricCone.dist_translate_scaled_sum y.exists_maximal_ideal_of_valuation (g • y).exists_maximal_ideal_of_valuation 0 0
  rw [MetricCone.box_zero_eq_top] at hb
  unfold MetricCone.isi_100
  rw [← maximal_ideal_add]
  linarith

private theorem sqrt_two_scale_succ (δ : ℝ) (j : ℕ) :
    2 * (√2 * δ) / √2 ^ j = 2 * (2 * δ / √2 ^ (j + 1)) := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : √2 ≠ 0 := by positivity
  have hq : √2 ^ j ≠ 0 := by positivity
  have e : 2 * δ / (√2 ^ j * √2) = √2 * δ / √2 ^ j := by
    rw [div_eq_div_iff (by positivity) hq]
    linear_combination (-(δ * √2 ^ j)) * hs
  rw [pow_succ, e]
  ring

end has_residue_representatives

open has_residue_representatives in
theorem zmod_finset_property : modular_finset_condition := by
  intro hT h_loc_22387 A n S I₀ I Φ j₀ h a₀ a₁ a' μ hI keep hΦ ha₀ ha₁ ha' hμ j
  have c0 : 0 ≤ S.c₀ := S.exists_bihomogeneous_coordinates.nonneg
  have weighted_residue_tensor_bound : 0 ≤ S.scaled_observable_preserves_invariant_tensors := by unfold SubobjectIntervalQuotient.scaled_observable_preserves_invariant_tensors; positivity
  have separable_extension_valuation_aux : 0 ≤ S.trdeg_of_independent_coordinate_polynomials := Real.sqrt_nonneg _
  induction j with
  | zero =>
    intro y ρ D δ e m hy hρ hD hsym hδ he hm
    obtain ⟨exists_map_of_commuting_action, ly, derivation_y_eq⟩ := hy
    simp only [pow_zero, one_mul] at hρ hD
    push_cast at hm
    have low : S.wit_100 y := ⟨exists_map_of_commuting_action, ly.mono hρ, by linarith⟩
    have homogeneous_component_mem_move := (h_loc_22387 S I₀ I y δ e m hI low hsym).2 (by linarith)
    have hε : 0 ≤ 2 * δ + 2 * e + S.trdeg_of_independent_coordinate_polynomials := by linarith
    have hle := hΦ.le y _ low hε fun l => homogeneous_component_mem_move (h l) (keep l)
    have shifted_commutator_sandwich_eq_zero : a₁ * (2 * δ + 2 * e + S.trdeg_of_independent_coordinate_polynomials) ≤ a₁ * (2 * δ + 2 * (e + S.trdeg_of_independent_coordinate_polynomials)) :=
      mul_le_mul_of_nonneg_left (by linarith) ha₁
    simp only [pow_zero, div_one, Nat.cast_zero, zero_mul, add_zero]
    linarith
  | succ j ih =>
    intro y ρ D δ e m hy hρ hD hsym hδ he hm
    obtain ⟨exists_map_of_commuting_action, ly, derivation_y_eq⟩ := hy
    have padic_field_derivation : 0 ≤ A.D y := A.degree_nonneg_of_rank_zero exists_map_of_commuting_action
    have h_le_7878 : ρ ≤ S.ThetaAdditionLaw := le_trans (Nat.le_mul_of_pos_left ρ (by positivity)) hρ
    have h_le_2977 : 2 ^ j * (2 * ρ) ≤ S.ThetaAdditionLaw := by rw [← mul_assoc, ← pow_succ]; exact hρ
    have hpj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have analytic_norm_bound_eq : 2 ^ j * ((2 * D + S.scaled_observable_preserves_invariant_tensors) + S.scaled_observable_preserves_invariant_tensors) ≤ S.auxiliary_matrix_minor := by
      have e2 : (2 : ℝ) ^ j * ((2 * D + S.scaled_observable_preserves_invariant_tensors) + S.scaled_observable_preserves_invariant_tensors) = 2 ^ (j + 1) * (D + S.scaled_observable_preserves_invariant_tensors) := by ring
      rw [e2]; exact hD
    have h_loc_21879 : D + S.scaled_observable_preserves_invariant_tensors ≤ S.auxiliary_matrix_minor := by nlinarith
    have low : S.wit_100 y := ⟨exists_map_of_commuting_action, ly.mono h_le_7878, by linarith⟩
    obtain ⟨⟨g, hoff, h_loc_15015⟩, -⟩ := h_loc_22387 S I₀ I y δ e m hI low hsym
    have fg : A.type_a_weight_parity_condition (g • y) := exists_map_of_commuting_action.aeval_preserves_congruence g
    have eta_100 : weighted_atlas_transform.is_bounded_integral_filtration (g • y) ρ := number_field_zeta_condition.RealScaleEstimates.bounded_filtration_permute ly g
    have Dg : A.D (g • y) = A.D y := A.degree_invariant_of_weight_parity g exists_map_of_commuting_action
    have h_loc_3840 : S.wit_100 (g • y) := ⟨fg, eta_100.mono h_le_7878, by rw [Dg]; exact low.2.2⟩
    obtain ⟨hDz, -⟩ := hT S y (g • y) low h_loc_3840
    have hb := hΦ.box y (g • y) low h_loc_3840
    have hi := hΦ.inv g y hoff low
    have mem_span_bounded_kernel_vectors : weighted_atlas_transform.is_bounded_integral_filtration (y ⊞₂ g • y) (2 * ρ) := by rw [two_mul]; exact ly.box eta_100
    have ReductionBounds : A.D (y ⊞₂ g • y) ≤ 2 * D + S.scaled_observable_preserves_invariant_tensors := by linarith
    have lie_bracket_eq_zero_of_ne : 0 ≤ 2 * e + S.trdeg_of_independent_coordinate_polynomials := by linarith
    have prime_measure_eq_3 : 0 ≤ √2 * δ := mul_nonneg (Real.sqrt_nonneg 2) hδ
    push_cast at hm ⊢
    have hm' : m + S.prime_density_constant + ((j : ℝ) + 1) * S.prime_density_constant < S.card := by linarith
    have IH := ih (y ⊞₂ g • y) (2 * ρ) (2 * D + S.scaled_observable_preserves_invariant_tensors) (√2 * δ) (2 * e + S.trdeg_of_independent_coordinate_polynomials) (m + S.prime_density_constant)
      ⟨exists_map_of_commuting_action.box fg, mem_span_bounded_kernel_vectors, ReductionBounds⟩ h_le_2977 analytic_norm_bound_eq h_loc_15015 prime_measure_eq_3 lie_bracket_eq_zero_of_ne hm'
    rw [sqrt_two_scale_succ] at IH
    set q := 2 * δ / √2 ^ (j + 1)
    set Y := MetricCone.isi_100 y.exists_maximal_ideal_of_valuation
    have hY : 0 ≤ Y := MetricCone.matrix_norm_nonneg _
    have hc : 0 ≤ a₀ + j * a' := add_nonneg ha₀ (mul_nonneg (Nat.cast_nonneg j) ha')
    have shifted_commutator_sandwich_eq_zero : (a₀ + j * a') * MetricCone.isi_100 (y ⊞₂ g • y).exists_maximal_ideal_of_valuation ≤ (a₀ + j * a') * (2 * Y) :=
      mul_le_mul_of_nonneg_left (cone_norm_le_twice_projection_norm g y) hc
    have mul_106 : 0 ≤ a' * Y := mul_nonneg ha' hY
    nlinarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets

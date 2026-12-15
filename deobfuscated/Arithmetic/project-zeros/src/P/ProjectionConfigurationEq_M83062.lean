module

public import P.DistLeOfRareResidueError_M97387
public import P.DifferenceEqThreshold_M82560
public import P.SelfPairingsEquivariant_M95018
public import P.ExistsRealSeparatingElement_M76954
public import P.ExtensionFiniteCondition_M04222
public import P.ExistsMapOfAevalEqZeroIff_M02714
import P.ExistsMaximalIdealOfValuation_M25131

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100.GaloisSubgroup_1

open Ari_102 Ari_102.MetricCone Ari_102.PrimeLocalAnalysis com_125.Field ExtendedRiemannHypothesis_1.Sub_100 ExtendedRiemannHypothesis_1.Sub_100.Closed_1
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem projection_configuration_eq (h : MaskedCoefficientBounds L) {x : configuration_space prime_measure_index} (hx : x.EventualResidueModel) : (h.W.F x).exists_maximal_ideal_of_valuation = h.W.F x := by
  rw [Mri_100.exists_maximal_ideal_of_valuation, (h.W.eventual_residue_invariants hx).1, neg_zero, Mri_100.scalar_action_zero]

private theorem zero_density_scaling (h : MaskedCoefficientBounds L) (p : PadicComplexValuation L) {x x' : configuration_space prime_measure_index} (hx : x.EventualResidueModel) (hx' : x'.EventualResidueModel)
    (h_loc_8599 : Mri_100.compatible_ring_filtrations (h.W.F x) (h.W.F x')) (n : (h.exists_alg_closed_valuation_extension p).T.toCommensurableSublatticeFamily.X) (hn : (h.exists_alg_closed_valuation_extension p).compact_chart_density_gluing n = 0)
    (ξ : ℝ≥0) (hξ : ξ ≠ 0) :
    (ξ : ℝ) * ((h.exists_alg_closed_valuation_extension p).b (h.W.F x) n + (h.exists_alg_closed_valuation_extension p).b (h.W.F x') n) ≤ dist n ProjectiveKobayashiChain.o ^ 2 := by
  set y := h.W.F x with hy
  set y' := h.W.F x' with hy'
  have h_ne_zero_246 : (0 : ℝ) < ξ := lt_of_le_of_ne ξ.2 (fun e => hξ (NNReal.coe_eq_zero.mp e.symm))
  obtain ⟨hr, -, hd⟩ := norm_pairing_dist_of_sum_eq_zero (show y ⊞₂ y' = 0 from h_loc_8599)
  have hxs : (x.eval_weighted_homogeneous_scale ξ).EventualResidueModel := eventual_residue_model_closure.scale hx h_ne_zero_246
  have hxs' : (x'.eval_weighted_homogeneous_scale ξ).EventualResidueModel := eventual_residue_model_closure.scale hx' h_ne_zero_246
  have hs : h.W.F (x.eval_weighted_homogeneous_scale ξ) = ξ • y := h.W.scale ξ x hξ hx
  have hs' : h.W.F (x'.eval_weighted_homogeneous_scale ξ) = ξ • y' := h.W.scale ξ x' hξ hx'
  have iso := h.dist_eq_coordinate_dist p hxs hxs'
  rw [projection_configuration_eq h hxs, projection_configuration_eq h hxs', hs, hs', MetricCone.dist_smul_smul, hd] at iso
  have hc : (ξ • y).exists_maximal_ideal_of_valuation = ξ • y := by rw [← hs]; exact projection_configuration_eq h hxs
  have hc' : (ξ • y').exists_maximal_ideal_of_valuation = ξ • y' := by rw [← hs']; exact projection_configuration_eq h hxs'
  have B := ((h.exists_alg_closed_valuation_extension p).pairing_le_and_dist_sq_le (ξ • y) (ξ • y)).2 n hn
  have B' := ((h.exists_alg_closed_valuation_extension p).pairing_le_and_dist_sq_le (ξ • y') (ξ • y')).2 n hn
  rw [hc, gauss_valuation_smul] at B
  rw [hc', gauss_valuation_smul, hr] at B'
  have e := (h.exists_alg_closed_valuation_extension p).bound_smul ξ 0 y n
  have e' := (h.exists_alg_closed_valuation_extension p).bound_smul ξ 0 y' n
  rw [Mri_100.scalar_action_zero] at e e'
  rw [e] at B
  rw [e'] at B'
  have exi_200 := dist_triangle_left ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (ξ • y)) ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (ξ • y')) n
  rw [iso] at exi_200
  have hr0 : 0 ≤ isi_100 y := matrix_norm_nonneg y
  have ha := dist_nonneg (x := n) (y := (h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (ξ • y))
  have hb := dist_nonneg (x := n) (y := (h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (ξ • y'))
  nlinarith [sq_nonneg (dist n ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (ξ • y)) - dist n ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (ξ • y'))),
    mul_nonneg h_ne_zero_246.le hr0, mul_le_mul exi_200 exi_200 (by positivity) (by positivity)]

theorem compatible_chart_kernel_bound (h : MaskedCoefficientBounds L) (p : PadicComplexValuation L) {x x' : configuration_space prime_measure_index} (hx : x.EventualResidueModel) (hx' : x'.EventualResidueModel)
    (h_loc_8599 : Mri_100.compatible_ring_filtrations (h.W.F x) (h.W.F x')) (n : (h.exists_alg_closed_valuation_extension p).T.toCommensurableSublatticeFamily.X) (hn : (h.exists_alg_closed_valuation_extension p).compact_chart_density_gluing n = 0) :
    (h.exists_alg_closed_valuation_extension p).b (h.W.F x) n + (h.exists_alg_closed_valuation_extension p).b (h.W.F x') n ≤ 0 := by
  by_contra hc
  rw [not_le] at hc
  set s := (h.exists_alg_closed_valuation_extension p).b (h.W.F x) n + (h.exists_alg_closed_valuation_extension p).b (h.W.F x') n with h_arg_579
  set N := dist n ProjectiveKobayashiChain.o ^ 2 with hN
  have lie_103 : 0 ≤ N := sq_nonneg _
  set ξ : ℝ≥0 := ⟨(N + 1) / s, by positivity⟩ with h_arg_10529
  have hξ : ξ ≠ 0 := by
    intro e
    have : ((N + 1) / s : ℝ) = 0 := congrArg NNReal.toReal e
    rw [div_eq_zero_iff] at this
    rcases this with h1 | h1 <;> linarith
  have key := zero_density_scaling h p hx hx' h_loc_8599 n hn ξ hξ
  have : (ξ : ℝ) * s = N + 1 := by
    show (N + 1) / s * s = N + 1
    field_simp
  linarith

end ExtendedRiemannHypothesis_1.Sub_100.GaloisSubgroup_1

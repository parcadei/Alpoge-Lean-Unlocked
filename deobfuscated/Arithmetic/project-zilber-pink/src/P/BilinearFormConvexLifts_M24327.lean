module

public import P.FiltrationBreakpoints_M93973

import P.IndicatorTransformAtSix_M28240

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (mat_100)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.weighted_witt_coordinate_set_inclusion
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis

open MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ} {D : CommonMeasureFamily W} {η l : ℝ} {G : ReductionCompatible W j}
  [W.IsDense]

variable {O : PrimeLinearModel D η l G} (h : HomogeneousEliminationData p η l) (hG : Num_100 D η l j G) {G' q x : ReductionCompatible W (j + 1)}

include h hG

theorem lift_convex_combination (hG' : O.Lift 1 (window_indicator η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    O.Lift 1 (α • window_indicator η l) fun E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E := by
  simpa [tsub_add_cancel_of_le hα] using
    (PrimeLinearModel.lift_smul_up (h := h) (hG := hG) O (1 - α)).box h hG (hG'.smul h hG α)

theorem bilinear_form_convex_lifts (hG' : O.Lift 1 (window_indicator η l) G') {α α' : ℝ≥0} (hα : α ≤ 1)
    (hα' : α' ≤ 1) {E} (hE : siegel_uniformization_1 E) : matrix_family_bilinear_form ((1 - α) • G.up (j + 1) E ⊞₂ α • G' E)
      ((1 - α') • G.up (j + 1) E ⊞₂ α' • G' E) = (j + α * α') * det_scaled_evaluations_eq_smul η := by
  have i : ∫ μ, ((α • window_indicator η l) μ * (α' • window_indicator η l) μ : ℝ) ∂rea_101 p =
      α * α' * det_scaled_evaluations_eq_smul η := by
    rw [← h.window_indicator_moments.1, ← integral_const_mul]
    congr 1; funext μ
    by_cases hμ : μ ∈ exists_group_factorization η l <;> simp [window_indicator, hμ]
  rw [(lift_convex_combination h hG hG' hα).independent_sum_matrix_estimate h hG (lift_convex_combination h hG hG' hα') hE, i]
  push_cast; ring

theorem uniformization_norm_le (hq : O.Lift (RationalSymplecticTransport η l) (exists_bounded_degree_map η l) q) {n : ℕ} (hn : j ≤ n) {E} (hE : siegel_uniformization_1 E) :
    isi_100 (q E) ≤ 2 * l * √(n + 1) := by
  have ψ : ∫ μ, (exists_bounded_degree_map η l μ * exists_bounded_degree_map η l μ : ℝ) ∂rea_101 p ≤
      ∫ μ, (l / 8) ^ 2 * (window_indicator η l μ : ℝ) ∂rea_101 p := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun μ => by positivity)
      ((Integrable.of_integral_ne_zero
        (by rw [h.window_indicator_moments.1]; linarith [h.eta_pos, h.abs_entry_list_prod_le.1])).const_mul _)
      (Eventually.of_forall fun μ => ?_)
    obtain ⟨le, supp⟩ := h.degree_bound_le_smul_window μ
    rcases eq_zero_or_pos (exists_bounded_degree_map η l μ) with z | pos
    · simp only [z, NNReal.coe_zero, mul_zero]; positivity
    · have b : (exists_bounded_degree_map η l μ : ℝ) ≤ l / 8 := le.trans (by nlinarith [h.eta_lt_quarter, h.exists_quartic_decomposition])
      simpa [window_indicator, supp.1 pos, sq] using mul_self_le_mul_self (NNReal.coe_nonneg _) b
  rw [integral_const_mul, h.window_indicator_moments.1] at ψ
  have wpos : 0 ≤ det_scaled_evaluations_eq_smul η := by linarith [h.eta_pos, h.abs_entry_list_prod_le.1]
  have sq : isi_100 (q E) ^ 2 ≤ (2 * l * √(n + 1)) ^ 2 := by
    have a : l * (1 + η / 2) ≤ 9 / 8 * l := by nlinarith [h.eta_lt_quarter, h.exists_quartic_decomposition]
    have A : l * (1 + η / 2) * (l * (1 + η / 2)) ≤ 81 / 64 * l ^ 2 :=
      (mul_self_le_mul_self (by nlinarith [h.eta_pos, h.exists_quartic_decomposition]) a).trans_eq (by ring)
    have B : (j : ℝ) * det_scaled_evaluations_eq_smul η ≤ n * (1 / 4) :=
      mul_le_mul (by exact_mod_cast hn) (by linarith [h.abs_entry_list_prod_le.2.1, h.eta_lt_quarter]) wpos (by positivity)
    have C := mul_le_mul A B (by positivity) (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n + 1), ← pairing_self_eq_norm_sq,
      hq.independent_sum_matrix_estimate h hG hq hE, PrimeIndexedMeasures.transport_scale_eq h]
    nlinarith [h.exists_quartic_decomposition, ψ, h.abs_entry_list_prod_le.2.1, h.eta_lt_quarter]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by have := h.exists_quartic_decomposition; positivity) sq

theorem exists_indicator_lift_1 (hG' : O.Lift 1 (window_indicator η l) G') (hx : x = reduction_compatible_succ G ∨ x = G') :
    ∃ S, MeasurableSet S ∧ exists_group_factorization η l ⊆ S ∧
      O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) fun E => l.toNNReal • x E := by
  rcases hx with rfl | rfl
  · refine ⟨_, .univ, Set.subset_univ _, ?_⟩
    convert (O.unit_lift h hG).smul h hG l.toNNReal using 1
    · simp
    · funext μ; simp
  · refine ⟨_, measurableSet_Ioo, le_rfl, ?_⟩
    convert hG'.smul h hG l.toNNReal using 1
    · simp
    · funext μ
      simp only [window_indicator, exists_group_factorization, Pi.smul_apply, Set.indicator_apply, Pi.one_apply]
      split_ifs <;> simp

theorem real_place_mem_polar_cone (hq : O.Lift (RationalSymplecticTransport η l) (exists_bounded_degree_map η l) q) {S : Set ℝ} (hS : MeasurableSet S)
    (hA : exists_group_factorization η l ⊆ S) (hx : O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) {E₁ E₂}
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) :
    mem_polar_cone_1 (real_place_factor p (projective_residues p) (scaled_pair_sum x (fun E => l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) ∧
    mat_100 W (exists_aeval_compatible_specialization η l)
            (real_place_factor p (projective_residues p) (scaled_pair_sum x (fun E => l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
      scaled_pair_sum q (fun E => RationalSymplecticTransport η l • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨q', hq', e⟩ := O.exists_indicator_lift h hG hS hA hx
  refine ⟨by simpa using (hx.residue_measure_average_identity h hG hE (projective_residues p) (PrimeIndexedMeasures.card_residue_set_eq_three h).ge
    (PrimeIndexedMeasures.six_not_mem_projective_residues h)).2 0, ?_⟩
  rw [e E₁ E₂ hE, scaled_pair_sum, scaled_pair_sum, hq'.plane_interpolation_bound h hG hq (ae_eq_refl _) (uniformization_projective_transform hE _).1.exists_level_three_translate]

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.weighted_witt_coordinate_set_inclusion

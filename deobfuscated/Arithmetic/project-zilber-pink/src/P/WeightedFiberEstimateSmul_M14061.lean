module
public import P.ScaleRadius_M59346
public import P.FiltrationSumProjection_M65838

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

theorem zero_filtration_projection {L : Type} [CompleteValuedLattice L] : (0 : Mri_100 L).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  have h := Mri_100.filtration_sum_projection (0 : Mri_100 L) 0
  rw [Ari_102.MetricCone.box_zero_eq_top] at h
  linarith

variable (w : FlatUltrafilterModel)

theorem FlatUltrafilterModel.map_to_residue_field_zero (P : Nat.Primes) : w.A.map_105 P 0 = 0 := by
  have h := DenseRationalPlaceSystem.map_to_residue_field_smul_2 P (0 : ℝ≥0) (0 : w.A.M.F)
  rw [Ari_102.MetricCone.nnreal_zero_smul, Ari_102.MetricCone.nnreal_zero_smul] at h
  exact h

theorem FlatUltrafilterModel.weighted_fiber_estimate_smul_1 {x : w.A.M.F} {R B e : ℝ} (h : w.WeightedFiberEstimate x R B e) {c : ℝ≥0} (hc : c ≤ 1)
    (hR : 0 ≤ R) : w.WeightedFiberEstimate (c • x) R B e := by
  obtain ⟨y, hy, hd⟩ := h
  have hB : 0 ≤ B := (SubspaceDegree.degree_nonneg_of_rank_zero w.d hy.fin).trans hy.ht
  have hc' : (c : ℝ) ≤ 1 := by exact_mod_cast hc
  refine ⟨c • y, (hy.smul w.exists_bihomogeneous_coordinates c).mono (mul_le_of_le_one_left hR hc') (mul_le_of_le_one_left hB hc'), ?_⟩
  rw [Ari_102.MetricCone.dist_smul_smul]
  exact (mul_le_of_le_one_left dist_nonneg hc').trans hd

theorem FlatUltrafilterModel.prime_measure_scale_estimate_1 {ι : Type} (ω : indexed_polynomial_family_parameter_condition) (z u : ι → w.A.M.F) {N : ℕ} {δ R₁ S B₀ e₀ H K m : ℝ}
    (hδ : 0 < δ) (h_le_3439 : δ ≤ S) (hR₁ : 0 ≤ R₁) (hS : N * R₁ ≤ S) (hK : 0 < K)
    (hm : m = 2000 * S * Real.log (2 * S / δ)) (hH : N * (B₀ + m) ≤ H) (l : List ι) (hl : l.length ≤ N)
    (hz : ∀ i ∈ l, w.A.type_a_weight_parity_condition (z i) ∧ scale_radius_condition_1 (z i) δ R₁ ∧ w.d.D (z i) ≤ B₀ ∧ |(z i).mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 * δ ∧
      dist (z i) (u i) ≤ e₀ + 2 * δ) :
    w.A.type_a_weight_parity_condition ((l.map z).foldr (· ⊞₂ ·) 0) ∧ scale_radius_condition_1 ((l.map z).foldr (· ⊞₂ ·) 0) δ (l.length * R₁) ∧
      w.d.D ((l.map z).foldr (· ⊞₂ ·) 0) ≤ l.length * (B₀ + m) ∧
      |((l.map z).foldr (· ⊞₂ ·) 0).mul_volume_ball_le_lintegral_of_circle_average| ≤ l.length * (2 * δ) ∧
      dist ((l.map z).foldr (· ⊞₂ ·) 0) ((l.map u).foldr (· ⊞₂ ·) 0) ≤ l.length * (e₀ + 2 * δ) ∧
      ω.hol_101 (l.length * (H / (K * ω.Λ))) fun P =>
        dist (w.A.map_105 P ((l.map z).foldr (· ⊞₂ ·) 0)) ((l.map fun i => w.A.map_105 P (z i)).foldr (· ⊞₂ ·) 0) ≤
          l.length * √(8 * S * K) := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.foldr_nil, List.length_nil, Nat.cast_zero, zero_mul]
    refine ⟨DenseRationalPlaceSystem.type_a_weight_parity_condition.exists_bounded_local_ideal_expansion, filtration_at_zero hδ, le_of_eq (SubspaceDegree.degree_zero_1 w.d), by simp [zero_filtration_projection],
      (dist_self _).le, ω.holds_outside_small_exception_of_forall fun P _ => by simp [w.map_to_residue_field_zero]⟩
  | cons i l ih =>
    have hl' : l.length ≤ N := by simp only [List.length_cons] at hl; omega
    obtain ⟨finite_of_separating_valuations, prime_ideal_matrix_lift, ReductionBounds, h_arg_7819, derivation_eq_on_transcendence_basis⟩ := hz i List.mem_cons_self
    obtain ⟨valuation_cutoff_1, measure_normalization_constant, Ana_100, h_arg_9382, lift_radius, h_arg_8459⟩ := ih hl' fun j hj => hz j (List.mem_cons_of_mem _ hj)
    have hk : (l.length : ℝ) + 1 ≤ N := by
      have : l.length + 1 ≤ N := by simpa only [List.length_cons] using hl
      exact_mod_cast this
    have hlen : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
    have h_le_7283 : R₁ ≤ S := by nlinarith
    have h_mem_802 : (l.length : ℝ) * R₁ ≤ S := by nlinarith
    have hS0 : 0 ≤ S := hδ.le.trans h_le_3439
    have hB₀ : 0 ≤ B₀ := (SubspaceDegree.degree_nonneg_of_rank_zero w.d finite_of_separating_valuations).trans ReductionBounds
    have hm0 : 0 ≤ m := by
      rw [hm]
      refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
      rw [le_div_iff₀ hδ]
      linarith
    obtain ⟨hD, hcol, h_loc_10644⟩ :=
      w.height_add_le_sum_with_log_error hδ h_le_3439 finite_of_separating_valuations valuation_cutoff_1 (scale_radius prime_ideal_matrix_lift h_le_7283) (scale_radius measure_normalization_constant h_mem_802)
    simp only [List.map_cons, List.foldr_cons, List.length_cons, Nat.cast_succ]
    refine ⟨finite_of_separating_valuations.box valuation_cutoff_1, ?_, ?_, ?_, ?_, ?_⟩
    · have e1 : ((l.length : ℝ) + 1) * R₁ = R₁ + l.length * R₁ := by ring
      rw [e1]
      exact scale_radius_condition_1.box hδ prime_ideal_matrix_lift measure_normalization_constant
    · have e1 : ((l.length : ℝ) + 1) * (B₀ + m) = l.length * (B₀ + m) + (B₀ + m) := by ring
      rw [e1]
      linarith
    · rw [Mri_100.filtration_sum_projection]
      have e1 : ((l.length : ℝ) + 1) * (2 * δ) = 2 * δ + l.length * (2 * δ) := by ring
      rw [e1]
      exact (abs_add_le _ _).trans (add_le_add h_arg_7819 h_arg_9382)
    · have e1 : ((l.length : ℝ) + 1) * (e₀ + 2 * δ) = (e₀ + 2 * δ) + l.length * (e₀ + 2 * δ) := by ring
      rw [e1]
      exact (Ari_102.MetricCone.dist_translate_scaled_sum _ _ _ _).trans (add_le_add derivation_eq_on_transcendence_basis lift_radius)
    · have hB : ∑ P ∈ ω.S, w.A.homogeneous_gradient_estimate P (z i) ((l.map z).foldr (· ⊞₂ ·) 0) * Real.log P ≤ H := by
        refine (hcol ω.S).trans ?_
        have h1 : ((l.length : ℝ) + 1) * (B₀ + m) ≤ N * (B₀ + m) :=
          mul_le_mul_of_nonneg_right hk (add_nonneg hB₀ hm0)
        have e1 : ((l.length : ℝ) + 1) * (B₀ + m) = l.length * (B₀ + m) + (B₀ + m) := by ring
        rw [← hm]
        linarith
      have hM := ω.weighted_markov_bound (fun P => w.A.homogeneous_gradient_estimate P (z i) ((l.map z).foldr (· ⊞₂ ·) 0))
        (fun P => DenseRationalPlaceSystem.scale_expression_nonneg P _ _) hK hB
      refine indexed_polynomial_family_parameter_condition.hol_101.mono ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 ω h_arg_8459 hM) (le_of_eq (by ring)) fun P _ hP => ?_
      obtain ⟨h1, h2⟩ := hP
      have hsq : dist (w.A.map_105 P (z i ⊞₂ (l.map z).foldr (· ⊞₂ ·) 0))
          (w.A.map_105 P (z i) ⊞₂ w.A.map_105 P ((l.map z).foldr (· ⊞₂ ·) 0)) ≤ √(8 * S * K) := by
        rw [← abs_of_nonneg dist_nonneg]
        refine Real.abs_le_sqrt ((h_loc_10644 P).trans ?_)
        have : 0 ≤ 8 * S := by linarith
        exact mul_le_mul_of_nonneg_left h2.le this
      have h_loc_20222 : dist (w.A.map_105 P (z i) ⊞₂ w.A.map_105 P ((l.map z).foldr (· ⊞₂ ·) 0))
          (w.A.map_105 P (z i) ⊞₂ (l.map fun j => w.A.map_105 P (z j)).foldr (· ⊞₂ ·) 0) ≤
          l.length * √(8 * S * K) := by
        refine (Ari_102.MetricCone.dist_translate_scaled_sum _ _ _ _).trans ?_
        rw [dist_self, zero_add]
        exact h1
      calc _ ≤ _ := dist_triangle _ (w.A.map_105 P (z i) ⊞₂ w.A.map_105 P ((l.map z).foldr (· ⊞₂ ·) 0)) _
        _ ≤ √(8 * S * K) + l.length * √(8 * S * K) := add_le_add hsq h_loc_20222
        _ = ((l.length : ℝ) + 1) * √(8 * S * K) := by ring

end com_125

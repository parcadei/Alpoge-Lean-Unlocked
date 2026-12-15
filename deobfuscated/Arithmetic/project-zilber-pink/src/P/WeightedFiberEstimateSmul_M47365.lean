module
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.ExistsNearbyBoundedPoint_M34549
public import P.ExistsMaximalIdealOfValuation_M27479
public import P.WeightedFiberEstimateSmul_M14061

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone com_125.Field

namespace FlatUltrafilterModel
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

theorem map_to_residue_field_zero (P : Nat.Primes) : w.dist_le_of_rare_residue_error P 0 = 0 :=
  w.ad_mul_vec_eq_zero_map P

theorem weighted_fiber_estimate_smul_1 {x : w.W.M.F} {R B e : ℝ} (h : w.WeightedFiberEstimate x R B e) {c : ℝ≥0} (hc : c ≤ 1)
    (hR : 0 ≤ R) : w.WeightedFiberEstimate (c • x) R B e := by
  obtain ⟨y, hy, hd⟩ := h
  have hB : 0 ≤ B := (ArithmeticMeasure_6.lie_word_height_nonneg _ hy.fin).trans hy.ht
  have hc' : (c : ℝ) ≤ 1 := by exact_mod_cast hc
  refine ⟨c • y, ArithmeticMeasure_6.mono (ArithmeticMeasure_6.smul hy c) (mul_le_of_le_one_left hR hc')
    (mul_le_of_le_one_left hB hc'), ?_⟩
  rw [Ari_102.MetricCone.dist_smul_smul]
  exact (mul_le_of_le_one_left dist_nonneg hc').trans hd

theorem prime_measure_scale_estimate_1 {ι : Type} (ω : indexed_polynomial_family_parameter_condition) (hω : w.GeneratedFunctionAlgebra ω) (z u : ι → w.W.M.F) {N : ℕ}
    {δ R₁ S B₀ e₀ H K m : ℝ} (hδ : 0 < δ) (h_le_3439 : δ ≤ S) (hR₁ : 0 ≤ R₁) (hS : N * R₁ ≤ S) (hK : 0 < K)
    (hm : m = w.extension_set_of_finset * S * Real.log (2 * S / δ)) (hH : N * (B₀ + m) ≤ H) (l : List ι) (hl : l.length ≤ N)
    (hz : ∀ i ∈ l, w.type_a_weight_parity_condition (z i) ∧ scale_radius_condition_1 (z i) δ R₁ ∧ w.height_1 (z i) ≤ B₀ ∧ |(z i).mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 * δ ∧
      dist (z i) (u i) ≤ e₀ + 2 * δ) :
    w.type_a_weight_parity_condition ((l.map z).foldr (· ⊞₂ ·) 0) ∧ scale_radius_condition_1 ((l.map z).foldr (· ⊞₂ ·) 0) δ (l.length * R₁) ∧
      w.height_1 ((l.map z).foldr (· ⊞₂ ·) 0) ≤ l.length * (B₀ + m) ∧
      |((l.map z).foldr (· ⊞₂ ·) 0).mul_volume_ball_le_lintegral_of_circle_average| ≤ l.length * (2 * δ) ∧
      dist ((l.map z).foldr (· ⊞₂ ·) 0) ((l.map u).foldr (· ⊞₂ ·) 0) ≤ l.length * (e₀ + 2 * δ) ∧
      ω.hol_101 (l.length * ((Fintype.card w.D : ℝ) * H / (K * ω.Λ))) fun P =>
        dist (w.dist_le_of_rare_residue_error P ((l.map z).foldr (· ⊞₂ ·) 0)) ((l.map fun i => w.dist_le_of_rare_residue_error P (z i)).foldr (· ⊞₂ ·) 0) ≤
          l.length * √(8 * S * K) := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.foldr_nil, List.length_nil, Nat.cast_zero, zero_mul]
    refine ⟨ArithmeticMeasure_6.exists_gluing_root _, filtration_at_zero hδ, le_of_eq (ArithmeticMeasure_6.number_field_height_zero_1 _), by simp [zero_filtration_projection],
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
    have hS0 : 0 < S := hδ.trans_le h_le_3439
    have hB₀ : 0 ≤ B₀ := (ArithmeticMeasure_6.lie_word_height_nonneg _ finite_of_separating_valuations).trans ReductionBounds
    have hm0 : 0 ≤ m := by
      rw [hm]
      refine mul_nonneg (mul_nonneg ?_ hS0.le) (Real.log_nonneg ?_)
      · exact (Nat.cast_nonneg _).trans w.card_domain_le_bound
      · rw [le_div_iff₀ hδ]
        linarith
    obtain ⟨hD, hcol, h_loc_10644⟩ :=
      w.height_add_le_sum_with_log_error hδ h_le_3439 finite_of_separating_valuations valuation_cutoff_1 (scale_radius prime_ideal_matrix_lift h_le_7283) (scale_radius measure_normalization_constant h_mem_802)
    simp only [List.map_cons, List.foldr_cons, List.length_cons, Nat.cast_succ]
    refine ⟨ArithmeticMeasure_6.estimate_add_pairing_le _ finite_of_separating_valuations valuation_cutoff_1, ?_, ?_, ?_, ?_, ?_⟩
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
    · have hB : ∀ T : Finset (PadicComplexValuation L),
          ∑ q ∈ T, w.local_pair_estimate q (z i) ((l.map z).foldr (· ⊞₂ ·) 0) S * w.log_place_weight q ≤ H := by
        intro T
        refine (hcol T).trans ?_
        have h1 : ((l.length : ℝ) + 1) * (B₀ + m) ≤ N * (B₀ + m) :=
          mul_le_mul_of_nonneg_right hk (add_nonneg hB₀ hm0)
        have e1 : ((l.length : ℝ) + 1) * (B₀ + m) = l.length * (B₀ + m) + (B₀ + m) := by ring
        rw [← hm]
        linarith
      have hf : ∀ q, 0 ≤ w.local_pair_estimate q (z i) ((l.map z).foldr (· ⊞₂ ·) 0) S := fun q =>
        (mul_nonneg_iff_of_pos_left (by positivity : (0 : ℝ) < 8 * S)).mp ((sq_nonneg _).trans (h_loc_10644 q))
      have hM := w.exceptional_prime_card_bound hω (fun q => w.local_pair_estimate q (z i) ((l.map z).foldr (· ⊞₂ ·) 0) S) hf hB hK
      refine indexed_polynomial_family_parameter_condition.hol_101.mono ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 ω h_arg_8459 hM) (le_of_eq (by ring)) fun P h_loc_14536 hP => ?_
      obtain ⟨h1, h2⟩ := hP
      have hSp : P ∈ w.GermExpressionBound := hω (Finset.mem_coe.mpr h_loc_14536)
      have h2' := h2 hSp
      have hsq : dist (w.dist_le_of_rare_residue_error P (z i ⊞₂ (l.map z).foldr (· ⊞₂ ·) 0))
          (w.dist_le_of_rare_residue_error P (z i) ⊞₂ w.dist_le_of_rare_residue_error P ((l.map z).foldr (· ⊞₂ ·) 0)) ≤ √(8 * S * K) := by
        simp only [w.residue_map_eq_of_prime hSp]
        refine (le_abs_self _).trans (Real.abs_le_sqrt ((h_loc_10644 _).trans ?_))
        have : 0 ≤ 8 * S := by linarith
        exact mul_le_mul_of_nonneg_left h2'.le this
      have h_loc_20222 : dist (w.dist_le_of_rare_residue_error P (z i) ⊞₂ w.dist_le_of_rare_residue_error P ((l.map z).foldr (· ⊞₂ ·) 0))
          (w.dist_le_of_rare_residue_error P (z i) ⊞₂ (l.map fun j => w.dist_le_of_rare_residue_error P (z j)).foldr (· ⊞₂ ·) 0) ≤
          l.length * √(8 * S * K) := by
        refine (Ari_102.MetricCone.dist_translate_scaled_sum _ _ _ _).trans ?_
        rw [dist_self, zero_add]
        exact h1
      calc _ ≤ _ := dist_triangle _ (w.dist_le_of_rare_residue_error P (z i) ⊞₂ w.dist_le_of_rare_residue_error P ((l.map z).foldr (· ⊞₂ ·) 0)) _
        _ ≤ √(8 * S * K) + l.length * √(8 * S * K) := add_le_add hsq h_loc_20222
        _ = ((l.length : ℝ) + 1) * √(8 * S * K) := by ring

end FlatUltrafilterModel

end com_125.Field.Quantitative_1

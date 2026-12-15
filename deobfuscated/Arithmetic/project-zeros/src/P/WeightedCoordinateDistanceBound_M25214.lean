module

public import P.ResidueSpecializationOfLe_M70660

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldDistributions
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem weighted_coordinate_distance_bound (E : BlowupSequenceOpenCover L) {r q : ℕ} (σ : ℕ → ℝ) (X : characteristic_locus → mem_of_coordinate_extension E.w.D q)
    (V : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ r)) (hσ : Antitone σ) (h0 : ∀ j, r ≤ j → σ j = 0) (hA : ∀ j, σ j ≤ E.A)
    {δ : ℝ} (prime_bound_le : 0 ≤ δ) (hδ : ∀ j < r, dist (witt_lift_matrix_condition E.w.W (E.exists_residue_specialization (j + 1) X)) (witt_lift_matrix_condition E.w.W (prime_power_projection E (j + 1) V)) ≤ δ) :
    dist (E.scaled_coordinate_measure σ r X) (weighted_residue_observable E σ V) ≤ E.A * δ := by
  unfold BlowupSequenceOpenCover.scaled_coordinate_measure weighted_residue_observable
  refine (dist_finset_sum_le_sum_dist_1 _ _ _).trans ?_
  have hΔ : ∀ a, (((σ a - σ (a + 1)).toNNReal : ℝ≥0) : ℝ) = σ a - σ (a + 1) :=
    fun a => Real.coe_toNNReal _ (sub_nonneg.2 (hσ (Nat.le_succ a)))
  calc ∑ j ∈ Finset.range r, dist ((σ j - σ (j + 1)).toNNReal • witt_lift_matrix_condition E.w.W (E.exists_residue_specialization (j + 1) X))
          ((σ j - σ (j + 1)).toNNReal • witt_lift_matrix_condition E.w.W (prime_power_projection E (j + 1) V))
      ≤ ∑ j ∈ Finset.range r, (σ j - σ (j + 1)) * δ := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [MetricCone.dist_smul_smul, hΔ]
        exact mul_le_mul_of_nonneg_left (hδ j (Finset.mem_range.1 hj)) (sub_nonneg.2 (hσ (Nat.le_succ j)))
    _ = (σ 0 - σ r) * δ := by
        rw [← Finset.sum_mul, Finset.range_eq_Ico, sum_sub_succ_ico σ (Nat.zero_le r)]
    _ ≤ E.A * δ := by
        rw [h0 r le_rfl, sub_zero]
        exact mul_le_mul_of_nonneg_right (hA 0) prime_bound_le

theorem uniform_weighted_coordinate_bound (E : BlowupSequenceOpenCover L) {r q : ℕ} (σ : ℕ → ℝ) (X : characteristic_locus → mem_of_coordinate_extension E.w.D q)
    (V : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ r)) (hσ : Antitone σ) (h0 : ∀ j, r ≤ j → σ j = 0) (hA : ∀ j, σ j ≤ E.A)
    (hU : siegel_uniformization_1 V) {δ : ℝ} (prime_bound_le : 0 ≤ δ)
    (hδ : ∀ j < r, dist (witt_lift_matrix_condition E.w.W (E.exists_residue_specialization (j + 1) X)) (witt_lift_matrix_condition E.w.W (prime_power_projection E (j + 1) V)) ≤ δ) :
    isi_100 (E.scaled_coordinate_measure σ r X) ^ 2 ≤
      Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 +
        E.A * δ * (2 * Real.sqrt (Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2) +
          E.A * δ) := by
  set B := Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 with hB
  have hC := weighted_height_sq_le E σ hσ h0 hU
  have hd := weighted_coordinate_distance_bound E σ X V hσ h0 hA prime_bound_le hδ
  have form_nonneg_of_mem : 0 ≤ isi_100 (weighted_residue_observable E σ V) := dist_nonneg
  have hB0 : 0 ≤ B := (sq_nonneg _).trans hC
  have hs : isi_100 (weighted_residue_observable E σ V) ≤ Real.sqrt B := Real.le_sqrt_of_sq_le hC
  have ht : isi_100 (E.scaled_coordinate_measure σ r X) ≤ Real.sqrt B + E.A * δ := by
    have := dist_triangle (E.scaled_coordinate_measure σ r X) (weighted_residue_observable E σ V) 0
    unfold isi_100
    linarith [show dist (weighted_residue_observable E σ V) 0 = isi_100 (weighted_residue_observable E σ V) from rfl]
  have hP0 : 0 ≤ isi_100 (E.scaled_coordinate_measure σ r X) := dist_nonneg
  have hsq : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB0
  have h_loc_14764 : 0 ≤ (E.A : ℝ) * δ := mul_nonneg E.A.2 prime_bound_le
  calc isi_100 (E.scaled_coordinate_measure σ r X) ^ 2 ≤ (Real.sqrt B + E.A * δ) ^ 2 := pow_le_pow_left₀ hP0 ht 2
    _ = B + E.A * δ * (2 * Real.sqrt B + E.A * δ) := by rw [add_sq, hsq]; ring

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldDistributions

end

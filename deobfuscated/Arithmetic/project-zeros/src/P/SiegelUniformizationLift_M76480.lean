module
public import P.SupportedCountEstimateOfLeOne_M16997
public import P.BilinearOperationBound_M26065
import P.PrimePowerLiftConditionReindex_M74183

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.Full_1.PrimeMeasure_10
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Full_1

theorem uniform_remove_unit_index {m N : ℕ} [NeZero N] {E : characteristic_locus → Unit × Fin (m + 1) → ZMod N} (hE : siegel_uniformization_1 E) :
    siegel_uniformization_1 fun o (i : Fin (m + 1)) => E o ((), i) := by
  have h := FiniteMeasureModels.siegel_uniformization_comp_equiv hE ((Equiv.uniqueProd (Fin (m + 1)) Unit).arrowCongr (Equiv.refl (ZMod N)))
  convert h using 1
  funext o i
  simp [Equiv.arrowCongr_apply, Equiv.uniqueProd]

theorem siegel_uniformization_lift {m N : ℕ} [NeZero N] {E : characteristic_locus → Fin (m + 1) → ZMod N} (hE : siegel_uniformization_1 E) :
    siegel_uniformization_1 fun o (α : Unit × Fin (m + 1)) => E o α.2 := by
  have h := FiniteMeasureModels.siegel_uniformization_comp_equiv hE
    ((Equiv.uniqueProd (Fin (m + 1)) Unit).symm.arrowCongr (Equiv.refl (ZMod N)))
  convert h using 1
  funext o α
  simp [Equiv.arrowCongr_apply, Equiv.uniqueProd]

theorem uniform_pair_unit_index {m N : ℕ} [NeZero N] {E E' : characteristic_locus → Fin (m + 1) → ZMod N} (hE : siegel_uniformization_1 (exi_114 E E')) :
    siegel_uniformization_1 (exi_114 (fun o (α : Unit × Fin (m + 1)) => E o α.2) fun o (α : Unit × Fin (m + 1)) => E' o α.2) := by
  have h := FiniteMeasureModels.siegel_uniformization_comp_equiv hE
    (((Equiv.uniqueProd (Fin (m + 1)) Unit).symm.arrowCongr (Equiv.refl (ZMod N))).prodCongr
      ((Equiv.uniqueProd (Fin (m + 1)) Unit).symm.arrowCongr (Equiv.refl (ZMod N))))
  convert h using 1
  funext o
  simp only [exi_114, Equiv.prodCongr_apply, Prod.map]
  refine Prod.ext ?_ ?_ <;> funext α <;> simp [Equiv.arrowCongr_apply, Equiv.uniqueProd]

theorem supported_ball_measure_bound {w : com_125.FlatUltrafilterModel} {n r : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) {ϖ : ℝ≥0} (hϖ : 0 < ϖ) (g : FiniteSetWithZeroAndFinset)
    (f : ℕ → ℕ) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (h_loc_13194 : r < (P : ℕ)) (h_loc_19966 : IsSaturated_1.SupportedCountingFunction (P : ℕ) n ϖ (ball_scale_bound_1 g f))
    {δ : ℝ} (prime_bound_le : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h_loc_6280 : ∀ k ≤ r, observable_family_close δ (residue_field_value (w := w) n (IsSaturated_1.finite_relation_data_of_height_bound r k (IsSaturated_1.CoordinateComplexityBounds r (r - k) k (ball_scale_bound_1 g f))) P)
      (ultrafilter_prime_weight n ϖ r 0 g f P))
    (h0 : ∀ E : characteristic_locus → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n), siegel_uniformization_1 E → isi_100 (exi_148 (ultrafilter_prime_weight (w := w) n ϖ r 0 g f P E)) ≤ δ)
    {E : characteristic_locus → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 E) :
    dist (ultrafilter_prime_weight n ϖ r 0 g f P E) (residue_field_value (w := w) n (IsSaturated_1.WeightedColumnData r (ball_scale_bound_1 g f)) P E) ≤
      100 * (r + 1) * (δ + √(δ * (r * √((r + 1) * n * Real.log (P : ℕ)) +
        r * √((r + 1) * n * Real.log (P : ℕ)) + r + 1))) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  set E' : characteristic_locus → Fin (r + 1) → ZMod ((P : ℕ) ^ n) := fun o i => E o ((), i) with h_arg_1865
  have hle_121 : siegel_uniformization_1 E' := uniform_remove_unit_index hE
  have h_le_8363 : ∀ k ≤ r, observable_family_close δ (com_125.Cone.homogeneous_mem_span_of_degree_gt (w.sys P h7) n (IsSaturated_1.finite_relation_data_of_height_bound r k (IsSaturated_1.CoordinateComplexityBounds r (r - k) k (ball_scale_bound_1 g f))))
      (IsSaturated_1.exists_congruent_factor (w.sys P h7) n ϖ r 0 (ball_scale_bound_1 g f)) := by
    intro k hk E₁ E₂ h12
    have h := h_loc_6280 k hk (fun o α => E₁ o α.2) (fun o α => E₂ o α.2) (uniform_pair_unit_index h12)
    simp only [residue_field_value, ultrafilter_prime_weight, dif_pos h7] at h
    exact h
  have h_loc_23187 : ∀ F : characteristic_locus → Fin (r + 1) → ZMod ((P : ℕ) ^ n), siegel_uniformization_1 F →
      isi_100 (exi_148 (IsSaturated_1.exists_congruent_factor (w.sys P h7) n ϖ r 0 (ball_scale_bound_1 g f) F)) ≤ δ := by
    intro F hF
    have h := h0 (fun o α => F o α.2) (siegel_uniformization_lift hF)
    simp only [ultrafilter_prime_weight, dif_pos h7] at h
    exact h
  have hres := ExtendedRiemannHypothesis_1.Full_1.LocalPlaceEstimates.supported_count_estimate_of_le_one (w.sys P h7) w.exists_int_of_linear_tests h7 hr h_loc_13194 hn hϖ h_loc_19966 prime_bound_le hδ1 h_le_8363 h_loc_23187 hle_121
  have hF : isi_100 (witt_lift_matrix_condition (w.core P).W' E') ^ 2 = (r + 1) * n * Real.log (P : ℕ) := by
    rw [local_value_sq_eq hle_121.1, hle_121.H, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hF' : isi_100 (witt_lift_matrix_condition (w.core P).W' E') = √((r + 1) * n * Real.log (P : ℕ)) := by
    rw [← hF, Real.sqrt_sq (matrix_norm_nonneg _)]
  simp only [ultrafilter_prime_weight, residue_field_value, dif_pos h7]
  rw [hF'] at hres
  exact hres

end ExtendedRiemannHypothesis_1.Full_1.PrimeMeasure_10

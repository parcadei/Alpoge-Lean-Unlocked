module
public import P.FiniteUnionLeSum_M19182
public import P.ExistsUniformWeightPowerBound_M89921
public import P.FieldTowerDerivationPropertyOfUniformi_M38292
public import P.EntropyLeLogCardOfLoc_M03106

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace com_125.Field.Quantitative_1.GaloisSubgroups_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_fold_add_le_length_mul (w : FlatUltrafilterModel L) {σ : Type} (u : σ → w.W.M.F) (l : List σ) :
    isi_100 ((l.map u).foldr (· ⊞₂ ·) 0) ≤ (l.map fun i => isi_100 (u i)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting.uniformization_weighted_bound _ _).trans (add_le_add le_rfl ih)

theorem norm_finset_sum_le_1 (w : FlatUltrafilterModel L) {σ : Type} (s : Finset σ) (u : σ → w.W.M.F) :
    isi_100 (prime_power_fiber_scaling_finset_sum s u) ≤ ∑ i ∈ s, isi_100 (u i) := by
  unfold prime_power_fiber_scaling_finset_sum
  refine (dist_fold_add_le_length_mul w u s.toList).trans (le_of_eq ?_)
  exact Finset.sum_map_toList s fun i => isi_100 (u i)

theorem galois_observable_estimate (w : FlatUltrafilterModel L) {sc : RationalUltrascale} {q : ℕ} [NeZero q] {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : w.scaled_measure_family sc q a) (ha : ∀ τ', a τ' = 0) {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) {Γ : Type} [Fintype Γ]
    (Z : characteristic_locus → Γ) (int_109 : Loc Z) (hcard : Real.log (Fintype.card Γ) ≤ sc.T) (he : sc.e ≤ (sc.T ^ 8)⁻¹)
    (hd : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ sc.T) :
    matrix_family_bilinear_form (w.coordinate_measure J X) (witt_lift_matrix_condition w.W Z) ≤ 1 / sc.T := by
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have h_loc_18580 : 0 < sc.T := by linarith
  have he0 : 0 ≤ sc.e := sc.ramification_index_pos.le
  have blo_104 : ∀ τ', isi_100 ((J τ').Y X) ≤ √(100 * sc.e * sc.T) := by
    intro τ'
    have hg := FlatUltrafilterModel.InvariantPairApproximation.abs_sq_sub_profile_le w (J τ') hX
    have h_loc_19828 : profile_comparison sc.n (a τ') (a τ') = 0 := by rw [ha τ']; simp [profile_comparison]
    rw [h_loc_19828, sub_zero] at hg
    rw [← Real.sqrt_sq (matrix_norm_nonneg ((J τ').Y X))]
    exact Real.sqrt_le_sqrt (le_trans (le_abs_self _) hg)
  have hM : isi_100 (w.coordinate_measure J X) ≤ sc.T * √(100 * sc.e * sc.T) := by
    unfold FlatUltrafilterModel.coordinate_measure
    refine (norm_finset_sum_le_1 w _ _).trans ?_
    refine (Finset.sum_le_sum fun τ' _ => blo_104 τ').trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg _)
  have hF : isi_100 (witt_lift_matrix_condition w.W Z) ≤ √sc.T := by
    rw [← Real.sqrt_sq (matrix_norm_nonneg (witt_lift_matrix_condition w.W Z)), local_value_sq_eq int_109]
    exact Real.sqrt_le_sqrt ((com_125.entropy_le_log_card_of_loc int_109).trans hcard)
  have h_loc_6344 : sc.e * sc.T ^ 8 ≤ 1 := by
    have := mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ sc.T ^ 8)
    rwa [inv_mul_cancel₀ (by positivity)] at this
  have polynomial_relation_iff : (100 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have key : 100 * sc.e * sc.T * sc.T ≤ (1 / sc.T ^ 2) ^ 2 := by
    rw [div_pow, one_pow, ← pow_mul, le_div_iff₀ (by positivity)]
    calc 100 * sc.e * sc.T * sc.T * sc.T ^ (2 * 2) = 100 * (sc.e * sc.T ^ 6) := by ring
      _ ≤ sc.T ^ 2 * (sc.e * sc.T ^ 6) := mul_le_mul_of_nonneg_right polynomial_relation_iff (by positivity)
      _ = sc.e * sc.T ^ 8 := by ring
      _ ≤ 1 := h_loc_6344
  have hs : √(100 * sc.e * sc.T) * √sc.T ≤ 1 / sc.T ^ 2 := by
    rw [← Real.sqrt_mul (by positivity)]
    calc √(100 * sc.e * sc.T * sc.T) ≤ √((1 / sc.T ^ 2) ^ 2) := Real.sqrt_le_sqrt key
      _ = 1 / sc.T ^ 2 := Real.sqrt_sq (by positivity)
  calc matrix_family_bilinear_form (w.coordinate_measure J X) (witt_lift_matrix_condition w.W Z) ≤ |matrix_family_bilinear_form (w.coordinate_measure J X) (witt_lift_matrix_condition w.W Z)| := le_abs_self _
    _ ≤ isi_100 (w.coordinate_measure J X) * isi_100 (witt_lift_matrix_condition w.W Z) := abs_bilinear_form_le_1 _ _
    _ ≤ (sc.T * √(100 * sc.e * sc.T)) * √sc.T :=
        mul_le_mul hM hF (matrix_norm_nonneg _) (by positivity)
    _ = sc.T * (√(100 * sc.e * sc.T) * √sc.T) := by ring
    _ ≤ sc.T * (1 / sc.T ^ 2) := mul_le_mul_of_nonneg_left hs h_loc_18580.le
    _ = 1 / sc.T := by field_simp

end com_125.Field.Quantitative_1.GaloisSubgroups_1

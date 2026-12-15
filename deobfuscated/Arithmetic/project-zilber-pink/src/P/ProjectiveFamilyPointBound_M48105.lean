module

public import P.FlatUltrafilterModel_M04735
public import P.FinitePointModificationCongr_M12300
public import P.BoundedParameterSetOfLoc_M68071
import P.PrimePowPos_M23016
import P.FinsetSumCharacterCongr_M50030
import P.AdjointRelationOfTraceSqEq_M88747
import P.AlgebraicIndependentOfAdjoinEqTop_M62551
import P.ExistsColumnChoiceForDetProduct_M70893
import P.MulVolumeBallLeLintegralOfCircleAverag_M17602

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis

theorem projective_family_point_bound {K : Type} [Field K] [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    [DecidableEq (OnePoint K)] {W : NormalizedMeasureAction K} [W.IsDense] (N : Finset (OnePoint K)) (z : OnePoint K → BoundedLieFiltration W.M) {w : OnePoint K}
    (hw : w ∉ N) {Γ₁ Γ Θ : Type} [Fintype Γ] {T : characteristic_locus → Γ₁} {R : characteristic_locus → Γ} {Z₀ : characteristic_locus → Θ} (hT : Loc T) (hR : siegel_uniformization_1 R)
    (hi : Indep Z₀ R) (hfix : ∀ v ∈ N, bou_100 Z₀ (z v)) (h_le_5885 : observable_relation T Z₀) (t : ℝ≥0) (s : OnePoint K) :
    isi_100 (finite_point_modification p (insert w N) (Function.update z w (t • witt_lift_matrix_condition W T ⊞₂ t • witt_lift_matrix_condition W R)) s) ^ 2 =
      isi_100 (finite_point_modification p (insert w N) (Function.update z w (t • witt_lift_matrix_condition W T)) s) ^ 2 + (t : ℝ) ^ 2 * H R := by
  obtain ⟨B, h_loc_22355, h_mem_1976⟩ := siegel_uniformization_1.periodic_relation_of_coefficients hR hi.symm
  have h_loc_8599 : Mri_100.compatible_ring_filtrations (B.top W) (B.exi_106 W) := by
    show B.top W ⊞₂ B.exi_106 W = 0
    rw [binary_sum_comm]
    exact PrimeIndexedMeasures.boundary_add_top_eq_zero B
  have hnN : mem_polar_cone_1 (B.top W) ∧ B.power_series_evaluation_condition (B.top W) := ⟨(FilteredNilpotentGenerators.preserved_under_nonneg_shift (W := W) B).1, (FilteredNilpotentGenerators.power_series_evaluation_conditions (W := W) B).1⟩
  have h_loc_22400 : mem_polar_cone_1 (B.exi_106 W) ∧ B.power_series_evaluation_condition (B.exi_106 W) := ⟨(FilteredNilpotentGenerators.preserved_under_nonneg_shift (W := W) B).2, (FilteredNilpotentGenerators.power_series_evaluation_conditions (W := W) B).2⟩
  have hnR : B.top W = witt_lift_matrix_condition W R := h_loc_22355.top
  have hoff : ∀ y : W.M.F, bou_100 Z₀ y →
      Mri_100.weighted_witt_matrix_condition (B.top W) (B.exi_106 W) y ∧ matrix_family_bilinear_form (B.top W) y = 0 ∧ matrix_family_bilinear_form (B.exi_106 W) y = 0 :=
    fun y hy => pair_vanishing_of_compatible h_loc_8599 hnN h_loc_22400 (bou_100.exists_common_exceptional_integer hy h_mem_1976)
  have h_loc_1091 : bou_100 Z₀ (t • witt_lift_matrix_condition W T) := (box_cone_and_is_closed_of_bounded_parameters Z₀).1.smul t _ ((bounded_parameter_set_of_loc (W := W) hT).mono h_le_5885)
  have h_mem_1500 : ∀ v ∈ insert w N, bou_100 Z₀ (Function.update z w (t • witt_lift_matrix_condition W T) v) := by
    intro v wed_100
    rcases eq_or_ne v w with rfl | h
    · simpa using h_loc_1091
    · rw [Function.update_of_ne h]
      exact hfix v ((Finset.mem_insert.1 wed_100).resolve_left h)
  have hk : ∀ v ∈ insert w N, Mri_100.weighted_witt_matrix_condition (B.top W) (B.exi_106 W) (Function.update z w (t • witt_lift_matrix_condition W T) v) :=
    fun v wed_100 => (hoff _ (h_mem_1500 v wed_100)).1
  have h_le_267 := finite_modification_add_smul (p := p) (N := insert w N) (z := Function.update z w (t • witt_lift_matrix_condition W T)) (s := s) h_loc_8599 hk
    (fun v => if v = w then t else 0)
  have hsum : ∑ v ∈ insert w N, (if v = w then t else 0) = t := by
    rw [Finset.sum_insert hw,
      Finset.sum_eq_zero (fun v wed_100 => ite_eq_right_iff.2 (fun h : v = w => absurd (h ▸ wed_100) hw))]
    simp
  have h_loc_24305 : finite_point_modification p (insert w N) (Function.update z w (t • witt_lift_matrix_condition W T ⊞₂ t • witt_lift_matrix_condition W R)) s =
      finite_point_modification p (insert w N) (fun v => Function.update z w (t • witt_lift_matrix_condition W T) v ⊞₂ (if v = w then t else 0) • B.top W) s := by
    apply finite_point_modification_congr
    intro v _
    rcases eq_or_ne v w with rfl | h
    · simp [hnR]
    · simp [h]
  have hip : matrix_family_bilinear_form (finite_point_modification p (insert w N) (Function.update z w (t • witt_lift_matrix_condition W T)) s) (B.top W) = 0 := by
    have hK := weighted_condition_finite_modification (p := p) (N := insert w N) (z := Function.update z w (t • witt_lift_matrix_condition W T)) (s := s) h_loc_8599 hk
    have h1 := (h_loc_8599.filtration_split_iff _).1 hK
    have hpos := sum_pairing_le_modified_pairing (p := p) (N := insert w N) (z := Function.update z w (t • witt_lift_matrix_condition W T)) (s := s) (B.top W)
    have h_lt_1150 := sum_pairing_le_modified_pairing (p := p) (N := insert w N) (z := Function.update z w (t • witt_lift_matrix_condition W T)) (s := s) (B.exi_106 W)
    have e1 : ∑ v ∈ insert w N, matrix_family_bilinear_form (Function.update z w (t • witt_lift_matrix_condition W T) v) (B.top W) = 0 :=
      Finset.sum_eq_zero fun v wed_100 => by rw [matrix_family_pairing_comm]; exact (hoff _ (h_mem_1500 v wed_100)).2.1
    have e2 : ∑ v ∈ insert w N, matrix_family_bilinear_form (Function.update z w (t • witt_lift_matrix_condition W T) v) (B.exi_106 W) = 0 :=
      Finset.sum_eq_zero fun v wed_100 => by rw [matrix_family_pairing_comm]; exact (hoff _ (h_mem_1500 v wed_100)).2.2
    linarith
  rw [h_loc_24305, h_le_267, hsum, norm_add_sq_1, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, hip, mul_pow, hnR, local_value_sq_eq hR.1]
  ring

end com_125

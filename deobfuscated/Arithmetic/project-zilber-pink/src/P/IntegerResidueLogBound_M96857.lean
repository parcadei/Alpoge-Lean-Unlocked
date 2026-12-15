module
public import P.ResiduePairLift_M41975
import P.DependsOnSinglePrimeIndex_M11481
import P.EntropyLeOfObservable_M67268
import P.ExistsUniformTraceBound_M17797
import P.SiegelUniformizationCompEquiv_M36267
import P.FiltrationLevelConditionBoundedFiltrat_M52114
import P.BoundedParameterSetOfLoc_M68071

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

open FiniteMeasureModels number_field_zeta_condition.ResidueDistributions in
theorem integer_residue_log_bound {K : Type} [Field K] (W : NormalizedMeasureAction K) {Y N' : ℕ} (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    isi_100 (witt_lift_matrix_condition W (fin_110 (prime_index_window Y N'))) ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * N')) ∧
      (∀ v : ℤ, isi_100 (witt_lift_matrix_condition W (integer_residue_observable Y N' v)) ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * N'))) ∧
      isi_100 (finite_coordinate_element W (prime_index_window Y N')) ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * N')) := by
  haveI : NeZero Y := ⟨by omega⟩
  haveI : NeZero N' := ⟨by omega⟩
  set V : characteristic_locus → ZMod Y × ZMod N' × ZMod N' := fun o => (exists_geometric_bound_of_generators Y 0 o, exists_geometric_bound_of_generators N' 1 o, exists_geometric_bound_of_generators N' 2 o) with hV
  have h_subset_77 : Loc V := by
    have h0 := (ResidueSums.uniformization_of_modulus_ge_two (q := Y) (by omega) 0).1
    have h1 := (ResidueSums.uniformization_of_modulus_ge_two (q := N') (by omega) 1).1
    have h2 := (ResidueSums.uniformization_of_modulus_ge_two (q := N') (by omega) 2).1
    exact h0.exi_114 (h1.exi_114 h2)
  have h_le_6454 : (1 : ℝ) ≤ Y := by exact_mod_cast (by omega : 1 ≤ Y)
  have hN1 : (1 : ℝ) ≤ N' := by exact_mod_cast (by omega : 1 ≤ N')
  have analytic_polynomial_condition_94 : H V ≤ 2 * Real.log ((Y : ℝ) * N') := by
    have h := entropy_le_log_card h_subset_77
    have hc : (Fintype.card (ZMod Y × ZMod N' × ZMod N') : ℝ) = (Y : ℝ) * N' * N' := by
      simp [ZMod.card, mul_assoc]
    rw [hc] at h
    have e1 : Real.log ((Y : ℝ) * N' * N') = Real.log Y + Real.log N' + Real.log N' := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    have e2 : Real.log ((Y : ℝ) * N') = Real.log Y + Real.log N' :=
      Real.log_mul (by positivity) (by positivity)
    rw [e1] at h
    rw [e2]
    nlinarith [Real.log_nonneg h_le_6454, Real.log_nonneg hN1]
  have h_loc_20356 : observable_relation (fin_110 (prime_index_window Y N')) V := by
    intro o o' h
    simp only [hV, Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2⟩ := h
    funext ⟨m, hm⟩
    simp only [prime_index_window, Finset.mem_insert, Finset.mem_singleton] at hm
    show o m = o' m
    rcases hm with rfl | rfl | rfl
    · rw [ResidueSums.bounded_residue_coordinates_unique (by omega), ResidueSums.bounded_residue_coordinates_unique (by omega)] at h0
      exact (ResidueSums.thr_101 _ _).injective h0
    · rw [ResidueSums.bounded_residue_coordinates_unique (by omega), ResidueSums.bounded_residue_coordinates_unique (by omega)] at h1
      exact (ResidueSums.thr_101 _ _).injective h1
    · rw [ResidueSums.bounded_residue_coordinates_unique (by omega), ResidueSums.bounded_residue_coordinates_unique (by omega)] at h2
      exact (ResidueSums.thr_101 _ _).injective h2
  have hL : ∀ v : ℤ, observable_relation (integer_residue_observable Y N' v) V := by
    intro v o o' h
    simp only [hV, Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2⟩ := h
    simp only [integer_residue_observable, integer_observable, integer_coordinate_1, exists_uniform_adjoint_residual_bound, h0, h1, h2]
  have hT : H (fin_110 (prime_index_window Y N')) ≤ 2 * Real.log ((Y : ℝ) * N') := (entropy_le_of_observable h_subset_77 h_loc_20356).trans analytic_polynomial_condition_94
  refine ⟨?_, fun v => ?_, ?_⟩
  · have e := local_value_sq_eq (W := W) (loc_finite_coordinate_projection (prime_index_window Y N'))
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by rw [e]; exact hT))
  · have e := local_value_sq_eq (W := W) (h_subset_77.smooth_curve_pair_function (hL v))
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by rw [e]; exact (entropy_le_of_observable h_subset_77 (hL v)).trans analytic_polynomial_condition_94))
  · have e := (finite_coordinate_integrable_and_norm_sq (W := W) (prime_index_window Y N')).2
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by rw [e]; exact hT))

end com_125

module
public import P.FiniteGroupCoordinateComparison_M87540
import P.EventuallyNormSubFderivLeSecondVariabl_M49789

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1.subspace_bound_condition.GaloisSample
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


private theorem weight_family_integral_single {a : ℕ → ℝ → ℝ≥0} (ha : ∀ m, m ≠ 0 → a m = 0) {n : ℕ} (hn : 1 ≤ n) :
    weight_family_integral n a = ∫ μ in Set.Ioi (0 : ℝ), (a 0 μ : ℝ) / μ := by
  unfold weight_family_integral
  refine Finset.sum_eq_single 0 (fun m _ hm => ?_) (fun h => absurd (Finset.mem_range.2 (by omega)) h)
  simp [ha m hm]

private theorem scaled_ball_integral_eq_single (g : FiniteSetWithZeroAndFinset) (iA : ℕ) (Q : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    weight_family_integral n (scaled_ball_weight g iA Q) = weight_family_integral 1 (scaled_ball_weight g iA Q) := by
  have ha : ∀ m, m ≠ 0 → scaled_ball_weight g iA Q m = 0 := fun m hm => by
    funext μ
    simp [scaled_ball_weight, FiniteSetWithZeroAndFinset.ball_pair_weight, hm]
  rw [weight_family_integral_single ha hn, weight_family_integral_single ha le_rfl]

private theorem indep_of_joint_observable {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, characteristic_locus → Γ α} (h : joint_observable_condition Z)
    {j k : σ} (hjk : j ≠ k) : Indep (Z j) (Z k) := by
  obtain ⟨g, I, hd, h_linIndep_45⟩ := h.exists_reindex_disjoint_dependencies
  have h' := (indep_of_disjoint_supports (h_linIndep_45 j) (h_linIndep_45 k) (hd hjk)).prime_power_lift_condition_reindex g⁻¹
  have e : ∀ {Θ : Type} (Y : characteristic_locus → Θ), prime_power_lift_condition_reindex g⁻¹ (prime_power_lift_condition_reindex g Y) = Y := fun Y => by
    simpa using FiniteMeasureModels.reindex_inv_cancel g⁻¹ Y
  rwa [e, e] at h'

theorem ultrascale_coordinate_modulus_bound {w : FlatUltrafilterModel L} {c₂ cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : UltrascaleBallData w c₂ cF sc g measure_eq_2 σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)]
    (hN : K.U.SmallRangeSequence N) (iterated_ratio_closure : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (N α)) (hL : siegel_uniformization_1 (fun o α => iterated_ratio_closure α o)) (α : κ) :
    weight_family_integral 1 (scaled_ball_weight g (K.iA α) (padic_place_weight p)) - (sc.T ^ 5)⁻¹ ≤ matrix_family_bilinear_form (K.U.small_range_observable N hN iterated_ratio_closure) (witt_lift_matrix_condition w.W (iterated_ratio_closure α)) := by
  classical
  haveI : w.W.IsDense := Ext.is_dense_of_hypotheses _
  obtain ⟨Λ, exists_ad_nilpotent_eigenvector_of_row_pairings, -⟩ := K.good κ N id Function.injective_id hN
  have h_loc_14615 : K.U.small_range_observable N hN iterated_ratio_closure = Λ.field_range_le_of_ratios_generate iterated_ratio_closure := (exists_ad_nilpotent_eigenvector_of_row_pairings iterated_ratio_closure hL).symm
  have hU := joint_iff_marginals_and_independence.1 hL
  have hsum : ∑ γ, matrix_family_bilinear_form (witt_lift_matrix_condition w.W (iterated_ratio_closure α)) (Λ.part γ (iterated_ratio_closure γ)) ≤ matrix_family_bilinear_form (K.U.small_range_observable N hN iterated_ratio_closure) (witt_lift_matrix_condition w.W (iterated_ratio_closure α)) := by
    rw [h_loc_14615, matrix_family_pairing_comm]
    exact Ari_102.PrimeLocalAnalysis.sum_bilinear_form_le _ _ _
  have house_zero_2 : ∀ γ, γ ≠ α → matrix_family_bilinear_form (witt_lift_matrix_condition w.W (iterated_ratio_closure α)) (Λ.part γ (iterated_ratio_closure γ)) = 0 := by
    intro γ hγ
    rw [matrix_family_pairing_comm]
    exact (bilinear_pair_of_indep (indep_of_joint_observable hU.2 hγ) (Λ.fix γ (iterated_ratio_closure γ) (hU.1 γ))).2
  rw [Finset.sum_eq_single α (fun γ _ h => house_zero_2 γ h) (by simp)] at hsum
  have hα := Λ.uniform_finset_bound α (iterated_ratio_closure α) (hU.1 α)
  have he : Function.extend id (fun β => scaled_ball_weight g (K.iA β) (padic_place_weight p)) 0 α = scaled_ball_weight g (K.iA α) (padic_place_weight p) :=
    Function.injective_id.extend_apply _ _ α
  have hm : FlatUltrafilterModel.ultrascale_orbit_weight sc (FlatUltrafilterModel.galois_reindex_weights id σ fun β => scaled_ball_weight g (K.iA β) (padic_place_weight p)) α =
      weight_family_integral 1 (scaled_ball_weight g (K.iA α) (padic_place_weight p)) := by
    unfold FlatUltrafilterModel.ultrascale_orbit_weight
    rw [Finset.sum_eq_single σ (fun τ _ hτ => by simp [FlatUltrafilterModel.galois_reindex_weights, hτ, weight_family_integral]) (by simp)]
    simp only [FlatUltrafilterModel.galois_reindex_weights, if_pos rfl]
    rw [he]
    exact scaled_ball_integral_eq_single g (K.iA α) (padic_place_weight p) sc.one_le_parameter
  rw [hm, matrix_family_pairing_comm] at hα
  linarith [(abs_le.1 hα).1]

end com_125.Field.Quantitative_1.subspace_bound_condition.GaloisSample

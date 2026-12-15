module
public import P.ProjectiveLineMapCondition_M33943
public import P.FiniteCoordinateStabilizerFinite_M94947
public import P.FinitePolynomialSystemEstimate_M25480
public import P.ExistsColumnChoiceForDetProduct_M70893
public import P.PrimePowerLiftConditionReindex_M74183
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.DistLeOfObservableFamilyClose_M80661

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] (η : scalar_extension_condition_1 p W.M) (s : OnePoint (padic_matrix_set_transform p))

theorem single_depth_estimate_smul {g : residue_coordinate_space} (hg : ∀ s', g • η.exi_113 s' = η.exi_113 s') (z : W.M.F) :
    TranscendentalParameter.estimate_of_single_depth_weight s (g • z) η = TranscendentalParameter.estimate_of_single_depth_weight s z η := by
  have hη : η.hom (W.act.hom g) (W.ratio_multiplier_eq g Unit) = η :=
    TranscendentalParameter.ext_of_fiber_eq _ _ fun s' => by rw [TranscendentalParameter.hom_apply_fiber]; exact hg s'
  conv_lhs => rw [← hη]
  exact TranscendentalParameter.depth_weight_map η s z (W.act.hom g) (W.ratio_multiplier_eq g Unit)

theorem continuous_depth_estimate : Continuous fun z : W.M.F => TranscendentalParameter.estimate_of_single_depth_weight s z η := by
  refine LipschitzWith.continuous (K := (isi_100 η).toNNReal) (LipschitzWith.of_dist_le_mul fun z z' => ?_)
  have h1 := TranscendentalParameter.weight_sub_le_dist_mul_sqrt η s z z'
  have h2 := TranscendentalParameter.weight_sub_le_dist_mul_sqrt η s z' z
  rw [dist_comm z' z] at h2
  rw [Real.dist_eq, abs_le, Real.coe_toNNReal _ (show (0 : ℝ) ≤ isi_100 η from dist_nonneg)]
  constructor <;> linarith

theorem invariant_depth_estimate {Δ : Type} {T : characteristic_locus → Δ} {I : Finset prime_measure_index} (hT : DependsOn T (I : Set prime_measure_index)) {u : W.M.F}
    (hu : supported_on_variables I u) (hinv : ∀ g : residue_coordinate_space, prime_power_lift_condition_reindex g T = T → TranscendentalParameter.estimate_of_single_depth_weight s (g • u) η = TranscendentalParameter.estimate_of_single_depth_weight s u η) :
    TranscendentalParameter.estimate_of_single_depth_weight s u η ≤ TranscendentalParameter.estimate_of_single_depth_weight s (filtration_level_condition_bounded_filtration_map T u) η := by
  refine FiniteWeights_9.residue_invariance_of_reindex (I₀ := ∅) (Finset.disjoint_empty_right _) hT hu
    (A := {w | TranscendentalParameter.estimate_of_single_depth_weight s u η ≤ TranscendentalParameter.estimate_of_single_depth_weight s w η}) ⟨isClosed_le continuous_const (continuous_depth_estimate η s), ?_, ⟨u, show TranscendentalParameter.estimate_of_single_depth_weight s u η ≤ TranscendentalParameter.estimate_of_single_depth_weight s u η from le_rfl⟩⟩ ?_
  · intro x hx y hy t ht
    have hx' : TranscendentalParameter.estimate_of_single_depth_weight s u η ≤ TranscendentalParameter.estimate_of_single_depth_weight s x η := hx
    have hy' : TranscendentalParameter.estimate_of_single_depth_weight s u η ≤ TranscendentalParameter.estimate_of_single_depth_weight s y η := hy
    refine le_trans ?_ (TranscendentalParameter.depth_weight_measure_condition η s x y t ht)
    nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 hx'), mul_nonneg ht.1 (sub_nonneg.2 hy')]
  · intro g J hg _ _
    exact le_of_eq (hinv g hg).symm

end com_125.Cone

import P.ZmodPowMulCancel_M48641
import P.PairedIntegralsNonneg_M29632
import P.SqrtRadiusLe_M44105
import P.ExponentialDecayLeInvSqrt_M04019
import P.CompactChartDensityGluing_M69642
import P.ExistsThresholdForLogBound_M45441
import P.ScaleRadiusOfBoundedFiltration_M41166
import P.WeightedSumOnCountFibre_M95182
import P.MaskedCoefficientBot_M86432
import P.BinaryEntropyLeCauchyBound_M36161
import P.HasSumLogPrimeMulValuation_M39212
import P.GeneratedSublatticeOfWeightParity_M54562
import P.EventuallyCommonZeroCondition_M35098
import P.CompactChartDensityGluing_M24585
import P.EventuallyPrimeFinsetCondition_M01621
import P.PolynomialCostLeIterate_M63701
import P.EventuallyPrimeBound_M62650
import P.RankMapEvalEq_M72865
import P.HypersurfaceStabilizerCondition_M88585
import P.OneLeHeight_M51952
import P.LogarithmicRadiusEstimate_M02258
import P.ExistsThetaMemMulWithSmulIdentity_M93352
import P.ExistsBoundedIndexSpanningFamily_M22145
import P.Tower_M97999
import P.BoundOfDisjointPrimeSupports_M10547
import P.SumLogBlockBoundsLe_M52947
import P.DistNormalizeLeOfZero_M88122
import P.GaussianEvenMoment_M11322
import P.WittCoordinateLift_M64596
import P.ExponentGrowth_M14770
import P.ProjectiveImageCriterion_M17294
import P.ResidueDerivationIndependentSum_M37072
import P.ExistsAlgClosedValuationExtension_M27266
import P.NonemptySubspaceDegree_M55384

noncomputable section
namespace ExplicitBounds_1.RationalUltrascale
open Ari_102 w_arith w_arith.E

private theorem quadratic_le_of_large_power_le {b : ℕ} {J t : ℝ} (ht : 8 ≤ t)
    (blo_104 : t ^ (10 * (b + 30)) ≤ J) : 8 * t ^ 2 ≤ J :=
  calc 8 * t ^ 2 ≤ t * t ^ 2 := by gcongr
    _ = t ^ 3 := by ring
    _ ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ (by linarith) (by omega)
    _ ≤ J := blo_104

private theorem power_le_cube_of_large_power_le {Q t : ℝ} (hQ : 100 ≤ Q) (ht : Q ^ 200 ≤ t) :
    400 * Q ^ 14 ≤ t ^ 3 :=
  calc 400 * Q ^ 14 ≤ Q ^ 2 * Q ^ 14 := by gcongr; nlinarith
    _ = Q ^ 16 := by ring
    _ ≤ (Q ^ 200) ^ 3 := by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
    _ ≤ t ^ 3 := by gcongr

theorem exists_sparse_prime_set {n b C Q : ℕ} {c₀ J t : ℝ} (h_loc_15676 : PrimeSumParameters_2 n b C c₀ J t) (hQ : 100 ≤ Q)
    (hn : n ≤ Q) (ht : (Q : ℝ) ^ 200 ≤ t) :
    (∀ z ∈ rational_grid_1 J t Q, t ^ 2 ≤ z ∧ z ≤ 2 * J) ∧
      100 * (n : ℝ) * (rational_grid_1 J t Q).card ≤ t ^ 3 := by
  have hQ' : (100 : ℝ) ≤ Q := by exact_mod_cast hQ
  have h_loc_18107 : (Q : ℝ) ≤ t := (le_self_pow₀ (by linarith) (by norm_num)).trans ht
  have blo_104 : 8 * t ^ 2 ≤ J := quadratic_le_of_large_power_le (by linarith) h_loc_15676.scale_pow_le_3
  have h_loc_16021 : 0 ≤ J := by linarith [h_loc_15676.twenty_le_index]
  have h12 : 100 ≤ (Q : ℝ) ^ 12 := hQ'.trans (le_self_pow₀ (by linarith) (by norm_num))
  have h13 : 100 ≤ (Q : ℝ) ^ 13 := hQ'.trans (le_self_pow₀ (by linarith) (by norm_num))
  have h_ne_92 : J / (Q : ℝ) ^ 12 ≤ J / 100 := div_le_div_of_nonneg_left h_loc_16021 (by norm_num) h12
  have h_loc_8827 : J / (Q : ℝ) ^ 13 ≤ J / 100 := div_le_div_of_nonneg_left h_loc_16021 (by norm_num) h13
  refine ⟨fun z hz => ?_, ?_⟩
  · simp only [rational_grid_1, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hz
    rcases hz with rfl | ⟨i, hi, rfl⟩
    · exact ⟨le_rfl, by linarith⟩
    · have hi' : (i : ℝ) * (J / (Q : ℝ) ^ 13) ≤ J + J / (Q : ℝ) ^ 13 :=
        calc (i : ℝ) * (J / (Q : ℝ) ^ 13) ≤ ((Q : ℝ) ^ 13 + 1) * (J / (Q : ℝ) ^ 13) := by
              gcongr; exact_mod_cast (by omega : i ≤ Q ^ 13 + 1)
          _ = J + J / (Q : ℝ) ^ 13 := by rw [add_mul, mul_div_cancel₀ _ (by positivity), one_mul]
      have : 0 ≤ J / (Q : ℝ) ^ 12 := by positivity
      have : 0 ≤ (i : ℝ) * (J / (Q : ℝ) ^ 13) := by positivity
      unfold prime_sum_error
      constructor <;> nlinarith
  · have hc : (rational_grid_1 J t Q).card ≤ Q ^ 13 + 3 := by
      have := (Finset.card_image_le (s := Finset.range (Q ^ 13 + 2))
        (f := fun i : ℕ => prime_sum_error J t Q + i * (J / (Q : ℝ) ^ 13))).trans_eq
        (Finset.card_range _)
      exact (Finset.card_insert_le _ _).trans (by omega)
    have hc' : ((rational_grid_1 J t Q).card : ℝ) ≤ 4 * (Q : ℝ) ^ 13 :=
      (Nat.cast_le.2 hc).trans (by push_cast; linarith)
    calc 100 * (n : ℝ) * (rational_grid_1 J t Q).card ≤ 100 * Q * (4 * (Q : ℝ) ^ 13) := by
          gcongr
      _ = 400 * (Q : ℝ) ^ 14 := by ring
      _ ≤ t ^ 3 := power_le_cube_of_large_power_le hQ' ht

theorem cubic_splitting_size_bounds {T : w_arith.FiniteVariableData} {s : Pri_101.RationalUltrascale} {m : ℕ} (hyp :
    PrimeListAlgorithms.CubicSplittingHeightData T s m) :
    T.n ≤ m ∧ 0 < T.n ∧ 100 ≤ 100 * m ^ 3 ∧ T.n ≤ 100 * m ^ 3 := by
  have hnm : T.n ≤ m := hyp.wf.card.2.1.trans hyp.k
  have hm : 1 ≤ m := hyp.wf.card.2.2.trans_le hyp.k
  have hn : 0 < T.n := let ⟨l⟩ :=
      hyp.wf.ne; (hyp.wf.dep l).1.trans_le (hyp.wf.dep l).2
  have thr_100 : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
  exact ⟨hnm, hn, by omega, by omega⟩

end ExplicitBounds_1.RationalUltrascale

module
public import P.FiniteFiberMapEqModification_M81457

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace com_125.Field.subspace_bound_condition
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform

variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem local_exponent_sum_sub_correction (s : OnePoint K) (θ ε : ℝ≥0) (h_ne_zero_1249 : 0 < θ) (h_le_5931 : θ < 1) (hε : 0 < ε) {m o residue_measure_scale : ℝ}
    {z₀ y : M.F} {ζ : scalar_extension_condition_1 p M}
    (h1 : m / θ - o ≤ TranscendentalParameter.estimate_of_single_depth_weight s (θ⁻¹ • z₀) ζ)
    (h2 : (ε / (1 - θ) : ℝ≥0) * isi_100 y ^ 2 - o ≤ TranscendentalParameter.estimate_of_single_depth_weight s ((ε / (1 - θ)) • y) ζ)
    (h3 : matrix_family_bilinear_form z₀ y ≤ m) (h4 : dist (ζ.exi_113 s) y ≤ residue_measure_scale) :
    ε * isi_100 y ^ 2 - o - isi_100 z₀ * residue_measure_scale ≤ TranscendentalParameter.estimate_of_single_depth_weight s (z₀ ⊞₂ ε • y) ζ - TranscendentalParameter.estimate_of_single_depth_weight s z₀ ζ := by
  have h_lt_437 : (θ : ℝ) < 1 := by exact_mod_cast h_le_5931
  have h_loc_19296 : (0 : ℝ) < θ := by exact_mod_cast h_ne_zero_1249
  have hsub : ((1 - θ : ℝ≥0) : ℝ) = 1 - θ := NNReal.coe_sub h_le_5931.le
  have eva_108 : (1 - θ : ℝ≥0) ≠ 0 := by
    intro h
    have := congrArg (fun a : ℝ≥0 => (a : ℝ)) h
    simp only [hsub, NNReal.coe_zero] at this
    linarith
  have ht : (1 - (θ : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hA : (1 - (1 - (θ : ℝ))).toNNReal = θ := by
    rw [sub_sub_cancel]; exact Real.toNNReal_coe
  have hB : (1 - (θ : ℝ)).toNNReal = 1 - θ := by
    rw [← hsub]; exact Real.toNNReal_coe
  have h_loc_17783 : Had_100.exists_iterate_stable_prime_subset (θ⁻¹ • z₀) ((ε / (1 - θ)) • y) (1 - (θ : ℝ)) = z₀ ⊞₂ ε • y := by
    rw [MetricCone.geodesic_eq_weighted_pair _ _ ht, hA, hB, smul_smul, smul_smul, mul_inv_cancel₀ h_ne_zero_1249.ne',
      mul_div_cancel₀ _ eva_108, one_smul]
  have hcon := TranscendentalParameter.depth_weight_measure_condition (ξ := ζ) (s := s) (θ⁻¹ • z₀) ((ε / (1 - θ)) • y) (1 - (θ : ℝ)) ht
  simp only [sub_sub_cancel] at hcon
  rw [h_loc_17783] at hcon
  have hlo_133 := TranscendentalParameter.depth_weight_le_pairing (ξ := ζ) (s := s) (z := z₀)
  have hlip := MetricCone.pairing_sub_le_dist_mul_norm z₀ (ζ.exi_113 s) y
  have h_loc_19254 : isi_100 z₀ * dist (ζ.exi_113 s) y ≤ isi_100 z₀ * residue_measure_scale :=
    mul_le_mul_of_nonneg_left h4 (MetricCone.matrix_norm_nonneg z₀)
  have hc : ((ε / (1 - θ) : ℝ≥0) : ℝ) = (ε : ℝ) / (1 - θ) := by
    rw [NNReal.coe_div, hsub]
  rw [hc] at h2
  have e1 : (θ : ℝ) * (m / θ - o) = m - θ * o := by
    field_simp
  have e2 : (1 - (θ : ℝ)) * ((ε : ℝ) / (1 - θ) * isi_100 y ^ 2 - o) = ε * isi_100 y ^ 2 - (1 - θ) * o := by
    have : (1 - (θ : ℝ)) ≠ 0 := by linarith
    field_simp
  have shifted_commutator_sandwich_eq_zero := mul_le_mul_of_nonneg_left h1 h_loc_19296.le
  have mul_106 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 - θ)
  rw [e1] at shifted_commutator_sandwich_eq_zero
  rw [e2] at mul_106
  linarith

end com_125.Field.subspace_bound_condition

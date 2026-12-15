module

public import P.CombineResidueCoordinatesSpec_M58629
public import P.ResidueCellEstimate_M85243
public import P.RationalUltrascale_M24752
public import P.LocalExponentSumSubCorrection_M52190
public import P.PrimeUltrascaleBounds_M93821
public import P.ExistsMeasureScaleThreshold_M71258
public import P.UniformEntropyEqSumLog_M92790

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.ResidueMeasures_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm

theorem exists_endpoint_estimate_exponent (hS : galois_field_measure_condition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ Z : characteristic_locus → Box N, siegel_uniformization_1 Z → ∀ B : FilteredNilpotentGenerators, B.Is Z → isi_100 (B.top w.A.toNormalizedMeasureAction) ^ 2 ≤ sc.T ^ 2 →
        -(∑ α, weight_family_integral sc.n (st α)) - (sc.T ^ c₁)⁻¹ ≤
          matrix_family_bilinear_form ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y Z) (B.exi_106 w.A.toNormalizedMeasureAction) := by
  obtain ⟨valuation_det_le_of_span, hb⟩ := exists_measure_scale_threshold_1 hS (c₁ + 2)
  refine ⟨max valuation_det_le_of_span (c₁ + 6), ?_⟩
  intro c hc w sc g hR hG Pl h_arg_11590 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u hu Z int_109 B h_mem_481 _hB
  have hchain := ResidueBoxes.invariant_pair_endpoint_estimate e st N Q J u Z int_109 B h_mem_481
    (fun B' hP => hb c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q H hC J u hu B' Z hP)
    (fun B' hB' => ResidueBoxes.finite_ball_modulus_estimate hC int_109 hB')
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have he0 : 0 < sc.e := sc.ramification_index_pos
  have hcard := ResidueBoxes.prime_ultrascale_card_bound hC
  set P : ℝ := sc.T ^ c₁ with h_loc_20177
  have hP : 0 < P := by positivity
  have ten_101 : P * sc.T ^ 6 ≤ sc.T ^ c := by
    rw [h_loc_20177, ← pow_add]
    exact pow_le_pow_right₀ pol_110 (le_of_max_le_right hc)
  have h_mem_2474 : sc.e * (P * sc.T ^ 6) ≤ 1 := by
    have h1 : sc.e ≤ (sc.T ^ c)⁻¹ := hR.1.1
    calc sc.e * (P * sc.T ^ 6) ≤ sc.e * sc.T ^ c := mul_le_mul_of_nonneg_left ten_101 he0.le
      _ ≤ (sc.T ^ c)⁻¹ * sc.T ^ c := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hA : (Fintype.card σ : ℝ) * (100 * sc.e * sc.T ^ 2) * (P * sc.T ^ 2) ≤ 1 := by
    have h_loc_18083 : (Fintype.card σ : ℝ) * 100 ≤ sc.T * sc.T := mul_le_mul hcard hT (by norm_num) adj_101.le
    have hnn : 0 ≤ sc.e * sc.T ^ 2 * (P * sc.T ^ 2) := by positivity
    calc (Fintype.card σ : ℝ) * (100 * sc.e * sc.T ^ 2) * (P * sc.T ^ 2)
        = ((Fintype.card σ : ℝ) * 100) * (sc.e * sc.T ^ 2 * (P * sc.T ^ 2)) := by ring
      _ ≤ (sc.T * sc.T) * (sc.e * sc.T ^ 2 * (P * sc.T ^ 2)) := mul_le_mul_of_nonneg_right h_loc_18083 hnn
      _ = sc.e * (P * sc.T ^ 6) := by ring
      _ ≤ 1 := h_mem_2474
  have hA' : (Fintype.card σ : ℝ) * (100 * sc.e * sc.T ^ 2) ≤ (2 * P)⁻¹ := by
    rw [show (2 * P)⁻¹ = 1 / (2 * P) by ring, le_div_iff₀ (by positivity)]
    have h2 : (2 : ℝ) ≤ sc.T ^ 2 := by nlinarith
    have hnn : 0 ≤ (Fintype.card σ : ℝ) * (100 * sc.e * sc.T ^ 2) * P := by positivity
    calc (Fintype.card σ : ℝ) * (100 * sc.e * sc.T ^ 2) * (2 * P)
        = (Fintype.card σ : ℝ) * (100 * sc.e * sc.T ^ 2) * P * 2 := by ring
      _ ≤ (Fintype.card σ : ℝ) * (100 * sc.e * sc.T ^ 2) * P * sc.T ^ 2 := mul_le_mul_of_nonneg_left h2 hnn
      _ = (Fintype.card σ : ℝ) * (100 * sc.e * sc.T ^ 2) * (P * sc.T ^ 2) := by ring
      _ ≤ 1 := hA
  have hB' : sc.T * (sc.T ^ (c₁ + 2))⁻¹ ≤ (2 * P)⁻¹ := by
    have h_loc_6248 : sc.T ^ (c₁ + 2) = P * sc.T ^ 2 := by rw [h_loc_20177, pow_add]
    rw [h_loc_6248, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have h3 : (2 * P)⁻¹ * (P * sc.T ^ 2) = sc.T ^ 2 / 2 := by field_simp <;> ring
    rw [h3]
    nlinarith
  have hsum : (Fintype.card σ : ℝ) * (100 * sc.e * sc.T ^ 2) + sc.T * (sc.T ^ (c₁ + 2))⁻¹ ≤ P⁻¹ := by
    have h4 : (2 * P)⁻¹ + (2 * P)⁻¹ = P⁻¹ := by field_simp <;> ring
    linarith
  linarith

end ExtendedRiemannHypothesis_1.BlockNormalForm.ResidueMeasures_1

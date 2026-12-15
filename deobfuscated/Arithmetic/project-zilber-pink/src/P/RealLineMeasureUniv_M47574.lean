module
public import P.ScalarExtensionEstimates_M95462
public import P.OneLtAndLtPrimeOfMem_M51629
public import P.DenMulMatrixEqOne_M29024
public import P.MeasureComplFundamentalInterval_M70446
public import P.ReduceLieEquationsNeZero_M28180

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.IntegrableFunctions_10
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform com_125.Cone com_125.PrimeMeasureWeights com_125.PrimeIntegrals_1

variable {p : ℕ} [Fact p.Prime]

theorem smul_concatenate_intervals {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (c : ℝ≥0) : nonnegative_function_family_bound n (c • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul c, ⟨c * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · exact mul_le_mul_of_nonneg_left (hd m μ) (by positivity)
  · simp [hz m hm']

theorem family_bound_mono {i n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound i a) (h : i ≤ n) : nonnegative_function_family_bound n a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun m hm => ha.2.2.2 m (h.trans hm)⟩

theorem real_line_measure_univ_1 : (rea_101 p).real Set.univ = Real.log p := by
  have h2 : (Measure.map Real.log (rea_101 p)) Set.univ = (rea_101 p) Set.univ := by
    rw [Measure.map_apply Real.measurable_log MeasurableSet.univ, Set.preimage_univ]
  rw [PrimeMeasureBounds_6.map_log_real_line_measure, Measure.restrict_apply_univ, Real.volume_Ico, zero_add, sub_zero] at h2
  rw [measureReal_def, ← h2,
    ENNReal.toReal_ofReal (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))]

theorem prime_profile_pairing_le {f g : ℝ → ℝ≥0} {F G : ℝ} (hf : ∀ μ, (f μ : ℝ) ≤ F) (hg : ∀ μ, (g μ : ℝ) ≤ G)
    (hF : 0 ≤ F) : pri_101 p f g ≤ F * G * Real.log p := by
  have := OrthogonalIdempotentDecomposition_1.is_finite_measure_real_line (p := p)
  have h := norm_integral_le_of_norm_le_const (μ := rea_101 p) (f := fun μ => (f μ : ℝ) * g μ) (C := F * G)
    (Filter.Eventually.of_forall fun μ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul (hf μ) (hg μ) (by positivity) hF)
  rw [real_line_measure_univ_1, Real.norm_eq_abs] at h
  unfold pri_101
  exact (le_abs_self _).trans h

theorem profile_pairing_integral_bound {n : ℕ} {f g : ℕ → ℝ → ℝ≥0} {F G : ℝ} (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hf : ∀ m, ∀ μ ∈ ima_100 p, (f m μ : ℝ) ≤ F) (hg : ∀ m, ∀ μ ∈ ima_100 p, (g m μ : ℝ) ≤ G) :
    ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (f m)) (com_125.mat_100 p (g m)) ≤ n * (F * G * Real.log p) := by
  have hc : ∀ (u : ℕ → ℝ → ℝ≥0) (U : ℝ), 0 ≤ U → (∀ m, ∀ μ ∈ ima_100 p, (u m μ : ℝ) ≤ U) →
      ∀ m μ, (com_125.mat_100 p (u m) μ : ℝ) ≤ U := by
    intro u U hU hu m μ
    by_cases hμ : μ ∈ ima_100 p
    · simp only [com_125.mat_100, Set.indicator_of_mem hμ]; exact hu m μ hμ
    · simp only [com_125.mat_100, Set.indicator_of_notMem hμ, NNReal.coe_zero]; exact hU
  calc _ ≤ ∑ m ∈ Finset.range n, F * G * Real.log p :=
        Finset.sum_le_sum fun m _ => prime_profile_pairing_le (hc f F hF hf m) (hc g G hG hg m) hF
    _ = n * (F * G * Real.log p) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem local_mean_pairing_smul_left (c : ℝ≥0) (f g : ℝ → ℝ≥0) :
    pri_101 p (com_125.mat_100 p (c • f)) g = c * pri_101 p (com_125.mat_100 p f) g := by
  unfold pri_101
  rw [← integral_const_mul]
  congr 1; funext μ
  by_cases hμ : μ ∈ ima_100 p <;> simp [com_125.mat_100, hμ, mul_assoc]

theorem pairing_convex_combination (n : ℕ) (c : ℝ≥0) (a b C : ℕ → ℝ → ℝ≥0) :
    sum_100 p n (c • a + c • b) C = c * sum_100 p n (fun i μ => a i μ + b i μ) C := by
  unfold sum_100
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (c • a + c • b) i = c • fun μ => a i μ + b i μ := by funext μ; simp [mul_add]
  rw [this, local_mean_pairing_smul_left]

theorem local_profile_add {f g h : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) (h_loc_13043 : ∃ B : ℝ≥0, ∀ μ, h μ ≤ B) :
    pri_101 p (com_125.mat_100 p (f + g)) (com_125.mat_100 p h) =
      pri_101 p (com_125.mat_100 p f) (com_125.mat_100 p h) + pri_101 p (com_125.mat_100 p g) (com_125.mat_100 p h) := by
  have := OrthogonalIdempotentDecomposition_1.is_finite_measure_real_line (p := p)
  obtain ⟨h_loc_6597, h_ne_zero_85⟩ := h_loc_13043
  have hI : ∀ u : ℝ → ℝ≥0, Measurable u → (∃ B : ℝ≥0, ∀ μ, u μ ≤ B) →
      Integrable (fun μ => (com_125.mat_100 p u μ : ℝ) * com_125.mat_100 p h μ) (rea_101 p) := by
    rintro u hu ⟨B, hB⟩
    refine Integrable.of_bound (((hu.indicator mea_101).coe_nnreal_real).mul
      ((hh.indicator mea_101).coe_nnreal_real)).aestronglyMeasurable ((B : ℝ) * h_loc_6597)
      (Filter.Eventually.of_forall fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul (NNReal.coe_le_coe.2 ((Set.indicator_le_self _ _ μ).trans (hB μ)))
      (NNReal.coe_le_coe.2 ((Set.indicator_le_self _ _ μ).trans (h_ne_zero_85 μ))) (by positivity) (by positivity)
  unfold pri_101
  rw [← integral_add (hI f hf hfb) (hI g hg hgb)]
  congr 1; funext μ
  by_cases hμ : μ ∈ ima_100 p <;> simp [com_125.mat_100, hμ, add_mul]

theorem mean_square_limit_compatible {f f' g : ℝ → ℝ≥0} (h : ∀ μ ∈ ima_100 p, f μ * g μ = f' μ * g μ) :
    pri_101 p (com_125.mat_100 p f) (com_125.mat_100 p g) = pri_101 p (com_125.mat_100 p f') (com_125.mat_100 p g) := by
  unfold pri_101; congr 1; funext μ
  by_cases hμ : μ ∈ ima_100 p
  · simp only [com_125.mat_100, Set.indicator_of_mem hμ]; exact_mod_cast h μ hμ
  · simp [com_125.mat_100, hμ]

theorem integral_sub_mul_coordinate (hw : pri_102) {f g : ℝ → ℝ≥0} (hfg : ∀ μ ∈ ima_100 p, g μ ≤ f μ) :
    pri_101 p (com_125.mat_100 p (fun μ => f μ - g μ)) (com_125.mat_100 p nonnegative_weight) = ∫ μ in ima_100 p, ((f μ : ℝ) - g μ) * μ ∂rea_101 p := by
  unfold pri_101
  rw [← integral_indicator mea_101]
  congr 1; funext μ
  by_cases hμ : μ ∈ ima_100 p
  · have h1 := (one_lt_and_lt_prime_of_mem hw hμ).1
    simp only [com_125.mat_100, Set.indicator_of_mem hμ, nonnegative_weight, NNReal.coe_sub (hfg μ hμ),
      Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ μ)]
  · simp [com_125.mat_100, hμ]

theorem uniformization_trace {n : ℕ} {E₁ E₂ L L' : characteristic_locus → ZMod (p ^ n)} {v : OnePoint (ZMod p)}
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (hF : projective_direction_relation E₁ E₂ v L L') : siegel_uniformization_1 (exi_114 L L') := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  exact PrimeIndexedMeasures.siegel_uniformization_linear_combination hE ((Matrix.isUnit_iff_isUnit_det g).2 hg)

theorem siegel_uniformization_fst {n : ℕ} {L L' : characteristic_locus → ZMod (p ^ n)} (h : siegel_uniformization_1 (exi_114 L L')) : siegel_uniformization_1 L := h.exists_level_three_translate

theorem siegel_uniformization_snd_1 {n : ℕ} {L L' : characteristic_locus → ZMod (p ^ n)} (h : siegel_uniformization_1 (exi_114 L L')) : siegel_uniformization_1 L' := h.snd

theorem weighted_rank_congr {W : prime_measure_space_2 p} {N : Finset (OnePoint (ZMod p))} {z z' : OnePoint (padic_matrix_set_transform p) → W.M.F} {ξ : scalar_extension_condition_1 p W.M}
    (h : ∀ v ∈ N, z (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) = z' (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v)) :
    TranscendentalParameter.PolynomialGrowthFiltration (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)) z ξ = TranscendentalParameter.PolynomialGrowthFiltration (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)) z' ξ := by
  unfold TranscendentalParameter.PolynomialGrowthFiltration
  rw [Finset.sum_map, Finset.sum_map, Finset.sum_congr rfl fun v wed_100 => by rw [h v wed_100]]

end com_125.IntegrableFunctions_10

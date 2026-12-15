module
public import P.ProjectiveLineMapCondition_M33943
public import P.SumFiltrationIncrementsCongr_M91076
public import P.DisjointFamilyEstimate_M10878
public import P.InnerProductBoundComm_M37865
public import P.InterlacedProfileEstimate_M26377
public import P.ThetaIntervalEstimate_M67300
public import P.ProjectiveResidueFormBound_M04298
public import P.FamilyBoundSmul_M43210
public import P.BoundedProjectiveResidueWeight_M44331
public import P.ConstantFamilySum_M37162
public import P.GrowthFiltrationInsert_M03636
public import P.FamilyBoundAdd_M30296
public import P.ExistsExponentialCountingParameters_M52070

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.PrimeIntegrability_2
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform com_125.Cone
open com_125.Cone.PrimeMoments com_125.Cone.PrimeIntegrals_2

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}

variable {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {Δ : Type} {Z : characteristic_locus → Δ} {y₀ : W.M.F} {v : OnePoint (ZMod p)}
  {L L' : characteristic_locus → ZMod (p ^ n)}

theorem padic_transcendental_parameter_bound {M : Fin_101.{0} (padic_matrix_set_transform p)} {N' : Finset (OnePoint (padic_matrix_set_transform p))} {z z' : OnePoint (padic_matrix_set_transform p) → M.F}
    {h h' η : scalar_extension_condition_1 p M} (H : TranscendentalParameter.ExtremalGrowthParameter N' z h) (H' : TranscendentalParameter.ExtremalGrowthParameter N' z' h') (hη : η.transcendental_parameter_condition)
    (hD : isi_100 η ^ 2 ≤ TranscendentalParameter.PolynomialGrowthFiltration N' z' η) :
    dist η h ≤ √(isi_100 h' ^ 2 - isi_100 η ^ 2) + ∑ v ∈ N', dist (z v) (z' v) := by
  have hs := H'.growth_sub_sq_le_sub_dist_sq hη
  have h1 : dist η h' ≤ √(isi_100 h' ^ 2 - isi_100 η ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have h2 := H.dist_le_of_approx_minimizers H'
  calc dist η h ≤ dist η h' + dist h' h := dist_triangle _ _ _
    _ ≤ _ := by rw [dist_comm h' h]; linarith

theorem coefficient_bound_le_of_transcendental {M : Fin_101.{0} (padic_matrix_set_transform p)} {N' : Finset (OnePoint (padic_matrix_set_transform p))} {z z' : OnePoint (padic_matrix_set_transform p) → M.F}
    {h h' η : scalar_extension_condition_1 p M} (H : TranscendentalParameter.ExtremalGrowthParameter N' z h) (H' : TranscendentalParameter.ExtremalGrowthParameter N' z' h') (hη : η.transcendental_parameter_condition) :
    h.coefficient_bound_of_algebraic_independence ≤ η.coefficient_bound_of_algebraic_independence + isi_100 η * isi_100 h' - isi_100 h ^ 2 + (∑ v ∈ N', dist (z v) (z' v)) * isi_100 h +
      (∑ v ∈ N', isi_100 (z' v)) * dist η h := by
  have heq := H.eq
  have hle := H'.le η hη
  unfold TranscendentalParameter.PolynomialGrowthFiltration at heq hle
  have hip : matrix_family_bilinear_form η h' ≤ isi_100 η * isi_100 h' := (le_abs_self _).trans (abs_bilinear_form_le_1 _ _)
  have hc1 : ∀ v ∈ N', TranscendentalParameter.estimate_of_single_depth_weight v (z v) h ≤
      TranscendentalParameter.estimate_of_single_depth_weight v (z' v) η + dist (z v) (z' v) * isi_100 h + isi_100 (z' v) * dist η h := by
    intro v _
    have a1 := TranscendentalParameter.weight_sub_le_dist_mul_sqrt h v (z v) (z' v)
    have a2 := TranscendentalParameter.depth_weight_lipschitz_bound h η v (z' v)
    rw [dist_comm h η] at a2
    linarith
  have hsum := Finset.sum_le_sum hc1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hsum
  linarith

theorem padic_projective_point_estimate {M : Fin_101.{0} (padic_matrix_set_transform p)} {N' : Finset (OnePoint (padic_matrix_set_transform p))} {z' : OnePoint (padic_matrix_set_transform p) → M.F}
    {h h' η : scalar_extension_condition_1 p M} (H' : TranscendentalParameter.ExtremalGrowthParameter N' z' h') (hη : η.transcendental_parameter_condition) (s : OnePoint (padic_matrix_set_transform p))
    (x : M.F) {A : ℝ} (hA : isi_100 η ^ 2 + A ≤ TranscendentalParameter.PolynomialGrowthFiltration N' z' η + TranscendentalParameter.estimate_of_single_depth_weight s x η) :
    A - isi_100 η * (isi_100 h' - isi_100 η) - isi_100 x * dist η h ≤ TranscendentalParameter.estimate_of_single_depth_weight s x h := by
  have hle := H'.le η hη
  have hip : matrix_family_bilinear_form η h' ≤ isi_100 η * isi_100 h' := (le_abs_self _).trans (abs_bilinear_form_le_1 _ _)
  have a2 := TranscendentalParameter.depth_weight_lipschitz_bound η h s x
  have e : isi_100 η * (isi_100 h' - isi_100 η) = isi_100 η * isi_100 h' - isi_100 η ^ 2 := by ring
  linarith

theorem subspace_comparison_le {a₁ a₂ : ℕ → ℝ → ℝ≥0} (_h₁ : nonnegative_function_family_bound n a₁) (_h₂ : nonnegative_function_family_bound n a₂) {δ : ℝ}
    (h_arg_12566 : 0 ≤ δ) (h : ∀ m, ∀ μ ∈ ima_100 p, |(a₁ m μ : ℝ) - a₂ m μ| ≤ δ) :
    subspace_comparison p n a₁ a₂ ≤ n * δ ^ 2 * (rea_101 p).real Set.univ := by
  have := Ari_102.Pri_101.OrthogonalIdempotentDecomposition_1.is_finite_measure_real_line (p := p)
  unfold subspace_comparison
  have h_loc_5629 : ∀ i ∈ Finset.range n,
      summable_on_cone_of_polynomial_bound p (com_125.mat_100 p (a₁ i)) (com_125.mat_100 p (a₂ i)) ≤ δ ^ 2 * (rea_101 p).real Set.univ := by
    intro i _
    unfold summable_on_cone_of_polynomial_bound
    have hle : ∀ μ, ((com_125.mat_100 p (a₁ i) μ : ℝ) - com_125.mat_100 p (a₂ i) μ) ^ 2 ≤ δ ^ 2 := by
      intro μ
      by_cases hμ : μ ∈ ima_100 p
      · simp only [com_125.mat_100, Set.indicator_of_mem hμ]
        calc ((a₁ i μ : ℝ) - a₂ i μ) ^ 2 = |(a₁ i μ : ℝ) - a₂ i μ| ^ 2 := (sq_abs _).symm
          _ ≤ δ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (h i μ hμ) 2
      · simp only [com_125.mat_100, Set.indicator_of_notMem hμ]
        simp only [NNReal.coe_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        positivity
    calc ∫ μ, ((com_125.mat_100 p (a₁ i) μ : ℝ) - com_125.mat_100 p (a₂ i) μ) ^ 2 ∂rea_101 p ≤ ∫ _μ, δ ^ 2 ∂rea_101 p :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _) (integrable_const _)
            (Filter.Eventually.of_forall hle)
      _ = δ ^ 2 * (rea_101 p).real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
  calc _ ≤ ∑ _i ∈ Finset.range n, δ ^ 2 * (rea_101 p).real Set.univ := Finset.sum_le_sum h_loc_5629
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

theorem projective_weight_error_bound {a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ w, nonnegative_function_family_bound n (a w))
    (hc : ∀ w, nonnegative_function_family_bound n (c w)) (ha' : ∀ w, nonnegative_function_family_bound n (a' w)) (hc' : ∀ w, nonnegative_function_family_bound n (c' w))
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) {δ : ℝ} (hδ : 0 ≤ δ)
    (nonvanishing_on_closed_ball_of_frequently : ∀ w m, ∀ μ ∈ ima_100 p, |(a w m μ : ℝ) - a' w m μ| ≤ δ ∧ |(c w m μ : ℝ) - c' w m μ| ≤ δ) (y : W.M.F) :
    ∑ w ∈ N, dist (projective_residue_weight S n (a w) (c w) E₁ E₂ w ⊞₂ y) (projective_residue_weight S n (a' w) (c' w) E₁ E₂ w ⊞₂ y) ≤
      N.card * (√(2 * n * (rea_101 p).real Set.univ) * δ) := by
  have bounded_field_representation_one : ∀ w ∈ N, dist (projective_residue_weight S n (a w) (c w) E₁ E₂ w ⊞₂ y) (projective_residue_weight S n (a' w) (c' w) E₁ E₂ w ⊞₂ y) ≤
      √(2 * n * (rea_101 p).real Set.univ) * δ := by
    intro w _
    refine (MetricCone.dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    rw [show √(2 * n * (rea_101 p).real Set.univ) * δ = √(2 * n * (rea_101 p).real Set.univ * δ ^ 2) by
      rw [Real.sqrt_mul' _ (sq_nonneg δ), Real.sqrt_sq hδ]]
    apply Real.le_sqrt_of_sq_le
    rw [residue_distance_sq S (ha w) (hc w) (ha' w) (hc' w) hE w]
    have h1 := subspace_comparison_le (ha w) (ha' w) hδ (fun m μ hμ => (nonvanishing_on_closed_ball_of_frequently w m μ hμ).1)
    have h2 := subspace_comparison_le (hc w) (hc' w) hδ (fun m μ hμ => (nonvanishing_on_closed_ball_of_frequently w m μ hμ).2)
    linarith
  calc _ ≤ ∑ _w ∈ N, √(2 * n * (rea_101 p).real Set.univ) * δ := Finset.sum_le_sum bounded_field_representation_one
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem interlacing_profile_estimate {a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0}
    (hac : ∀ w m, ∀ μ ∈ ima_100 p, c w m μ ≤ a w m μ ∧ a w (m + 1) μ ≤ c w m μ)
    (h_le_8098 : ∀ w m, ∀ μ ∈ ima_100 p, c' w m μ ≤ a' w m μ ∧ a' w (m + 1) μ ≤ c' w m μ) {δ : ℝ}
    (nonvanishing_on_closed_ball_of_frequently : ∀ w m, ∀ μ ∈ ima_100 p, |(a w m μ : ℝ) - a' w m μ| ≤ δ ∧ |(c w m μ : ℝ) - c' w m μ| ≤ δ)
    (m : ℕ) {μ : ℝ} (hμ : μ ∈ ima_100 p) :
    |(combine_point_weights N a c m μ : ℝ) - combine_point_weights N a' c' m μ| ≤ 2 * N.card * δ ∧
      |(aggregate_projective_profiles N a c m μ : ℝ) - aggregate_projective_profiles N a' c' m μ| ≤ 2 * N.card * δ := by
  set S := ∑ v ∈ N, (a v m μ + c v m μ) with h_loc_17124
  set S' := ∑ v ∈ N, (a' v m μ + c' v m μ) with h_arg_2607
  have hS : |(S : ℝ) - S'| ≤ N.card * (2 * δ) := by
    rw [h_loc_17124, h_arg_2607]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ v ∈ N, |((a v m μ : ℝ) + c v m μ) - (a' v m μ + c' v m μ)| ≤ ∑ _v ∈ N, 2 * δ := by
          refine Finset.sum_le_sum fun v _ => ?_
          have h1 := (nonvanishing_on_closed_ball_of_frequently v m μ hμ).1
          have h2 := (nonvanishing_on_closed_ball_of_frequently v m μ hμ).2
          calc _ = |((a v m μ : ℝ) - a' v m μ) + ((c v m μ : ℝ) - c' v m μ)| := by ring_nf
            _ ≤ _ := (abs_add_le _ _).trans (by linarith)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hg : |(projective_family_weight N (a - c) m μ : ℝ) - projective_family_weight N (a' - c') m μ| ≤ N.card * (2 * δ) := by
    refine (projective_family_weight_difference_le (a - c) (a' - c') m μ).trans ?_
    calc ∑ v ∈ N, |(((a - c) v m μ : ℝ≥0) : ℝ) - ((a' - c') v m μ : ℝ≥0)| ≤ ∑ _v ∈ N, 2 * δ := by
          refine Finset.sum_le_sum fun v _ => ?_
          simp only [Pi.sub_apply]
          rw [NNReal.coe_sub (hac v m μ hμ).1, NNReal.coe_sub (h_le_8098 v m μ hμ).1]
          have h1 := (nonvanishing_on_closed_ball_of_frequently v m μ hμ).1
          have h2 := (nonvanishing_on_closed_ball_of_frequently v m μ hμ).2
          calc _ = |((a v m μ : ℝ) - a' v m μ) - ((c v m μ : ℝ) - c' v m μ)| := by ring_nf
            _ ≤ _ := (abs_sub _ _).trans (by linarith)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  simp only [combine_point_weights, aggregate_projective_profiles, com_125.mat_100, Set.indicator_of_mem hμ]
  rw [← h_loc_17124, ← h_arg_2607]
  set g := projective_family_weight N (a - c) m μ
  set g' := projective_family_weight N (a' - c') m μ
  constructor
  · rw [NNReal.coe_div, NNReal.coe_div, NNReal.coe_add, NNReal.coe_add]
    rw [show ((S : ℝ) + g) / ((2 : ℝ≥0) : ℝ) - ((S' : ℝ) + g') / ((2 : ℝ≥0) : ℝ) =
      (((S : ℝ) - S') + ((g : ℝ) - g')) / 2 by push_cast; ring]
    rw [abs_div, abs_two]
    have := abs_add_le ((S : ℝ) - S') ((g : ℝ) - g')
    linarith
  · rw [NNReal.coe_div, NNReal.coe_div, NNReal.coe_sub_def, NNReal.coe_sub_def]
    rw [show max ((S : ℝ) - g) 0 / ((2 : ℝ≥0) : ℝ) - max ((S' : ℝ) - g') 0 / ((2 : ℝ≥0) : ℝ) =
      (max ((S : ℝ) - g) 0 - max ((S' : ℝ) - g') 0) / 2 by push_cast; ring]
    rw [abs_div, abs_two]
    have h1 := abs_max_sub_max_le_abs ((S : ℝ) - g) ((S' : ℝ) - g') 0
    have h2 : |((S : ℝ) - g) - ((S' : ℝ) - g')| ≤ |(S : ℝ) - S'| + |(g : ℝ) - g'| := by
      rw [show ((S : ℝ) - g) - ((S' : ℝ) - g') = ((S : ℝ) - S') - ((g : ℝ) - g') by ring]
      exact abs_sub _ _
    linarith

theorem interlaced_family_comparison (hW : pri_102) {a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0}
    (ha : ∀ w, nonnegative_function_family_bound n (a w)) (hc : ∀ w, nonnegative_function_family_bound n (c w))
    (hac : ∀ w m, ∀ μ ∈ ima_100 p, c w m μ ≤ a w m μ ∧ a w (m + 1) μ ≤ c w m μ)
    (ha' : ∀ w, nonnegative_function_family_bound n (a' w)) (hc' : ∀ w, nonnegative_function_family_bound n (c' w))
    (h_le_8098 : ∀ w m, ∀ μ ∈ ima_100 p, c' w m μ ≤ a' w m μ ∧ a' w (m + 1) μ ≤ c' w m μ)
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) {δ : ℝ} (hδ : 0 ≤ δ)
    (nonvanishing_on_closed_ball_of_frequently : ∀ w m, ∀ μ ∈ ima_100 p, |(a w m μ : ℝ) - a' w m μ| ≤ δ ∧ |(c w m μ : ℝ) - c' w m μ| ≤ δ)
    (s : OnePoint (ZMod p)) :
    dist (projective_residue_weight S n (combine_point_weights N a c) (aggregate_projective_profiles N a c) E₁ E₂ s) (projective_residue_weight S n (combine_point_weights N a' c') (aggregate_projective_profiles N a' c') E₁ E₂ s) ≤
      √(2 * n * (rea_101 p).real Set.univ) * (2 * N.card * δ) := by
  have hA := nonnegative_bound_combine (N := N) hW ha hc hac
  have hC := aggregate_profile_bound (N := N) hW ha hc hac
  have hA' := nonnegative_bound_combine (N := N) hW ha' hc' h_le_8098
  have hC' := aggregate_profile_bound (N := N) hW ha' hc' h_le_8098
  rw [show √(2 * n * (rea_101 p).real Set.univ) * (2 * N.card * δ) =
      √(2 * n * (rea_101 p).real Set.univ * (2 * N.card * δ) ^ 2) by
    rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity)]]
  apply Real.le_sqrt_of_sq_le
  rw [residue_distance_sq S hA hC hA' hC' hE s]
  have h1 := subspace_comparison_le hA hA' (by positivity) (fun m μ hμ => (interlacing_profile_estimate hac h_le_8098 nonvanishing_on_closed_ball_of_frequently m hμ).1)
  have h2 := subspace_comparison_le hC hC' (by positivity) (fun m μ hμ => (interlacing_profile_estimate hac h_le_8098 nonvanishing_on_closed_ball_of_frequently m hμ).2)
  nlinarith

end com_125.PrimeIntegrability_2

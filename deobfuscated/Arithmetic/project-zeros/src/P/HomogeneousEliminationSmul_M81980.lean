module
public import P.RationalMatrixAlgebraConditions_M09698
public import P.ExistsBoundedProjectiveScaling_M83858
public import P.LocalExponentSumSubCorrection_M52190
public import P.ExistsCommonModulusApproximation_M56361
public import P.ExistsCommonSmallRangeBound_M69499
public import P.ExistsCommonModulusApproximation_M15499
public import P.FiberEstimateOfInjection_M52213
public import P.EquivariantProjectionInjective_M54325
public import P.UniformDomainMapEstimate_M21736
public import P.EventualPrimePowerResidueBound_M12974
public import P.ScaleYNonneg_M11952
public import P.LogarithmicExpressionLe_M90063
public import P.HeightBoundOfDegreewiseEstimate_M71475

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section


namespace ExtendedRiemannHypothesis_1.Filter.place_above_prime_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {K : Type} [Field K] {W : NormalizedMeasureAction K} {Γ : Type} [Fintype Γ]

theorem valuation_matrix_eq_top {X : characteristic_locus → Γ} {B : FilteredNilpotentGenerators} (hB : B.Is X) : witt_lift_matrix_condition W X = B.top W := by
  unfold witt_lift_matrix_condition FilteredNilpotentGenerators.top
  rw [show Setoid.ker X = B.exists_complex_lattice_realization from hB]

theorem smul_top_add_opposite (B : FilteredNilpotentGenerators) (θ : ℝ≥0) : θ • B.top W ⊞₂ θ • B.exi_106 W = 0 := by
  rw [← smul_metric_cone_box, binary_sum_comm, PrimeIndexedMeasures.boundary_add_top_eq_zero, MetricCone.smul_zero_1]

theorem homogeneous_elimination_smul_2 {n n' z : W.M.F} (h : MetricCone.HomogeneousEliminationData n n' z) (θ : ℝ≥0) : MetricCone.HomogeneousEliminationData (θ • n) (θ • n') z := by
  unfold MetricCone.HomogeneousEliminationData at *
  rw [matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, ← mul_add, h, mul_zero]

theorem homogeneous_elimination_smul_1 {n n' z : W.M.F} (h : MetricCone.HomogeneousEliminationData n n' z) (a : ℝ≥0) : HomogeneousEliminationData n n' (a • z) := by
  unfold MetricCone.HomogeneousEliminationData at *
  rw [bilinear_form_smul_left, bilinear_form_smul_left, ← mul_add, h, mul_zero]

theorem denominator_growth_of_bound {m : ℕ} {K K' : ℝ} {Q : Fin (m + 1) → ℕ} (h : denominator_growth_condition K Q) (hK' : 0 ≤ K') (hK : K' ≤ K) :
    denominator_growth_condition K' Q := by
  intro i
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (h i)
  exact mul_le_mul_of_nonneg_left hK (by positivity)

variable [W.IsDense]

theorem add_smul_opposite_cancel {X : characteristic_locus → Γ} {B : FilteredNilpotentGenerators} (hB : B.Is X) {y : W.M.F} (hy : bou_100 X y) (θ : ℝ≥0) :
    (y ⊞₂ θ • B.exi_106 W) ⊞₂ θ • witt_lift_matrix_condition W X = y := by
  have h_mem_1067 : B.power_series_evaluation_condition y := bou_100.on hy (show B.exists_complex_lattice_realization ≤ Setoid.ker X from le_of_eq (show Setoid.ker X = B.exists_complex_lattice_realization from hB).symm)
  have h0 : θ • B.top W ⊞₂ θ • B.exi_106 W = 0 := smul_top_add_opposite B θ
  have hy' : MetricCone.HomogeneousEliminationData (θ • B.top W) (θ • B.exi_106 W) y := homogeneous_elimination_smul_2 (PrimeIndexedMeasures.elimination_of_disjoint h_mem_1067) θ
  have hn : MetricCone.HomogeneousEliminationData (θ • B.top W) (θ • B.exi_106 W) (θ • B.exi_106 W) :=
    homogeneous_elimination_smul_1 (homogeneous_elimination_smul_2 (PrimeIndexedMeasures.elimination_of_disjoint (FilteredNilpotentGenerators.power_series_evaluation_conditions (W := W) B).2) θ) θ
  rw [valuation_matrix_eq_top hB, MetricCone.HomogeneousEliminationData.indep_pair_reassoc h0 hy' hn, ← smul_metric_cone_box, PrimeIndexedMeasures.boundary_add_top_eq_zero, MetricCone.smul_zero_1, MetricCone.box_zero_eq_top]

theorem bounded_filtration_map_pairing {X : characteristic_locus → Γ} {B : FilteredNilpotentGenerators} (hB : B.Is X) {y : W.M.F} (hy : bou_100 X y) (θ : ℝ≥0) :
    dist y (filtration_level_condition_bounded_filtration_map X (y ⊞₂ θ • B.exi_106 W) ⊞₂ θ • witt_lift_matrix_condition W X) ≤
      dist (y ⊞₂ θ • B.exi_106 W) (filtration_level_condition_bounded_filtration_map X (y ⊞₂ θ • B.exi_106 W)) := by
  calc dist y (filtration_level_condition_bounded_filtration_map X (y ⊞₂ θ • B.exi_106 W) ⊞₂ θ • witt_lift_matrix_condition W X)
      = dist ((y ⊞₂ θ • B.exi_106 W) ⊞₂ θ • witt_lift_matrix_condition W X) (filtration_level_condition_bounded_filtration_map X (y ⊞₂ θ • B.exi_106 W) ⊞₂ θ • witt_lift_matrix_condition W X) := by
        rw [add_smul_opposite_cancel hB hy θ]
    _ ≤ dist (y ⊞₂ θ • B.exi_106 W) (filtration_level_condition_bounded_filtration_map X (y ⊞₂ θ • B.exi_106 W)) + dist (θ • witt_lift_matrix_condition W X) (θ • witt_lift_matrix_condition W X) :=
        dist_translate_scaled_sum _ _ _ _
    _ = _ := by rw [dist_self, add_zero]

theorem pairing_le_height_dist {X : characteristic_locus → Γ} (hX : siegel_uniformization_1 X) {B : FilteredNilpotentGenerators} (hB : B.Is X) (y : W.M.F) (θ : ℝ≥0) :
    matrix_family_bilinear_form (filtration_level_condition_bounded_filtration_map X (y ⊞₂ θ • B.exi_106 W)) (witt_lift_matrix_condition W X) ≤
      -matrix_family_bilinear_form y (B.exi_106 W) - θ * H X +
        Real.sqrt (H X) * dist (y ⊞₂ θ • B.exi_106 W) (filtration_level_condition_bounded_filtration_map X (y ⊞₂ θ • B.exi_106 W)) := by
  set u := y ⊞₂ θ • B.exi_106 W with hu
  have hF : witt_lift_matrix_condition W X = B.top W := valuation_matrix_eq_top hB
  have h_loc_12245 : isi_100 (witt_lift_matrix_condition W X) = Real.sqrt (H X) := by
    rw [← local_value_sq_eq (W := W) hX.1, Real.sqrt_sq (matrix_norm_nonneg _)]
  have e0 : B.top W ⊞₂ B.exi_106 W = 0 := by rw [binary_sum_comm]; exact PrimeIndexedMeasures.boundary_add_top_eq_zero B
  have h1 : matrix_family_bilinear_form u (witt_lift_matrix_condition W X) + matrix_family_bilinear_form u (B.exi_106 W) ≤ 0 := by
    have := pairing_box_add_of_opposite u (B.top W) (B.exi_106 W)
    rw [e0, bilinear_form_zero_right, ← hF] at this
    exact this
  have p1 := PrimeIndexedMeasures.elimination_of_disjoint (FilteredNilpotentGenerators.power_series_evaluation_conditions (W := W) B).2
  have p2 := PrimeIndexedMeasures.elimination_of_disjoint (FilteredNilpotentGenerators.power_series_evaluation_conditions (W := W) B).1
  unfold MetricCone.HomogeneousEliminationData at p1 p2
  have d : matrix_family_bilinear_form (B.top W) (B.top W) = H X := by rw [pairing_self_eq_norm_sq, ← hF, local_value_sq_eq hX.1]
  have c : matrix_family_bilinear_form (B.exi_106 W) (B.top W) = matrix_family_bilinear_form (B.top W) (B.exi_106 W) := matrix_family_pairing_comm _ _
  have hnn : matrix_family_bilinear_form (B.exi_106 W) (B.exi_106 W) = H X := by linarith
  have h2 : matrix_family_bilinear_form (B.exi_106 W) y + θ * H X ≤ matrix_family_bilinear_form (B.exi_106 W) u := by
    have := pairing_box_add_of_opposite (B.exi_106 W) y (θ • B.exi_106 W)
    rw [matrix_family_bilinear_form_smul_right, hnn] at this
    exact this
  have h3 : matrix_family_bilinear_form (witt_lift_matrix_condition W X) (filtration_level_condition_bounded_filtration_map X u) - matrix_family_bilinear_form (witt_lift_matrix_condition W X) u ≤ isi_100 (witt_lift_matrix_condition W X) * dist (filtration_level_condition_bounded_filtration_map X u) u := pairing_sub_le_dist_mul_norm _ _ _
  rw [matrix_family_pairing_comm (witt_lift_matrix_condition W X) (filtration_level_condition_bounded_filtration_map X u), matrix_family_pairing_comm (witt_lift_matrix_condition W X) u, h_loc_12245, dist_comm] at h3
  rw [matrix_family_pairing_comm (B.exi_106 W) y, matrix_family_pairing_comm (B.exi_106 W) u] at h2
  linarith

end ExtendedRiemannHypothesis_1.Filter.place_above_prime_condition

namespace ExtendedRiemannHypothesis_1.Filter

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

theorem common_modulus_approximation_bound (hH : galois_field_measure_condition) (hR : galois_number_field_condition_4) : ∃ C c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset),
    RationalMatrixAlgebraConditions c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ),
      CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter →
    ∀ E : Finset (Fin κ → Fin (m + 1) → ℤ),
      (∑ v, exists_bounded_projective_scaling v * ∑ i : Fin m,
          Ari_102.complex_function_condition_2.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) =>
            fun (k : Fin κ) (l : Fin ((i : ℕ) + 1)) =>
              bilinear_map_mem_of_compatible v (lift_residue_array (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ i.2.le) l)) ≤
        m * Ari_102.complex_function_condition_2.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) => ω) +
          κ * (rational_matrix_point_condition m : ℝ) * recursive_weight_bound + m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4)) →
    (∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ Real.exp (Θ ^ 2)) →
      Function.Injective (domain_weight_vector (normalized_weight_forms E) N) →
    ∀ valuation_range : ℝ, (∀ x α, |(domain_weight_vector (normalized_weight_forms E) N x α : ℝ)| ≤ valuation_range) → Real.log valuation_range ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
      FiniteIndexData.SquareCornerBounds (SurjectiveParabolicLieEndomorphism (w := w) (normalized_weight_forms E) N ϖ R)
          (FiniteIndexData.square_corner_bounds_map ((5 * m : ℕ) : ℝ≥0) id (lattice_span_locus_mono (normalized_weight_forms E) N ϖ R)) (prime_power_residue_family_condition.neg_mul_error_bound sc 6) ∧
        ∀ X : characteristic_locus → EquivariantDomainMap (normalized_weight_forms E) N, siegel_uniformization_1 X →
          matrix_family_bilinear_form ((lattice_span_locus_mono (w := w) (normalized_weight_forms E) N ϖ R).Y X) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) ≤
            5 * κ * (rational_matrix_point_condition m : ℝ) * recursive_weight_bound + 15 * m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4) +
              prime_power_residue_family_condition.neg_mul_error_bound sc 6 := by
  obtain ⟨finite_size_condition_1, coordinate_transform, hB⟩ := exists_modulus_approximation_constants hH
  obtain ⟨CP, coordinate_field_const, hP⟩ := exists_common_modulus_approximation_3 hH hR
  obtain ⟨h_arg_621, pre_100, hI⟩ := exists_common_modulus_approximation_2 hH (coordinate_transform + coordinate_field_const)
  obtain ⟨complex_matrix_function_condition, scaled_observable_family, hM⟩ := logarithmic_expression_le
  obtain ⟨c₀, hc₀⟩ := NonnegativeMeasureBounds_1.eventual_prime_power_residue_bound CP
  refine ⟨finite_size_condition_1 + CP + h_arg_621 + complex_matrix_function_condition, coordinate_transform + coordinate_field_const + pre_100 + scaled_observable_family + c₀ + 1, ?_⟩
  intro w sc g hE ε Θ r κ m N hN ϖ i₀ kl linear_approximation_filter hS E hreg h_loc_3752 hinj valuation_range h_loc_7091 h_loc_15062 R hR1 h_le_389
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith [hS.hundred_le_theta]
  have h_loc_7275 : ∀ C' : ℕ, C' ≤ finite_size_condition_1 + CP + h_arg_621 + complex_matrix_function_condition → (ϖ : ℝ) * Θ ^ C' ≤ R :=
    fun C' h => le_trans (weight_mul_pow_mono ϖ h_le_5806 h) hR1
  set h_loc_22878 : ℝ := max valuation_range 1 with h_arg_4306
  have h_loc_16804 : ∀ x α, |(domain_weight_vector (normalized_weight_forms E) N x α : ℝ)| ≤ h_loc_22878 := fun x α => le_trans (h_loc_7091 x α) (le_max_left _ _)
  have h_le_4994 : Real.log h_loc_22878 ≤ Θ ^ 2 := by
    rcases le_total valuation_range 1 with h | h
    · rw [h_arg_4306, max_eq_right h, Real.log_one]; positivity
    · rw [h_arg_4306, max_eq_left h]; exact h_loc_15062
  have h_le_7313 : 1 ≤ h_loc_22878 := le_max_right _ _
  obtain ⟨sc', g', k, hle_121, hω, hT, hG, -, -, hn', hβ', h_le_5400, h_le_3087, analytic_bound_of_normalizer_reduction, h_loc_10926, h_loc_23798, h_loc_23163, h_loc_21077, h_loc_18428, ⟨J⟩⟩ :=
    hI w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl linear_approximation_filter (hS.mono (by omega) (by omega)) h_loc_22878 h_le_7313 h_le_4994
  have pol_110 : (1 : ℝ) ≤ sc'.T := by linarith [sc'.hundred_le_thirtieth_power]
  have hTs : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have h_le_1699 : 1 ≤ g'.β := le_trans (one_le_pow₀ pol_110) hle_121.log_terms_le_fractional_powers.2.2.2.1
  have h_mem_2083 : 1 ≤ g'.β * sc'.T := one_le_mul_of_one_le_of_one_le h_le_1699 pol_110
  have ten_101 : ∀ a : ℕ, a ≤ coordinate_transform + coordinate_field_const → (g'.β * sc'.T) ^ a ≤ (g'.β * sc'.T) ^ (coordinate_transform + coordinate_field_const) :=
    fun a h => pow_le_pow_right₀ h_mem_2083 h
  have h_loc_2654 : ∀ a : ℕ, a ≤ coordinate_transform + coordinate_field_const → denominator_growth_condition ((g'.β * sc'.T) ^ a) (fun i => 2 ^ k i) :=
    fun a h => place_above_prime_condition.denominator_growth_of_bound h_loc_10926 (by positivity) (ten_101 a h)
  have h_loc_11257 : ∀ a : ℕ, a ≤ coordinate_transform + coordinate_field_const → ∀ i, h_loc_22878 * (g'.β * sc'.T) ^ a ≤ (2 : ℝ) ^ k i :=
    fun a h i => le_trans (mul_le_mul_of_nonneg_left (ten_101 a h) (by positivity)) (h_loc_23798 i)
  have h_le_6951 : ∀ i, sc'.Y ^ sc'.n * (g'.β * sc'.T) ^ (coordinate_field_const * (sc'.n + 1)) ≤ (2 : ℝ) ^ k i := fun i =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_mem_2083 (Nat.mul_le_mul_right _ (by omega)))
      (pow_nonneg sc'.scale_y_nonneg_1 _)) (h_loc_23163 i)
  have hbelow := hB w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl linear_approximation_filter (hS.mono (by omega) (by omega))
    (normalized_weight_forms E) hinj h_loc_22878 h_loc_16804 h_le_4994 R (h_loc_7275 finite_size_condition_1 (by omega)) h_le_389 sc' g' (hle_121.mono (by omega)) hω hT hG hβ'
    h_le_5400 h_le_3087 k (h_loc_2654 coordinate_transform (by omega)) h_loc_21077 (h_loc_11257 coordinate_transform (by omega)) analytic_bound_of_normalizer_reduction J
  have h_loc_4946 := hP w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl linear_approximation_filter (hS.mono (by omega) (by omega))
    (normalized_weight_forms E) hinj h_loc_22878 h_loc_16804 h_le_4994 R (h_loc_7275 CP (by omega)) h_le_389 sc' g' hn' (hle_121.mono (by omega)) hω hT hG hβ'
    h_le_5400 h_le_3087 k (h_loc_2654 coordinate_field_const (by omega)) h_loc_21077 (h_loc_11257 coordinate_field_const (by omega)) analytic_bound_of_normalizer_reduction h_le_6951 h_loc_18428 J _ hbelow
  have h_loc_3341 : 2 * h_loc_22878 < (2 : ℝ) ^ sc'.n := by
    have h_le_6587 : (1 : ℝ) ≤ sc.T ^ 20 := one_le_pow₀ hTs
    have : 2 * h_loc_22878 < 4 * h_loc_22878 * sc.T ^ 20 := by nlinarith
    exact lt_of_lt_of_le this hn'
  have hι := UniformResidueMeasure.equivariant_projection_injective (n := sc'.n) hinj h_loc_16804 h_loc_3341
  have hlo_101 : prime_power_residue_family_condition.neg_mul_error_bound sc' 5 = prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; rw [hT]
  obtain ⟨h_loc_79, h_loc_2128⟩ := hc₀ _ (by omega) sc Θ hS.hundred_le_theta hS.theta_pow_le_scale
  have hθ : ((5 * m : ℕ) : ℝ≥0) = 5 * (m : ℝ≥0) := by push_cast; ring
  have key : ∀ X : characteristic_locus → EquivariantDomainMap (normalized_weight_forms E) N, siegel_uniformization_1 X → ∃ B : FilteredNilpotentGenerators, B.Is X ∧
      (lattice_span_locus_mono (w := w) (normalized_weight_forms E) N ϖ R).Y X =
        filtration_level_condition_bounded_filtration_map X ((SurjectiveParabolicLieEndomorphism (w := w) (normalized_weight_forms E) N ϖ R).Y X ⊞₂ (5 * m : ℝ≥0) • B.exi_106 w.A.toNormalizedMeasureAction) ∧
      dist ((SurjectiveParabolicLieEndomorphism (w := w) (normalized_weight_forms E) N ϖ R).Y X ⊞₂ (5 * m : ℝ≥0) • B.exi_106 w.A.toNormalizedMeasureAction)
        (filtration_level_condition_bounded_filtration_map X ((SurjectiveParabolicLieEndomorphism (w := w) (normalized_weight_forms E) N ϖ R).Y X ⊞₂ (5 * m : ℝ≥0) • B.exi_106 w.A.toNormalizedMeasureAction)) ≤
        4 * (20 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 + Θ ^ CP * sc.T ^ (-(1 / 81 : ℝ))) := by
    intro X hX
    obtain ⟨B, hBX, hd⟩ := FiniteSetMeasure_7.embedded_family_estimate (w := w) hι h_loc_4946 X hX
    rw [hlo_101] at hd
    exact ⟨B, hBX, signed_indicator_eq_and_abs hBX ((SurjectiveParabolicLieEndomorphism (w := w) (normalized_weight_forms E) N ϖ R).fix X hX) _, hd⟩
  refine ⟨fun X hX => ?_, fun X hX => ?_⟩
  · obtain ⟨B, hBX, h_loc_11894, hd⟩ := key X hX
    show dist ((SurjectiveParabolicLieEndomorphism (w := w) (normalized_weight_forms E) N ϖ R).Y X)
      ((lattice_span_locus_mono (w := w) (normalized_weight_forms E) N ϖ R).Y X ⊞₂ ((5 * m : ℕ) : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6
    rw [hθ, h_loc_11894]
    exact le_trans (place_above_prime_condition.bounded_filtration_map_pairing hBX ((SurjectiveParabolicLieEndomorphism (w := w) (normalized_weight_forms E) N ϖ R).fix X hX) _)
      (hd.trans h_loc_79)
  · obtain ⟨B, hBX, h_loc_11894, hd⟩ := key X hX
    rw [h_loc_11894]
    have h1 := place_above_prime_condition.pairing_le_height_dist hX hBX ((SurjectiveParabolicLieEndomorphism (w := w) (normalized_weight_forms E) N ϖ R).Y X) (5 * m : ℝ≥0)
    have h2 := hM w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl linear_approximation_filter (hS.mono (by omega) (by omega)) E hreg h_loc_3752
      R (h_loc_7275 complex_matrix_function_condition (by omega)) h_le_389 X hX B hBX
    have h_ne_zero_173 : 0 ≤ H X := entropy_nonneg X
    have h_cont_93 : H X ≤ κ * (m + 1) * Real.log (3 * h_loc_22878) := FiniteSetMeasure_2.uniform_domain_map_estimate hinj h_le_7313 h_loc_16804 X hX
    have h_le_2791 : Real.log (3 * h_loc_22878) ≤ Θ ^ 2 + 2 := by
      rw [Real.log_mul (by norm_num) (by linarith)]
      have : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    have hκ : (κ : ℝ) ≤ Θ := hS.kappa_le_theta
    have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.index_le_radius) hS.r_le
    have hΘ : (100 : ℝ) ≤ Θ := hS.hundred_le_theta
    have h_le_4945 : 0 ≤ Real.log (3 * h_loc_22878) := Real.log_nonneg (by linarith)
    have h_loc_12807 : H X ≤ (2 * Θ ^ 2) ^ 2 := by
      have e1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
        mul_le_mul hκ (by linarith) (by positivity) (by positivity)
      have e2 : (κ : ℝ) * (m + 1) * Real.log (3 * h_loc_22878) ≤ Θ * (Θ + 1) * (Θ ^ 2 + 2) :=
        mul_le_mul e1 h_le_2791 h_le_4945 (by positivity)
      nlinarith
    have hsq : Real.sqrt (H X) ≤ 2 * Θ ^ 2 := by
      rw [show 2 * Θ ^ 2 = Real.sqrt ((2 * Θ ^ 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      exact Real.sqrt_le_sqrt h_loc_12807
    have h3 := h_loc_2128 (Real.sqrt (H X)) (Real.sqrt_nonneg _) hsq
    have h4 := mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg (H X))
    push_cast at h1
    linarith

end ExtendedRiemannHypothesis_1.Filter

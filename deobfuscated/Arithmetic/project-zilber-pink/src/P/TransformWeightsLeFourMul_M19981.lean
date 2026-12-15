module
public import P.ThetaResidueMeasureData_M54921
public import P.TransformWeightsLeFourMul_M85312
public import P.PrimeMeasureFiniteSetBound_M01968
public import P.MatrixSplittingShear_M71721
public import P.BoundedProfileEstimate_M53961
public import P.NonnegativeFamilyBoundMono_M11071
public import P.ExistsCommonExceptionalInteger_M61145
public import P.FiltrationLevelConditionBoundedFiltrat_M52114
public import P.BoundedParameterSetOfLoc_M68071
public import P.ExistsUniformTraceBound_M17797
public import P.DistLeOfRareResidueError_M07926
public import P.PairingSingletonEqIntegral_M94734
public import P.PolynomialExpressionBoundMapOfMonomial_M47207
public import P.EstimateAddLimitLeTranslate_M77331
public import P.IntegralityInvariantUnderModification_M41177

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Field.Quantitative_1.GeneralPosition_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform com_125.Cone com_125.PrimeMeasureWeights com_125.PrimeIntegrals_1

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} {OrthogonalMatrixSplitting : DerivationEmbeddingInvariance D} {n : ℕ}
  {h_arg_9710 h_arg_7136 : characteristic_locus → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset prime_measure_index}
  {G : Subgroup residue_coordinate_space} [Fintype G] {N' : Finset (ZMod p)} {Λ Θ J : Type} [Fintype Θ] [Fintype J]
  {ν : Θ → Λ} {a a' : J → Λ} {sl : Λ → ℤ} {Lv : Λ → characteristic_locus → ℤ} {ε₁ δ' δ M η h_loc_230 ζ ρ : ℝ}

namespace PrimeDensity_1

theorem expectation_le {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (B : ℝ) (h : ∀ i, f i ≤ B) :
    𝔼 i, f i ≤ B := by
  rw [Finset.expect_eq_sum_div_card, div_le_iff₀ (by exact_mod_cast Finset.univ_nonempty.card_pos)]
  calc ∑ i, f i ≤ ∑ _i : ι, B := Finset.sum_le_sum fun i _ => h i
    _ = B * (Finset.univ : Finset ι).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem abs_expect_le_1 {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (B : ℝ) (h : ∀ i, |f i| ≤ B) :
    |𝔼 i, f i| ≤ B := by
  refine abs_le.2 ⟨?_, expectation_le f B fun i => (abs_le.1 (h i)).2⟩
  have := expectation_le (fun i => -f i) B fun i => by have := (abs_le.1 (h i)).1; linarith
  rw [Finset.expect_neg_distrib] at this
  linarith

theorem abs_weight_pairing_le (s : OnePoint (padic_matrix_set_transform p)) (z : W.M.F) (w : scalar_extension_condition_1 p W.M) : |TranscendentalParameter.estimate_of_single_depth_weight s z w| ≤ isi_100 z * isi_100 w := by
  have a := TranscendentalParameter.weight_sub_le_dist_mul_sqrt w s z 0
  have b := TranscendentalParameter.weight_sub_le_dist_mul_sqrt w s 0 z
  have hz : dist z (0 : W.M.F) = isi_100 z := by
    rw [dist_comm]; simpa using dist_add_right_1 (0 : W.M.F) z
  rw [TranscendentalParameter.estimate_zero, sub_zero, hz] at a
  rw [TranscendentalParameter.estimate_zero, zero_sub, dist_comm, hz] at b
  exact abs_le.2 ⟨by linarith, a⟩

variable (F : ThetaResidueMeasureData OrthogonalMatrixSplitting n h_arg_9710 h_arg_7136 t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η h_loc_230 ζ ρ)
include F

theorem omega_family_bound : nonnegative_function_family_bound n om :=
  com_125.Cone.PrimeMeasures.nonnegative_family_bound_mono F.hyps.concatenate_intervals (by
    have h1 := F.hyps.measure_eq_of_bound
    have h2 : 0 < 1 / (2 * e) := by have := F.hyps.ramification_index_pos; positivity
    exact_mod_cast (show (i₀ : ℝ) ≤ n by linarith))

theorem projective_residue_weight_bound {b c : ℕ → ℝ → ℝ≥0} (hb : nonnegative_function_family_bound n b) (hc : nonnegative_function_family_bound n c)
    (h_loc_15306 : ∀ i μ, (b i μ : ℝ) ≤ 4 * M) (hlo_110 : ∀ i μ, (c i μ : ℝ) ≤ 4 * M) (s : OnePoint (ZMod p)) :
    isi_100 (projective_residue_weight OrthogonalMatrixSplitting n b c h_arg_9710 h_arg_7136 s) ≤ 6 * M ^ 2 :=
  bounded_profile_estimate OrthogonalMatrixSplitting F.hw F.hM F.hn F.hnp hb hc h_loc_15306 hlo_110 (uniformization_projective_transform F.eventually_norm_sub_fderiv_le_second_variable s).1

theorem transform_weights_le_four_mul (i : ℕ) (μ : ℝ) :
    (pS t lam e om n i μ : ℝ) ≤ 4 * M ∧ (rescaled_profile t lam e om n i μ : ℝ) ≤ 4 * M ∧
      (rescaled_weights t lam e om n i μ : ℝ) ≤ 4 * M ∧ (transform_weight t lam e om n i μ : ℝ) ≤ 4 * M := by
  have h := scale_parameters_le F.hyps i μ
  have h1 := F.hSM; have h2 := F.hn; have h3 := F.hM
  exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2.1], by linarith [h.2.2.2.1]⟩

theorem theta_pair_norm_le : isi_100 (theta_pair_observable OrthogonalMatrixSplitting n om h_arg_9710 h_arg_7136) ≤ 6 * M ^ 2 := by
  have hb : ∀ i μ, (om i μ : ℝ) ≤ 4 * M := fun i μ => by
    have := F.hyps.valuation_bound_of_four_term_relation i μ; linarith [F.hSM, F.hM]
  exact bounded_profile_estimate OrthogonalMatrixSplitting F.hw F.hM F.hn F.hnp (omega_family_bound F) (omega_family_bound F) hb hb F.eventually_norm_sub_fderiv_le_second_variable

theorem norm_eq_projection_norm : isi_100 (finite_coordinate_element W I₀) = isi_100 (witt_lift_matrix_condition W (fin_110 I₀)) := by
  have h1 := (finite_coordinate_integrable_and_norm_sq (W := W) I₀).2
  have h2 := local_value_sq_eq (W := W) (FiniteMeasureModels.loc_finite_coordinate_projection I₀)
  exact (sq_eq_sq₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _)).1 (h1.trans h2.symm)

theorem scaled_pair_sum_bound_1 (L : characteristic_locus → ℤ) (hL : isi_100 (witt_lift_matrix_condition W L) ≤ M) (g : residue_coordinate_space) :
    isi_100 (t.toNNReal • ((theta_pair_observable OrthogonalMatrixSplitting n om h_arg_9710 h_arg_7136 ⊞₂ witt_lift_matrix_condition W L) ⊞₂
      (1 / 2 + e.toNNReal) • (g • finite_coordinate_element W I₀))) ≤ 8 * t * M ^ 2 := by
  have exc_101 : 0 ≤ t := F.hyps.prime_measure_estimate_pos.le
  rw [gauss_valuation_smul, Real.coe_toNNReal _ exc_101]
  have h1 := Ari_102.PrimeLocalAnalysis.SiegelGeneratorStep.uniformization_weighted_bound (theta_pair_observable OrthogonalMatrixSplitting n om h_arg_9710 h_arg_7136 ⊞₂ witt_lift_matrix_condition W L)
    ((1 / 2 + e.toNNReal) • (g • finite_coordinate_element W I₀))
  have h2 := Ari_102.PrimeLocalAnalysis.SiegelGeneratorStep.uniformization_weighted_bound (theta_pair_observable OrthogonalMatrixSplitting n om h_arg_9710 h_arg_7136) (witt_lift_matrix_condition W L)
  rw [gauss_valuation_smul, IntegrablePrimeWeights.local_integrality_smul, norm_eq_projection_norm F] at h1
  have h3 := theta_pair_norm_le F
  have h5 := F.measure_upper_bound
  have hM := F.hM
  have hθ : ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ) ≤ 3 / 4 := by
    have := F.hyps.linear_count_le_log_cube
    push_cast
    rw [Real.coe_toNNReal']
    have : max e 0 ≤ 1 / 4 := max_le this (by norm_num)
    linarith
  have h_ne_zero_1249 : (0 : ℝ) ≤ ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have hT : 0 ≤ isi_100 (witt_lift_matrix_condition W (fin_110 I₀)) := matrix_norm_nonneg _
  have height_bound_prod : ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ) * isi_100 (witt_lift_matrix_condition W (fin_110 I₀)) ≤ M := by
    nlinarith
  have h_loc_10984 : M ≤ M ^ 2 := by nlinarith
  have : isi_100 ((theta_pair_observable OrthogonalMatrixSplitting n om h_arg_9710 h_arg_7136 ⊞₂ witt_lift_matrix_condition W L) ⊞₂
      (1 / 2 + e.toNNReal) • (g • finite_coordinate_element W I₀)) ≤ 8 * M ^ 2 := by linarith
  nlinarith

theorem theta_parameter_bound_1 : isi_100 F.T.β.η ≤ 7 * M ^ 2 := by
  have hs := F.T.β.residue_dist_le ((0 : ZMod p) : OnePoint (ZMod p))
  have h1 := TranscendentalParameter.integrality_invariant_under_modification_1 F.T.β.η (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p ((0 : ZMod p) : OnePoint (ZMod p)))
  have h2 := Ari_102.PrimeLocalAnalysis.SiegelGeneratorStep.cone_norm_le_add_dist
    (F.T.β.η.exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p ((0 : ZMod p) : OnePoint (ZMod p))))
    (projective_residue_weight OrthogonalMatrixSplitting n (pS t lam e om n) (rescaled_profile t lam e om n) h_arg_9710 h_arg_7136 ((0 : ZMod p) : OnePoint (ZMod p)))
  have hst := auxiliary_family_bounds F.hyps
  have h3 := projective_residue_weight_bound F hst.1 hst.2.1 (fun i μ => (transform_weights_le_four_mul F i μ).1) (fun i μ => (transform_weights_le_four_mul F i μ).2.1)
    ((0 : ZMod p) : OnePoint (ZMod p))
  have hε : ε₁ ≤ 1 := by
    have := F.prime_measure_bound_7; have := F.hδ1; have := F.hη; have := F.parameter_pos_1; linarith
  have hM := F.hM
  have h_loc_10984 : 1 ≤ M ^ 2 := by nlinarith
  rw [h1] at h2
  linarith

theorem transform_residue_weight_bound (s : OnePoint (ZMod p)) :
    isi_100 (t.toNNReal • projective_residue_weight OrthogonalMatrixSplitting n (rescaled_weights t lam e om n) (transform_weight t lam e om n) h_arg_9710 h_arg_7136 s) ≤ 6 * t * M ^ 2 := by
  have exc_101 : 0 ≤ t := F.hyps.prime_measure_estimate_pos.le
  have hst := auxiliary_family_bounds F.hyps
  have h := projective_residue_weight_bound F hst.2.2.1 hst.2.2.2 (fun i μ => (transform_weights_le_four_mul F i μ).2.2.1)
    (fun i μ => (transform_weights_le_four_mul F i μ).2.2.2) s
  rw [gauss_valuation_smul, Real.coe_toNNReal _ exc_101]
  nlinarith

theorem abs_theta_measure_error_le (s : OnePoint (padic_matrix_set_transform p)) (w : scalar_extension_condition_1 p W.M) :
    |theta_measure_bound OrthogonalMatrixSplitting n h_arg_9710 h_arg_7136 t lam e om F.T.β.η s w| ≤ 13 * t * M ^ 2 * isi_100 w := by
  have exc_101 : 0 ≤ t := F.hyps.prime_measure_estimate_pos.le
  unfold theta_measure_bound
  have h1 := abs_weight_pairing_le s (t.toNNReal • projective_residue_weight OrthogonalMatrixSplitting n (rescaled_weights t lam e om n) (transform_weight t lam e om n) h_arg_9710 h_arg_7136
    (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) s)) w
  have h2 := transform_residue_weight_bound F (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) s)
  have h3 := abs_bilinear_form_le_1 F.T.β.η w
  have h4 := theta_parameter_bound_1 F
  have hw := matrix_norm_nonneg w
  have h5 : isi_100 (t.toNNReal • projective_residue_weight OrthogonalMatrixSplitting n (rescaled_weights t lam e om n) (transform_weight t lam e om n) h_arg_9710 h_arg_7136
      (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) s)) * isi_100 w ≤ 6 * t * M ^ 2 * isi_100 w :=
    mul_le_mul_of_nonneg_right h2 hw
  have abv_100 : |t * matrix_family_bilinear_form F.T.β.η w| ≤ 7 * t * M ^ 2 * isi_100 w := by
    rw [abs_mul, abs_of_nonneg exc_101]
    calc t * |matrix_family_bilinear_form F.T.β.η w| ≤ t * (isi_100 F.T.β.η * isi_100 w) := mul_le_mul_of_nonneg_left h3 exc_101
      _ ≤ t * (7 * M ^ 2 * isi_100 w) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hw) exc_101
      _ = 7 * t * M ^ 2 * isi_100 w := by ring
  calc _ ≤ |TranscendentalParameter.estimate_of_single_depth_weight s (t.toNNReal • projective_residue_weight OrthogonalMatrixSplitting n (rescaled_weights t lam e om n) (transform_weight t lam e om n) h_arg_9710 h_arg_7136
        (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) s)) w| + |t * matrix_family_bilinear_form F.T.β.η w| := abs_sub _ _
    _ ≤ 13 * t * M ^ 2 * isi_100 w := by linarith

end PrimeDensity_1

open PrimeDensity_1

theorem theta_residue_bound (F : ThetaResidueMeasureData OrthogonalMatrixSplitting n h_arg_9710 h_arg_7136 t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η h_loc_230 ζ ρ) (θ : Θ × G) : isi_100 (theta_level_weight OrthogonalMatrixSplitting n om h_arg_9710 h_arg_7136 t e I₀ G (Lv ∘ ν) θ) ≤ 8 * t * M ^ 2 := by
  unfold theta_level_weight
  exact scaled_pair_sum_bound_1 F _ (F.lifts.valuation_matrix_bound_2 (ν θ.1)) _

theorem theta_measure_sub_eq (F : ThetaResidueMeasureData OrthogonalMatrixSplitting n h_arg_9710 h_arg_7136 t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η h_loc_230 ζ ρ) (s : OnePoint (padic_matrix_set_transform p)) (w w' : scalar_extension_condition_1 p W.M) :
    theta_measure_bound OrthogonalMatrixSplitting n h_arg_9710 h_arg_7136 t lam e om F.T.β.η s w - theta_measure_bound OrthogonalMatrixSplitting n h_arg_9710 h_arg_7136 t lam e om F.T.β.η s w' ≤
      13 * t * M ^ 2 * dist w w' := by
  unfold theta_measure_bound
  have exc_101 : 0 ≤ t := F.hyps.prime_measure_estimate_pos.le
  have h1 := TranscendentalParameter.depth_weight_lipschitz_bound w w' s (t.toNNReal • projective_residue_weight OrthogonalMatrixSplitting n (rescaled_weights t lam e om n) (transform_weight t lam e om n) h_arg_9710 h_arg_7136
    (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) s))
  have h2 := transform_residue_weight_bound F (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) s)
  have h3 := pairing_sub_le_dist_mul_norm F.T.β.η w' w
  have h4 := theta_parameter_bound_1 F
  have hd : 0 ≤ dist w w' := dist_nonneg
  rw [dist_comm] at h3
  have h5 := mul_le_mul_of_nonneg_right h2 hd
  have abv_100 : t * (isi_100 F.T.β.η * dist w w') ≤ t * (7 * M ^ 2 * dist w w') :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hd) exc_101
  have h7 : t * (matrix_family_bilinear_form F.T.β.η w' - matrix_family_bilinear_form F.T.β.η w) ≤ t * (isi_100 F.T.β.η * dist w w') :=
    mul_le_mul_of_nonneg_left h3 exc_101
  nlinarith

open Classical in
theorem theta_residue_subset_bound (F : ThetaResidueMeasureData OrthogonalMatrixSplitting n h_arg_9710 h_arg_7136 t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η h_loc_230 ζ ρ) (w : scalar_extension_condition_1 p W.M) (hw : isi_100 w ≤ k * (8 * t * M ^ 2)) (A' : Set (OnePoint (padic_matrix_set_transform p)))
    (hA' : A' ⊆ padic_residue_locus p N') :
    (𝔼 θ : Θ × G, if residue_projective_point p (sl ∘ ν) G θ ∈ A' then
        TranscendentalParameter.estimate_of_single_depth_weight (residue_projective_point p (sl ∘ ν) G θ) (theta_level_weight OrthogonalMatrixSplitting n om h_arg_9710 h_arg_7136 t e I₀ G (Lv ∘ ν) θ) w -
          theta_measure_bound OrthogonalMatrixSplitting n h_arg_9710 h_arg_7136 t lam e om F.T.β.η (residue_projective_point p (sl ∘ ν) G θ) w else 0) ≤
      10 ^ 4 * t * lam * M ^ 4 * (δ + ζ) := by
  have exc_101 : 0 ≤ t := F.hyps.prime_measure_estimate_pos.le
  have hM := F.hM
  have hwn := matrix_norm_nonneg w
  haveI := F.lifts.index_nonempty_1
  set f : Λ → ℝ := fun l => if exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p ((((sl l : ℤ) : ZMod p)) : OnePoint (ZMod p)) ∈ A' then
      subgroup_residue_weight I₀ G (((sl l : ℤ) : ZMod p) : OnePoint (ZMod p)) t.toNNReal w (1 / 2 + e.toNNReal)
          (theta_pair_observable OrthogonalMatrixSplitting n om h_arg_9710 h_arg_7136 ⊞₂ witt_lift_matrix_condition W (Lv l)) -
        theta_measure_bound OrthogonalMatrixSplitting n h_arg_9710 h_arg_7136 t lam e om F.T.β.η (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (((sl l : ℤ) : ZMod p) : OnePoint (ZMod p))) w
      else 0 with hf
  have h_loc_21451 : (𝔼 θ : Θ × G, if residue_projective_point p (sl ∘ ν) G θ ∈ A' then
        TranscendentalParameter.estimate_of_single_depth_weight (residue_projective_point p (sl ∘ ν) G θ) (theta_level_weight OrthogonalMatrixSplitting n om h_arg_9710 h_arg_7136 t e I₀ G (Lv ∘ ν) θ) w -
          theta_measure_bound OrthogonalMatrixSplitting n h_arg_9710 h_arg_7136 t lam e om F.T.β.η (residue_projective_point p (sl ∘ ν) G θ) w else 0) =
      𝔼 x : Θ, f (ν x) := by
    rw [← Finset.univ_product_univ, Finset.expect_product]
    refine Finset.expect_congr rfl fun x _ => ?_
    simp only [hf, residue_projective_point, theta_level_weight, subgroup_residue_weight, Function.comp]
    by_cases h : exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p ((((sl (ν x) : ℤ)) : ZMod p) : OnePoint (ZMod p)) ∈ A'
    · simp only [h, ↓reduceIte]
      rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty]
    · simp [h]
  have noe_100 : ∀ l, |f l| ≤ 21 * t * M ^ 2 * isi_100 w := by
    intro l
    simp only [hf]
    split_ifs
    · have h1 : |subgroup_residue_weight I₀ G (((sl l : ℤ) : ZMod p) : OnePoint (ZMod p)) t.toNNReal w (1 / 2 + e.toNNReal)
          (theta_pair_observable OrthogonalMatrixSplitting n om h_arg_9710 h_arg_7136 ⊞₂ witt_lift_matrix_condition W (Lv l))| ≤ 8 * t * M ^ 2 * isi_100 w := by
        unfold subgroup_residue_weight
        refine abs_expect_le_1 _ _ fun g => (abs_weight_pairing_le _ _ _).trans ?_
        exact mul_le_mul_of_nonneg_right (scaled_pair_sum_bound_1 F _ (F.lifts.valuation_matrix_bound_2 l) _) hwn
      have h2 := abs_theta_measure_error_le F (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (((sl l : ℤ) : ZMod p) : OnePoint (ZMod p))) w
      calc _ ≤ _ := abs_sub _ _
        _ ≤ 21 * t * M ^ 2 * isi_100 w := by linarith
    · simp only [abs_zero]; positivity
  have h_loc_11455 := F.lifts.law f _ noe_100
  have hsq : √(h_loc_230 + 2 * η + ε₁) ≤ δ := by
    calc √(h_loc_230 + 2 * η + ε₁) ≤ √(δ ^ 2) := Real.sqrt_le_sqrt F.prime_measure_bound_7
      _ = δ := Real.sqrt_sq F.prime_bound_le
  have h_loc_7251 : ∀ j : J, (f (a j) + f (a' j)) / 2 ≤ t * isi_100 w * (100 * M ^ 2 * δ) := by
    intro j
    have nonvanishing_on_closed_ball_of_frequently : ((((sl (a' j) : ℤ)) : ZMod p) : OnePoint (ZMod p)) =
        ((((sl (a j) : ℤ)) : ZMod p) : OnePoint (ZMod p)) := by
      rw [F.lifts.sta_101 j]
    simp only [hf, nonvanishing_on_closed_ball_of_frequently]
    split_ifs with h
    · obtain ⟨c, hc, hcb, -⟩ := hA' h
      have hvc : (((sl (a j) : ℤ)) : ZMod p) = c := by
        have := (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p).injective hc
        exact_mod_cast this
      have hs : ((((sl (a j) : ℤ)) : ZMod p) : OnePoint (ZMod p)) ∉ projective_residue_set N' := by
        intro hm
        simp only [projective_residue_set, Finset.mem_image] at hm
        obtain ⟨c', hc', he⟩ := hm
        have : c' = (((sl (a j) : ℤ)) : ZMod p) := by exact_mod_cast he
        exact hcb (hvc ▸ this ▸ hc')
      have PadicComplexRealization := (F.lifts.edge j).some
      have hnl := prime_measure_finite_set_bound OrthogonalMatrixSplitting F.hw F.hyps F.eventually_norm_sub_fderiv_le_second_variable F.T F.prime_measure_eq_3 F.hM F.hn F.hnp F.hSM F.ht hs PadicComplexRealization F.hη F.parameter_pos_1
        (by linarith [F.prime_measure_bound_7, F.hδ1]) F.hH le_rfl F.hG w F.measure_upper_bound (F.hpr _)
      rw [matrix_splitting_shear OrthogonalMatrixSplitting F.eventually_norm_sub_fderiv_le_second_variable (omega_family_bound F), matrix_splitting_shear OrthogonalMatrixSplitting F.eventually_norm_sub_fderiv_le_second_variable (omega_family_bound F)] at hnl
      have hb : t * isi_100 w * (100 * M ^ 2 * √(h_loc_230 + 2 * η + ε₁)) ≤ t * isi_100 w * (100 * M ^ 2 * δ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity)
      simp only [theta_measure_bound, ContinuousMeasureTheory_1.inv_fun_apply_projective_lift]
      simp only [theta_pair_observable] at hnl ⊢
      linarith
    · simp only [add_zero, zero_div]
      have := F.prime_bound_le
      positivity
  have hj := expectation_le _ _ h_loc_7251
  have hX : t * isi_100 w ≤ 8 * t * lam * M ^ 2 := by
    rw [F.hyps.log_node_product_eq_sum]
    calc t * isi_100 w ≤ t * (k * (8 * t * M ^ 2)) := mul_le_mul_of_nonneg_left hw exc_101
      _ = 8 * t * (k * t) * M ^ 2 := by ring
  have homogeneous_pred : 0 ≤ lam := by rw [F.hyps.log_node_product_eq_sum]; positivity
  have prime_bound_le := F.prime_bound_le
  have prime_measure_eq_1 := F.prime_measure_eq_1
  have hA : 0 ≤ 100 * M ^ 2 * δ := by positivity
  have hB : 0 ≤ 21 * M ^ 2 * ζ := by positivity
  have h1 : t * isi_100 w * (100 * M ^ 2 * δ) ≤ 8 * t * lam * M ^ 2 * (100 * M ^ 2 * δ) :=
    mul_le_mul_of_nonneg_right hX hA
  have h2 : 21 * t * M ^ 2 * isi_100 w * ζ ≤ 8 * t * lam * M ^ 2 * (21 * M ^ 2 * ζ) := by
    calc 21 * t * M ^ 2 * isi_100 w * ζ = t * isi_100 w * (21 * M ^ 2 * ζ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hX hB
  have h3 : 0 ≤ t * lam * M ^ 4 * δ := by positivity
  have h4 : 0 ≤ t * lam * M ^ 4 * ζ := by positivity
  rw [h_loc_21451]
  nlinarith

end com_125.Field.Quantitative_1.GeneralPosition_1

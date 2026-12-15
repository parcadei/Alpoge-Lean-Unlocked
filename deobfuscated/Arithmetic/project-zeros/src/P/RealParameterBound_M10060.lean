module

public import P.BoundedWeightedFamilyEstimate_M60266
public import P.SeparatedScaleBounds_M23067
import P.CartierImageFamilyBound_M58546
import P.ExistsUniformNodeBound_M84754
import P.LocalizedIndicatorWeightSubEq_M07097
import P.CompactChartDensityGluing_M69642
import P.MatrixActionMemOfMapsLe_M07785
import P.DistNormalizeLeOfZero_M88122
import P.IndependentSumMatrixEstimate_M99878
import P.SmulEqLeftMulMatrix_M44585
import P.MatrixFamilyPairingComm_M10674
import P.TranscendentalSecondCoordinate_M31256
import P.FieldTowerDerivationPropertyOfUniformi_M38292

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.ConeIndexMatrix

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

private theorem exceptional_fiber_height_le_sum {A : DenseRationalPlaceSystem} {k : ℕ} (D : weighted_atlas_transform.Data_1 A.M k) {p : ℚ × ℚ} (hp : p ≠ 0) :
    isi_100 (D.exi_107.exi_113 p) ≤ ∑ v, isi_100 (D.z v) := by
  let D' : weighted_atlas_transform.Data_1 A.M k :=
    { g := D.g, det := D.det, exists_uniform_weight_relation := D.exists_uniform_weight_relation, z := fun _ => 0, R := fun _ => 0,
      int := fun _ => PrimeLocalAnalysis.AverageEstimates.bounded_integral_filtration_zero }
  have h_loc_4634 : D'.arithmetic_compatibility_of_three_comparisons = 0 := by simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, D']
  have hm : paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := PrimeLocalAnalysis.paired_integrals_unit A
  have h_mem_2130 : isi_100 (D'.exi_107.exi_113 p).exists_maximal_ideal_of_valuation ≤ 0 := by
    have h := PrimeMatrixConstructions.size_le_of_bounded_filtration (D'.integral_filtration_at_infty hp)
    rwa [h_loc_4634, Nat.cast_zero] at h
  have h_loc_21451 : (D'.exi_107.exi_113 p).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    rw [D'.projection_weight_eq_sum_1 hp]
    simp [D', Mri_100.projection_eq_zero_of_galois]
  have hsq := Mri_100.centered_norm_sq hm (D'.exi_107.exi_113 p)
  have h0 : isi_100 (D'.exi_107.exi_113 p) = 0 := by
    have hc0 : isi_100 (D'.exi_107.exi_113 p).exists_maximal_ideal_of_valuation = 0 := le_antisymm h_mem_2130 (matrix_norm_nonneg _)
    rw [hc0, h_loc_21451] at hsq
    have h2 : isi_100 (D'.exi_107.exi_113 p) ^ 2 = 0 := by linarith only [hsq]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  have hd := weighted_atlas_transform.dist_eval_le_sum_dist D D' rfl p hp
  calc isi_100 (D.exi_107.exi_113 p) ≤ dist (D.exi_107.exi_113 p) (D'.exi_107.exi_113 p) + isi_100 (D'.exi_107.exi_113 p) := PrimeLocalAnalysis.WeightFiltrationSplitting.size_le_dist_add_size _ _
    _ ≤ ∑ v, dist (D.z v) (D'.z v) := by rw [h0]; linarith only [hd]
    _ = ∑ v, isi_100 (D.z v) := rfl

private theorem scale_bound_smul {w : com_125.FlatUltrafilterModel} {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : filtration_level_condition u (R / t)) : (t • u).prime_weight_bound_of_uniform_estimate (R : ℝ≥0) = t • u := by
  have exc_101 : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  apply Mri_100.ext
  funext a
  rw [Mri_100.truncated_filtration_step, Mri_100.smul_step_bounds (ne_of_gt ht)]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    rw [div_le_iff₀ exc_101, neg_mul, div_mul_cancel₀ _ exc_101.ne']
    linarith
  · rfl
  · symm
    apply h2
    push_cast at c2
    exact div_lt_div_of_pos_right (by linarith) exc_101

private theorem scaled_filtration_bound {w : com_125.FlatUltrafilterModel} {x u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : filtration_level_condition u (R / t)) (hud : dist u x ≤ o) :
    dist (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • x)) (t • x) ≤ 2 * (t * o) + 1 := by
  have hm : paired_integrals_eq_diagonal (w.A.M.Sub Unit) = 1 := paired_integrals_unit w.A
  have hxu : dist (t • x) (t • u) ≤ t * o := by
    rw [Ari_102.MetricCone.dist_smul_smul, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have projection_relations_vanish : dist ((t • x).prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • x)) ≤ 1 := by
    have h1 := Mri_100.dist_discretization_le (δ := 1) (θ := 0) one_pos ((t • x).prime_weight_bound_of_uniform_estimate (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 : dist ((t • x).prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (Mri_100.lipschitz_scaled_projection (R : ℝ≥0)).dist_le_mul (t • x) (t • u)
    rw [scale_bound_smul ht hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have h3 := dist_triangle4 (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • x)) ((t • x).prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) (t • u) (t • x)
  linarith [dist_comm (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • x)) ((t • x).prime_weight_bound_of_uniform_estimate (R : ℝ≥0)), dist_comm (t • u) (t • x)]

private theorem filtration_level_mono_1 {w : com_125.FlatUltrafilterModel} {u : w.A.M.F} {R R' : ℝ} (hu : filtration_level_condition u R) (h : R ≤ R') :
    filtration_level_condition u R' := by
  obtain ⟨h1, h2⟩ := hu
  refine ⟨top_unique ?_, fun a ha => h2 a (lt_of_le_of_lt h ha)⟩
  rw [← h1]
  exact u.anti (by linarith)

private theorem weight_between_three_and_four (v : marked_geometric_fiber) : (3 : ℝ) ≤ bounded_weighted_family_estimate v ∧ (bounded_weighted_family_estimate v : ℝ) ≤ 4 := by
  cases v <;> norm_num [bounded_weighted_family_estimate]

private theorem standard_triple_lattice_point : lattice_point_condition (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := by
  refine ⟨by norm_num, fun v => ?_⟩
  fin_cases v <;> simp

private theorem real_parameter_bound_1 {C₀ ϖ period_series_value DominatesAckermann M L admissible_parameter_pair FieldPredicateClosure h_le_7400 norm_weighted_power_sum_le : ℝ} (hϖ : 1 ≤ ϖ) (hL : 0 ≤ L)
    (h_le_7155 : 0 ≤ norm_weighted_power_sum_le) (h_loc_8440 : admissible_parameter_pair * Real.log (6 * admissible_parameter_pair) = L * ϖ) (h_loc_22266 : h_le_7400 ≤ ϖ * period_series_value + 3 * ϖ * DominatesAckermann)
    (h_loc_10212 : norm_weighted_power_sum_le ≤ 75 * ϖ ^ 2 * M ^ 2)
    (hDF : FieldPredicateClosure ≤ h_le_7400 + C₀ * 3 * Real.log (2 * 2) * norm_weighted_power_sum_le + C₀ * 3 * admissible_parameter_pair * Real.log (2 * 3 * admissible_parameter_pair)) :
    FieldPredicateClosure / (3 * ϖ) ≤ period_series_value / 3 + DominatesAckermann + |C₀| * 225 * (ϖ * M ^ 2) + |C₀| * L := by
  have h_ne_zero_1094 : 0 < ϖ := by linarith
  have analytic_geometry : 0 ≤ |C₀| := abs_nonneg C₀
  have h_le_4077 : Real.log (2 * 2) ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * 2 by norm_num)
    linarith
  have h_le_1323 : 0 ≤ Real.log (2 * 2) := Real.log_nonneg (by norm_num)
  have pol_110 : C₀ * 3 * Real.log (2 * 2) * norm_weighted_power_sum_le ≤ |C₀| * 3 * 3 * (75 * ϖ ^ 2 * M ^ 2) := by
    have h1 : C₀ * (3 * Real.log (2 * 2) * norm_weighted_power_sum_le) ≤ |C₀| * (3 * Real.log (2 * 2) * norm_weighted_power_sum_le) :=
      mul_le_mul_of_nonneg_right (le_abs_self C₀) (by positivity)
    have h2 : 3 * Real.log (2 * 2) * norm_weighted_power_sum_le ≤ 3 * 3 * (75 * ϖ ^ 2 * M ^ 2) := by
      have h3 : Real.log (2 * 2) * norm_weighted_power_sum_le ≤ 3 * (75 * ϖ ^ 2 * M ^ 2) :=
        mul_le_mul h_le_4077 h_loc_10212 h_le_7155 (by norm_num)
      linarith
    have h4 : |C₀| * (3 * Real.log (2 * 2) * norm_weighted_power_sum_le) ≤ |C₀| * (3 * 3 * (75 * ϖ ^ 2 * M ^ 2)) :=
      mul_le_mul_of_nonneg_left h2 analytic_geometry
    linarith
  have h_loc_2959 : Real.log (2 * 3 * admissible_parameter_pair) = Real.log (6 * admissible_parameter_pair) := by norm_num
  have polynomial_relation_iff : C₀ * 3 * admissible_parameter_pair * Real.log (2 * 3 * admissible_parameter_pair) ≤ |C₀| * 3 * (L * ϖ) := by
    rw [h_loc_2959, mul_assoc, h_loc_8440]
    have : 0 ≤ 3 * (L * ϖ) := by positivity
    calc C₀ * 3 * (L * ϖ) = C₀ * (3 * (L * ϖ)) := by ring
      _ ≤ |C₀| * (3 * (L * ϖ)) := mul_le_mul_of_nonneg_right (le_abs_self C₀) this
      _ = |C₀| * 3 * (L * ϖ) := by ring
  rw [div_le_iff₀ (by positivity)]
  linarith

private theorem period_error_estimate {C₀ ϖ h_arg_14763 smul_aeval_mem_of_integral δ period_series_value DominatesAckermann M L Dc : ℝ} (hϖ : 1 ≤ ϖ) (h_loc_19604 : 0 ≤ smul_aeval_mem_of_integral) (hδ : 0 ≤ δ)
    (hsC : 0 ≤ period_series_value) (h_le_1860 : 0 ≤ DominatesAckermann) (hL : 0 ≤ L) (hM : 0 ≤ ϖ * M ^ 2)
    (h_loc_1476 : Dc ≤ period_series_value / 3 + DominatesAckermann + |C₀| * 225 * (ϖ * M ^ 2) + |C₀| * L) :
    3 * (h_arg_14763 + (4 * smul_aeval_mem_of_integral + δ) + 5 / ϖ) + δ ≤ 3 * h_arg_14763 + (700 * |C₀| + 100) * (smul_aeval_mem_of_integral + δ + 1 / ϖ) ∧
    3 * Dc + DominatesAckermann ≤ period_series_value + (700 * |C₀| + 100) * (ϖ * M ^ 2 + L + DominatesAckermann) ∧
    3 * ((4 * smul_aeval_mem_of_integral + δ) + 10 / ϖ) + δ ≤ (700 * |C₀| + 100) * (smul_aeval_mem_of_integral + δ + 1 / ϖ) ∧
    Dc ≤ (700 * |C₀| + 100) * (period_series_value + ϖ * M ^ 2 + L + DominatesAckermann) := by
  have analytic_geometry : 0 ≤ |C₀| := abs_nonneg C₀
  have hu : 0 ≤ 1 / ϖ := by positivity
  have h5 : 5 / ϖ = 5 * (1 / ϖ) := by ring
  have hlo_156 : 10 / ϖ = 10 * (1 / ϖ) := by ring
  have hp1 : 0 ≤ |C₀| * (smul_aeval_mem_of_integral + δ + 1 / ϖ) := by positivity
  have hp2 : 0 ≤ |C₀| * (ϖ * M ^ 2) := mul_nonneg analytic_geometry hM
  have hp3 : 0 ≤ |C₀| * L := mul_nonneg analytic_geometry hL
  have h_le_3848 : 0 ≤ |C₀| * DominatesAckermann := mul_nonneg analytic_geometry h_le_1860
  have five_le_prime_1 : 0 ≤ |C₀| * period_series_value := mul_nonneg analytic_geometry hsC
  rw [h5, hlo_156]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private theorem bounded_family_transform_bound : ∃ C₀ : ℝ, ∀ (w : com_125.FlatUltrafilterModel) (dou_100 : Fin 3 → w.A.M.F) (admissible_parameter_pair : ℕ)
    (hz : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (dou_100 v) admissible_parameter_pair), (∀ v, w.A.type_a_weight_parity_condition (dou_100 v)) → 1 ≤ admissible_parameter_pair →
    w.d.D ((FiniteIndexData.tra_117 zero_one_two_injective dou_100 admissible_parameter_pair hz).exi_107.exi_113 (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ))) ≤
      ∑ v, w.d.D (dou_100 v) + C₀ * 3 * Real.log (2 * 2) * ∑ v, isi_100 (dou_100 v) ^ 2 +
        C₀ * 3 * admissible_parameter_pair * Real.log (2 * 3 * admissible_parameter_pair) := by
  obtain ⟨C₀, hC₀⟩ := ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialDeterminants.exists_uniform_node_bound
  refine ⟨C₀, fun w dou_100 admissible_parameter_pair hz hfin h_le_5079 => ?_⟩
  have h_ne_zero_105 : ∀ v : Fin 3, (FiniteIndexData.tra_117 zero_one_two_injective dou_100 admissible_parameter_pair hz).g v =
      cast_int_matrix ℚ (ExtendedRiemannHypothesis_1.AdicLiftingConditions.gal_200 ((![0, 1, 2] : Fin 3 → ℤ) v)) := fun v => rfl
  have bounded_field_representation_one : ∀ v : Fin 3, (ExtendedRiemannHypothesis_1.AdicLiftingConditions.gal_200 ((![0, 1, 2] : Fin 3 → ℤ) v)).det = 1 := fun v => by
    simp [ExtendedRiemannHypothesis_1.AdicLiftingConditions.gal_200, Matrix.det_fin_two]
  have noe_100 : ∀ v : Fin 3, valued_linear_size (ExtendedRiemannHypothesis_1.AdicLiftingConditions.gal_200 ((![0, 1, 2] : Fin 3 → ℤ) v)) ≤ 2 := by
    intro v
    unfold valued_linear_size
    refine Finset.sup_le fun q _ => ?_
    obtain ⟨i, l⟩ := q
    fin_cases v <;> fin_cases i <;> fin_cases l <;> simp [ExtendedRiemannHypothesis_1.AdicLiftingConditions.gal_200]
  let E : DenseRationalPlaceSystem.IntegralUnimodularTuple w.A 3 := DenseRationalPlaceSystem.IntegralUnimodularTuple.mk (FiniteIndexData.tra_117 zero_one_two_injective dou_100 admissible_parameter_pair hz)
    (fun v => ExtendedRiemannHypothesis_1.AdicLiftingConditions.gal_200 ((![0, 1, 2] : Fin 3 → ℤ) v)) h_ne_zero_105 bounded_field_representation_one hfin 2 noe_100
  have hsone := hC₀ w.A w.d 3 E ![0, 1, 2] 2 admissible_parameter_pair (by norm_num) zero_one_two_injective (by norm_num)
    (fun v => by fin_cases v <;> simp) (fun v => rfl) (fun v => rfl) h_le_5079
  have hoff : (FiniteIndexData.tra_117 zero_one_two_injective dou_100 admissible_parameter_pair hz).uniform_polynomial_criterion ((1 : ℚ), (0 : ℚ)) := by
    refine ⟨by simp, fun v => ?_⟩
    rw [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, h_ne_zero_105]
    fin_cases v <;> simp [ExtendedRiemannHypothesis_1.AdicLiftingConditions.gal_200]
  have h_loc_15704 : (FiniteIndexData.tra_117 zero_one_two_injective dou_100 admissible_parameter_pair hz).exi_107.exi_113 (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ)) = E.exi_113 (1, 0) := by
    rw [show (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ)) = ((1 : ℚ), (0 : ℚ)) by simp]
    exact weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion _ hoff
  rw [h_loc_15704]
  push_cast at hsone
  exact hsone

private theorem cartier_image_triple_bound {w : com_125.FlatUltrafilterModel} {Γ : Type} [Fintype Γ] (ϖ : ℝ≥0) (hϖ : 1 ≤ ϖ) (admissible_parameter_pair : ℕ)
    (y : Fin 3 → Inv_100 w Γ) (X₀ : characteristic_locus → Γ) (h_le_5730 : siegel_uniformization_1 X₀) {R o b : ℝ} (D : Fin 3 → ℝ)
    (hy : ∀ v, cartier_image_condition (y v) R (D v) o) (hR : R ≤ admissible_parameter_pair / ϖ) (hb : ∀ v, isi_100 ((ϖ : ℝ≥0) • (y v).Y X₀) ≤ b) :
    isi_100 ((Inv_100.smul 3 (FiniteIndexData.has_100 zero_one_two_injective (1, 0) ϖ admissible_parameter_pair y)).Y X₀) ≤ 3 * (2 * (ϖ * o) + 1 + b) / ϖ := by
  have h_loc_19816 : (1 : ℝ) ≤ ϖ := by exact_mod_cast hϖ
  have h_ne_zero_1094 : (0 : ℝ) < ϖ := by linarith
  have h_lt_46 : (0 : ℝ≥0) < ϖ := by exact_mod_cast h_ne_zero_1094
  show isi_100 ((3 : ℝ≥0) • FiniteIndexData.siegel_family_value zero_one_two_injective (1, 0) ϖ admissible_parameter_pair y X₀) ≤ _
  unfold FiniteIndexData.siegel_family_value
  rw [gauss_valuation_smul, gauss_valuation_smul]
  have hm : paired_integrals_eq_diagonal (w.A.M.Sub Unit) = 1 := paired_integrals_unit w.A
  have hp : (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ)) ≠ 0 := by simp
  have h_mem_2130 := Mri_100.centered_norm_sq hm ((FiniteIndexData.wei_102 zero_one_two_injective ϖ admissible_parameter_pair y X₀).exi_107.exi_113 (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ)))
  have h_loc_18596 : isi_100 ((FiniteIndexData.wei_102 zero_one_two_injective ϖ admissible_parameter_pair y X₀).exi_107.exi_113 (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ))).exists_maximal_ideal_of_valuation ≤
      isi_100 ((FiniteIndexData.wei_102 zero_one_two_injective ϖ admissible_parameter_pair y X₀).exi_107.exi_113 (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ))) := by
    refine (pow_le_pow_iff_left₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _) two_ne_zero).1 ?_
    nlinarith [sq_nonneg ((FiniteIndexData.wei_102 zero_one_two_injective ϖ admissible_parameter_pair y X₀).exi_107.exi_113 (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ))).mul_volume_ball_le_lintegral_of_circle_average]
  have hG := exceptional_fiber_height_le_sum (FiniteIndexData.wei_102 zero_one_two_injective ϖ admissible_parameter_pair y X₀) hp
  have outside_exceptional_primes : ∀ v, isi_100 ((FiniteIndexData.wei_102 zero_one_two_injective ϖ admissible_parameter_pair y X₀).z v) ≤ 2 * (ϖ * o) + 1 + b := by
    intro v
    show isi_100 (weighted_atlas_transform.filtration_eq_self_of_bounded admissible_parameter_pair ((ϖ : ℝ≥0) • (y v).Y X₀)) ≤ _
    obtain ⟨u, hu, hud⟩ := hy v X₀ h_le_5730
    have hd := scaled_filtration_bound h_lt_46 (filtration_level_mono_1 hu.range hR) hud
    have h1 := PrimeLocalAnalysis.WeightFiltrationSplitting.size_le_dist_add_size (weighted_atlas_transform.filtration_eq_self_of_bounded admissible_parameter_pair ((ϖ : ℝ≥0) • (y v).Y X₀)) ((ϖ : ℝ≥0) • (y v).Y X₀)
    linarith [hb v]
  rw [Fin.sum_univ_three] at hG
  have hsum := add_le_add (add_le_add (outside_exceptional_primes 0) (outside_exceptional_primes 1)) (outside_exceptional_primes 2)
  have key : isi_100 ((FiniteIndexData.wei_102 zero_one_two_injective ϖ admissible_parameter_pair y X₀).exi_107.exi_113 (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ))).exists_maximal_ideal_of_valuation ≤
      3 * (2 * (ϖ * o) + 1 + b) := by linarith
  simp only [Int.cast_one, Int.cast_zero] at key
  push_cast
  rw [le_div_iff₀ h_ne_zero_1094]
  have e : (3 : ℝ) * ((3 * (ϖ : ℝ))⁻¹ *
      isi_100 ((FiniteIndexData.wei_102 zero_one_two_injective ϖ admissible_parameter_pair y X₀).exi_107.exi_113 ((1 : ℚ), (0 : ℚ))).exists_maximal_ideal_of_valuation) * ϖ =
      isi_100 ((FiniteIndexData.wei_102 zero_one_two_injective ϖ admissible_parameter_pair y X₀).exi_107.exi_113 ((1 : ℚ), (0 : ℚ))).exists_maximal_ideal_of_valuation := by
    field_simp
  rw [e]
  exact key

private theorem normalized_error_le {C₀ ϖ ν smul_aeval_mem_of_integral δ : ℝ} (hϖ : 1 ≤ ϖ) (hν : 0 ≤ ν) (h_loc_19604 : 0 ≤ smul_aeval_mem_of_integral)
    (hδ1 : δ ≤ 1) : 3 * (2 * (ϖ * (4 * smul_aeval_mem_of_integral + δ)) + 1 + 4 * ϖ * ν) / ϖ ≤ (700 * |C₀| + 100) * (ν + smul_aeval_mem_of_integral + 1) := by
  have h_ne_zero_1094 : 0 < ϖ := by linarith
  have analytic_geometry : 0 ≤ |C₀| := abs_nonneg C₀
  rw [div_le_iff₀ h_ne_zero_1094]
  have h1 : 0 ≤ |C₀| * (ν + smul_aeval_mem_of_integral + 1) * ϖ := by positivity
  have h2 : ϖ * δ ≤ ϖ := by nlinarith
  nlinarith [mul_nonneg h_ne_zero_1094.le hν, mul_nonneg h_ne_zero_1094.le h_loc_19604]

theorem exists_separated_scale_constant : ∃ C : ℝ, 1 ≤ C ∧ ∀ (w : com_125.FlatUltrafilterModel) {Γ : Type} [Fintype Γ] {S S₁ δ : ℝ}, SeparatedScaleBounds S S₁ δ →
    ∀ (ϖ : ℝ≥0), 1 ≤ ϖ → ∀ (admissible_parameter_pair : ℕ) (z : marked_geometric_fiber → Inv_100 w Γ) (ReductionBounds : marked_geometric_fiber → ℝ) {HermitianLieRepresentation smul_aeval_mem_of_integral ν : ℝ},
    0 ≤ HermitianLieRepresentation → 0 ≤ smul_aeval_mem_of_integral → 0 ≤ ν → (∀ i, 0 ≤ ReductionBounds (marked_fiber_triple i)) →
    (∀ i, cartier_image_condition (z (marked_fiber_triple i)) HermitianLieRepresentation (ReductionBounds (marked_fiber_triple i)) smul_aeval_mem_of_integral) → (∀ i, specialized_height_data (z (marked_fiber_triple i)) ≤ ν) →
    (ϖ : ℝ) * (4 * HermitianLieRepresentation + 4 * smul_aeval_mem_of_integral + 2) + 4 ≤ admissible_parameter_pair → (admissible_parameter_pair : ℝ) / ϖ + 4 * HermitianLieRepresentation + 4 * smul_aeval_mem_of_integral + 10 ≤ S₁ →
    C * (∑ i, (bounded_weighted_family_estimate (marked_fiber_triple i) : ℝ) * ReductionBounds (marked_fiber_triple i) + ϖ * (ν + smul_aeval_mem_of_integral + 1) ^ 2 + admissible_parameter_pair * Real.log (6 * admissible_parameter_pair) / ϖ +
      S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 9 →
    cartier_image_condition (siegel_family_average ϖ admissible_parameter_pair z) (3 * (admissible_parameter_pair / ϖ) + C * (smul_aeval_mem_of_integral + δ + 1 / ϖ))
            (∑ i, (bounded_weighted_family_estimate (marked_fiber_triple i) : ℝ) * ReductionBounds (marked_fiber_triple i) +
              C * (ϖ * (ν + smul_aeval_mem_of_integral + 1) ^ 2 + admissible_parameter_pair * Real.log (6 * admissible_parameter_pair) / ϖ + S₁ ^ 6 * Real.log S))
            (C * (smul_aeval_mem_of_integral + δ + 1 / ϖ)) ∧
      specialized_height_data (siegel_family_average ϖ admissible_parameter_pair z) ≤ C * (ν + smul_aeval_mem_of_integral + 1) := by
  obtain ⟨C₀, hC₀⟩ := bounded_family_transform_bound
  refine ⟨700 * |C₀| + 100, by linarith [abs_nonneg C₀], ?_⟩
  intro w Γ _ S S₁ δ hr ϖ hϖ admissible_parameter_pair z ReductionBounds HermitianLieRepresentation smul_aeval_mem_of_integral ν h_le_1608 h_loc_19604 hν hDz hzr hme_111 h_le_7125 hS₁ hS
  have analytic_geometry : 0 ≤ |C₀| := abs_nonneg C₀
  have h_loc_19816 : (1 : ℝ) ≤ ϖ := by exact_mod_cast hϖ
  have h_ne_zero_1094 : (0 : ℝ) < ϖ := by linarith
  have h_loc_6710 : (10 : ℝ) ^ 9 ≤ S₁ := hr.power_lower_bound
  have h_loc_2220 : (100 : ℝ) ≤ S := hr.bound_refl
  have hδ1 : δ ≤ 1 := hr.inv_le_one_1
  have prime_bound_le : 0 ≤ δ := le_trans (by positivity) hr.inv_scale_le
  have h_loc_6501 : (4 : ℝ) ≤ admissible_parameter_pair := by nlinarith
  have h_le_6265 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have h_le_1860 : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) h_le_6265
  have h_loc_15062 : 0 ≤ Real.log (6 * admissible_parameter_pair) := Real.log_nonneg (by linarith)
  have h_le_6475 : 0 ≤ (admissible_parameter_pair : ℝ) * Real.log (6 * admissible_parameter_pair) / ϖ := by positivity
  have first_period_eq : 0 ≤ (ϖ : ℝ) * (ν + smul_aeval_mem_of_integral + 1) ^ 2 := by positivity
  have h_loc_8932 := fun i : Fin 3 => weight_between_three_and_four (marked_fiber_triple i)
  have h_loc_544 : 0 ≤ ∑ i, (bounded_weighted_family_estimate (marked_fiber_triple i) : ℝ) * ReductionBounds (marked_fiber_triple i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [(h_loc_8932 i).1]) (hDz i)
  have h_ne_zero_565 : 0 ≤ ∑ i, (bounded_weighted_family_estimate (marked_fiber_triple i) : ℝ) * ReductionBounds (marked_fiber_triple i) + ϖ * (ν + smul_aeval_mem_of_integral + 1) ^ 2 +
      admissible_parameter_pair * Real.log (6 * admissible_parameter_pair) / ϖ + S₁ ^ 6 * Real.log S := by linarith
  have h_loc_15676 : ∑ i, (bounded_weighted_family_estimate (marked_fiber_triple i) : ℝ) * ReductionBounds (marked_fiber_triple i) + ϖ * (ν + smul_aeval_mem_of_integral + 1) ^ 2 + admissible_parameter_pair * Real.log (6 * admissible_parameter_pair) / ϖ +
      S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9 :=
    le_trans (le_mul_of_one_le_left h_ne_zero_565 (by linarith)) hS
  have h_le_3783 : HermitianLieRepresentation ≤ S₁ := by
    have : 0 ≤ (admissible_parameter_pair : ℝ) / ϖ := by positivity
    linarith
  have h_le_7175 : ∀ i, ReductionBounds (marked_fiber_triple i) ≤ S / 10 ^ 9 := by
    intro i
    have h1 : ReductionBounds (marked_fiber_triple i) ≤ (bounded_weighted_family_estimate (marked_fiber_triple i) : ℝ) * ReductionBounds (marked_fiber_triple i) :=
      le_mul_of_one_le_left (hDz i) (by linarith [(h_loc_8932 i).1])
    have h2 : (bounded_weighted_family_estimate (marked_fiber_triple i) : ℝ) * ReductionBounds (marked_fiber_triple i) ≤ ∑ j, (bounded_weighted_family_estimate (marked_fiber_triple j) : ℝ) * ReductionBounds (marked_fiber_triple j) :=
      Finset.single_le_sum (f := fun j => (bounded_weighted_family_estimate (marked_fiber_triple j) : ℝ) * ReductionBounds (marked_fiber_triple j))
        (fun j _ => mul_nonneg (by linarith [(h_loc_8932 j).1]) (hDz j)) (Finset.mem_univ i)
    linarith
  let y : Fin 3 → Inv_100 w Γ := fun i => Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (z (marked_fiber_triple i))
  have hyR : ∀ i, cartier_image_condition (y i) (4 * HermitianLieRepresentation + δ) ((bounded_weighted_family_estimate (marked_fiber_triple i) : ℝ) * ReductionBounds (marked_fiber_triple i) + S₁ ^ 6 * Real.log S)
      (4 * smul_aeval_mem_of_integral + δ) := by
    intro i
    have h := FiniteIndexData.cartier_image_smul hr (bounded_weighted_family_estimate (marked_fiber_triple i)) (by linarith [(h_loc_8932 i).2]) h_le_3783 (h_le_7175 i) (hzr i)
    have hR' : (bounded_weighted_family_estimate (marked_fiber_triple i) : ℝ) * HermitianLieRepresentation ≤ 4 * HermitianLieRepresentation := mul_le_mul_of_nonneg_right (h_loc_8932 i).2 h_le_1608
    have ho' : (bounded_weighted_family_estimate (marked_fiber_triple i) : ℝ) * smul_aeval_mem_of_integral ≤ 4 * smul_aeval_mem_of_integral := mul_le_mul_of_nonneg_right (h_loc_8932 i).2 h_loc_19604
    exact FiniteIndexData.cartier_image_condition_mono h (by linarith) le_rfl (by linarith)
  have h_loc_21715 : (ϖ : ℝ) * δ ≤ ϖ * 1 := mul_le_mul_of_nonneg_left hδ1 h_ne_zero_1094.le
  have h_mem_1540 : (ϖ : ℝ) * ((4 * HermitianLieRepresentation + δ) + (4 * smul_aeval_mem_of_integral + δ)) + 4 ≤ admissible_parameter_pair := by linarith
  have h_le_7490 : 4 * HermitianLieRepresentation + δ ≤ admissible_parameter_pair / ϖ := by
    rw [le_div_iff₀ h_ne_zero_1094]
    have : (4 * HermitianLieRepresentation + δ) * ϖ ≤ (4 * HermitianLieRepresentation + 4 * smul_aeval_mem_of_integral + 2) * ϖ :=
      mul_le_mul_of_nonneg_right (by linarith) h_ne_zero_1094.le
    linarith
  rcases em (∃ X₀ : characteristic_locus → Γ, siegel_uniformization_1 X₀) with ⟨X₀, h_le_5730⟩ | hno
  swap
  · refine ⟨fun X hX => absurd ⟨X, hX⟩ hno, ?_⟩
    have h0 : specialized_height_data (siegel_family_average ϖ admissible_parameter_pair z) = 0 := by simp [FiniteIndexData.specialized_height_data, hno]
    rw [h0]
    positivity
  obtain ⟨dou_100, hz, hfin, h_arg_4787, hdist, h_loc_11649⟩ := FiniteFamily_3.cartier_image_family_bound (k := 3) (by norm_num) zero_one_two_injective hϖ
    (R₀ := admissible_parameter_pair) (z := y) (fun i => (bounded_weighted_family_estimate (marked_fiber_triple i) : ℝ) * ReductionBounds (marked_fiber_triple i) + S₁ ^ 6 * Real.log S) hyR h_mem_1540 X₀ h_le_5730
  have hc := h_loc_11649 (1, 0) standard_triple_lattice_point
  simp only [Nat.cast_ofNat] at hc
  have eval2_smul_of_is_homogeneous : ∀ v, isi_100 ((ϖ : ℝ≥0) • (y v).Y X₀) ≤ 4 * ϖ * ν := by
    intro v
    have h2 : isi_100 ((ϖ : ℝ≥0) • (y v).Y X₀) = ϖ * (bounded_weighted_family_estimate (marked_fiber_triple v) * isi_100 ((z (marked_fiber_triple v)).Y X₀)) := by
      show isi_100 (ϖ • (bounded_weighted_family_estimate (marked_fiber_triple v) • (z (marked_fiber_triple v)).Y X₀)) = _
      rw [gauss_valuation_smul, gauss_valuation_smul]
    have h3 : isi_100 ((z (marked_fiber_triple v)).Y X₀) ≤ ν := by rw [← FiniteIndexData.siegel_value_eq_of_uniformization _ X₀ h_le_5730]; exact hme_111 v
    have h5 : (bounded_weighted_family_estimate (marked_fiber_triple v) : ℝ) * isi_100 ((z (marked_fiber_triple v)).Y X₀) ≤ 4 * ν :=
      calc (bounded_weighted_family_estimate (marked_fiber_triple v) : ℝ) * isi_100 ((z (marked_fiber_triple v)).Y X₀) ≤ 4 * isi_100 ((z (marked_fiber_triple v)).Y X₀) :=
            mul_le_mul_of_nonneg_right (h_loc_8932 v).2 (matrix_norm_nonneg _)
        _ ≤ 4 * ν := by linarith
    rw [h2]
    calc (ϖ : ℝ) * (bounded_weighted_family_estimate (marked_fiber_triple v) * isi_100 ((z (marked_fiber_triple v)).Y X₀)) ≤ ϖ * (4 * ν) :=
          mul_le_mul_of_nonneg_left h5 h_ne_zero_1094.le
      _ = 4 * ϖ * ν := by ring
  have h_le_4364 : 0 ≤ (ϖ : ℝ) * ν := mul_nonneg h_ne_zero_1094.le hν
  have h_le_3248 : 0 ≤ (ϖ : ℝ) * smul_aeval_mem_of_integral := mul_nonneg h_ne_zero_1094.le h_loc_19604
  have h_le_117 : ∀ v, isi_100 (dou_100 v) ≤ 5 * ϖ * (ν + smul_aeval_mem_of_integral + 1) := by
    intro v
    have h1 := PrimeLocalAnalysis.WeightFiltrationSplitting.size_le_dist_add_size (dou_100 v) ((ϖ : ℝ≥0) • (y v).Y X₀)
    have h4 := hdist v
    have abv_100 := eval2_smul_of_is_homogeneous v
    linarith
  have h_le_5079 : 1 ≤ admissible_parameter_pair := by exact_mod_cast (show (1 : ℝ) ≤ admissible_parameter_pair by linarith)
  have hF := hC₀ w dou_100 admissible_parameter_pair hz hfin h_le_5079
  have h_loc_22266 : ∑ v, w.d.D (dou_100 v) ≤ ϖ * ∑ i, (bounded_weighted_family_estimate (marked_fiber_triple i) : ℝ) * ReductionBounds (marked_fiber_triple i) +
      3 * ϖ * (S₁ ^ 6 * Real.log S) := by
    calc ∑ v, w.d.D (dou_100 v) ≤ ∑ v, (ϖ : ℝ) * ((bounded_weighted_family_estimate (marked_fiber_triple v) : ℝ) * ReductionBounds (marked_fiber_triple v) + S₁ ^ 6 * Real.log S) :=
          Finset.sum_le_sum fun v _ => h_arg_4787 v
      _ = _ := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          simp
          ring
  have h_loc_10212 : ∑ v, isi_100 (dou_100 v) ^ 2 ≤ 75 * ϖ ^ 2 * (ν + smul_aeval_mem_of_integral + 1) ^ 2 := by
    calc ∑ v, isi_100 (dou_100 v) ^ 2 ≤ ∑ _v : Fin 3, (5 * ϖ * (ν + smul_aeval_mem_of_integral + 1)) ^ 2 :=
          Finset.sum_le_sum fun v _ => pow_le_pow_left₀ (matrix_norm_nonneg _) (h_le_117 v) 2
      _ = _ := by simp; ring
  have h_le_2151 : 0 ≤ ∑ v, isi_100 (dou_100 v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have h_loc_8440 : (admissible_parameter_pair : ℝ) * Real.log (6 * admissible_parameter_pair) = (admissible_parameter_pair * Real.log (6 * admissible_parameter_pair) / ϖ) * ϖ := by
    field_simp
  have h_loc_21992 := real_parameter_bound_1 h_loc_19816 h_le_6475 h_le_2151 h_loc_8440 h_loc_22266 h_loc_10212 hF
  obtain ⟨hA1, hA2, complex_derivative_eq, matrix_differential_eq⟩ := period_error_estimate (h_arg_14763 := admissible_parameter_pair / ϖ) h_loc_19816 h_loc_19604 prime_bound_le h_loc_544 h_le_1860 h_le_6475 first_period_eq h_loc_21992
  have h5 : 5 / (ϖ : ℝ) ≤ 5 := by
    rw [div_le_iff₀ h_ne_zero_1094]
    linarith
  have hcR : (admissible_parameter_pair : ℝ) / ϖ + (4 * smul_aeval_mem_of_integral + δ) + 5 / ϖ ≤ S₁ := by linarith
  have h3 := FiniteIndexData.cartier_image_smul hr 3 (by norm_num; linarith) hcR (by linarith) hc
  refine ⟨FiniteIndexData.cartier_image_condition_mono h3 hA1 hA2 complex_derivative_eq, ?_⟩
  rw [FiniteIndexData.siegel_value_eq_of_uniformization _ X₀ h_le_5730]
  exact le_trans (cartier_image_triple_bound ϖ hϖ admissible_parameter_pair y X₀ h_le_5730 _ hyR h_le_7490 eval2_smul_of_is_homogeneous) (normalized_error_le h_loc_19816 hν h_loc_19604 hδ1)

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.ConeIndexMatrix

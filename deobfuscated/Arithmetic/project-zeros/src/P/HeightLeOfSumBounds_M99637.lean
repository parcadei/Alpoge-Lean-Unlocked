module

public import P.NegMulErrorBound_M48366
public import P.SquareCornerBounds_M08298
import P.ConstantSquareCornerBounds_M88703
import P.StepConvolutionFormula_M38123
import P.LocalizedIndicatorWeightSubEq_M07097
import P.ExistsLimitPolynomialSystem_M65294
import P.IntegralBlockFormInjective_M84051
import P.ZeroOneNeZero_M02445
import P.MatrixFamilyPairingComm_M10674
import P.DistNormalizeLeOfZero_M88122
import P.NormKroneckerEqMul_M07387
import P.ResidueWeightEqSucc_M71103
import P.BoundedFiltration_M26432
import P.ExistsGroupFactorization_M78171
import P.ExistsMaximalIdealOfValuation_M89781
import P.PrimePowerLiftConditionReindex_M74183
import P.BoundedParameterSetOfLoc_M68071
import P.IndependentSumMatrixEstimate_M99878
import P.AlgebraicIndependentOfAdjoinEqTop_M59505
import P.FiltrationEstimateOfIndep_M65340

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale}
variable {h_loc_8668 Γ differential_growth_estimate : Type} [Fintype h_loc_8668] [Fintype Γ] [Fintype differential_growth_estimate] {k : ℕ} {ν : Fin k → ℤ}

private theorem cone_distance_pairing_expansion (u x F : w.A.M.F) :
    dist u (x ⊞₂ F) ^ 2 ≤ dist u x ^ 2 + isi_100 F ^ 2 + 2 * matrix_family_bilinear_form x F - 2 * matrix_family_bilinear_form u F := by
  have h1 := dist_sq_eq_symm_integral u (x ⊞₂ F)
  have h2 := dist_sq_eq_symm_integral u x
  have h3 := norm_add_sq_1 x F
  have h4 := pairing_box_add_of_opposite u x F
  nlinarith

private theorem bounded_filtration_smul_2 {Δ : Type} {Z : characteristic_locus → Δ} {y : w.A.M.F} (h : bou_100 Z y) (R : ℕ) (t : ℝ≥0) :
    bou_100 Z (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • y)) := by
  intro g hg
  rw [NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.aeval_preserves_congruence, PolynomialMeasure.finite_rank_measure_comparison_1, ← NormalizedMeasureAction.aeval_preserves_congruence,
    ← NormalizedMeasureAction.smul_eq_left_mul_matrix, smul_comm g t y, h g hg]

private theorem distinct_projective_points_estimate {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (L : w.A.M.F) (R : ℕ)
    (hL : weighted_atlas_transform.is_bounded_integral_filtration L R) {p : ℚ × ℚ} (hp : p ≠ 0) :
    (unimodular_family_construction (fun v => projective_point_matrix (ν v)) (fun v => projective_point_det_ne_zero (ν v)) (pairwise_projective_cross_products_ne_1 hν)
      (fun _ => L) R (fun _ => hL)).exi_107.exi_113 p = (k : ℝ≥0) • L := by
  set D := unimodular_family_construction (A := w.A) (fun v => projective_point_matrix (ν v)) (fun v => projective_point_det_ne_zero (ν v)) (pairwise_projective_cross_products_ne_1 hν)
    (fun _ => L) R (fun _ => hL) with hD
  have hM : w.A.M.paired_integrals_eq_diagonal = 1 := paired_integrals_unit w.A
  set N : Fin k → OnePoint ℚ := fun v => ((ν v : ℚ) : OnePoint ℚ) with h_loc_22791
  have hN : Function.Injective N := by
    intro a b h
    apply hν
    have h' : ((ν a : ℚ)) = (ν b : ℚ) := OnePoint.coe_injective h
    exact_mod_cast h'
  have hg : ∀ v, D.g v = weighted_atlas_transform.projective_point_matrix (N v) := by
    intro v
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, unimodular_family_construction, projective_point_matrix, weighted_atlas_transform.projective_point_matrix, N, ]
  have h_loc_6445 : isi_100 (D.exi_107.exi_113 p) ≤ k * isi_100 L := by
    have h1 := (number_field_zeta_condition.affine_pair_dist hM hN (z := D.z) (z' := D.z) (fun _ => ⟨R, hL⟩) (fun _ => ⟨R, hL⟩) hp).2
    rw [number_field_zeta_condition.affine_pair_value_of_ne_zero hM D hg hp] at h1
    have hz : ∀ v, D.z v = L := fun _ => rfl
    simpa [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h1
  have hpos : ∑ v, matrix_family_bilinear_form (D.z v) L ≤ matrix_family_bilinear_form (D.exi_107.exi_113 p) L := weighted_atlas_transform.localized_indicator_weight_sub_eq D p hp L
  have hsum : ∑ v, matrix_family_bilinear_form (D.z v) L = k * isi_100 L ^ 2 := by
    have hz : ∀ v, matrix_family_bilinear_form (D.z v) L = isi_100 L ^ 2 := fun _ => pairing_self_eq_norm_sq L
    simp [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd := dist_sq_eq_symm_integral (D.exi_107.exi_113 p) ((k : ℝ≥0) • L)
  rw [gauss_valuation_smul, matrix_family_bilinear_form_smul_right] at hd
  have hF0 := matrix_norm_nonneg (D.exi_107.exi_113 p)
  have h_lt_325 := matrix_norm_nonneg L
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hsq : isi_100 (D.exi_107.exi_113 p) ^ 2 ≤ (k * isi_100 L) ^ 2 := pow_le_pow_left₀ hF0 h_loc_6445 2
  have hle : dist (D.exi_107.exi_113 p) ((k : ℝ≥0) • L) ^ 2 ≤ 0 := by
    rw [hd]
    push_cast
    nlinarith [hpos, hsum, hsq]
  have h0 : dist (D.exi_107.exi_113 p) ((k : ℝ≥0) • L) = 0 := by
    have := dist_nonneg (x := D.exi_107.exi_113 p) (y := (k : ℝ≥0) • L)
    nlinarith
  exact dist_eq_zero.1 h0

private theorem scale_bound_smul {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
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

private theorem scaled_filtration_bound {x u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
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


private theorem exists_scaled_filtration_approximation (x : w.A.M.F) (t : ℝ≥0) :
    ∃ R' : ℕ, dist (weighted_atlas_transform.filtration_eq_self_of_bounded R' (t • x)) (t • x) ≤ 2 := by
  have hm : paired_integrals_eq_diagonal (w.A.M.Sub Unit) = 1 := paired_integrals_unit w.A
  obtain ⟨n, hn⟩ := ((Mri_100.tendsto_dist_approx_zero (t • x)).eventually (gt_mem_nhds one_pos)).exists
  refine ⟨n, ?_⟩
  have projection_relations_vanish : dist ((t • x).prime_weight_bound_of_uniform_estimate (n : ℝ≥0)) (weighted_atlas_transform.filtration_eq_self_of_bounded n (t • x)) ≤ 1 := by
    have h1 := Mri_100.dist_discretization_le (δ := 1) (θ := 0) one_pos ((t • x).prime_weight_bound_of_uniform_estimate (n : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have h3 := dist_triangle (weighted_atlas_transform.filtration_eq_self_of_bounded n (t • x)) ((t • x).prime_weight_bound_of_uniform_estimate (n : ℝ≥0)) (t • x)
  linarith [dist_comm (weighted_atlas_transform.filtration_eq_self_of_bounded n (t • x)) ((t • x).prime_weight_bound_of_uniform_estimate (n : ℝ≥0)),
    dist_comm ((t • x).prime_weight_bound_of_uniform_estimate (n : ℝ≥0)) (t • x)]

private theorem height_le_of_sum_bounds {D d h_loc_20774 e₀ e₁ o t : ℝ} (hD : 0 ≤ D) (h_loc_12245 : 0 ≤ h_loc_20774) (he₀ : 0 ≤ e₀) (ho : 0 ≤ o)
    (ht : 0 < t) (has_matrix_derivative_at_ratio : 0 ≤ d) (hd : d ≤ h_loc_20774 + (e₀ + 4 * o + 16 / t))
    (hsq : D ^ 2 ≤ d ^ 2 + h_loc_20774 ^ 2 + 2 * e₁ - 2 * h_loc_20774 ^ 2) :
    D ≤ 100 * (e₀ + √e₁ + √((e₀ + o + 1 / t) * (h_loc_20774 + 1)) + o + 1 / t) := by
  set b := e₀ + o + 1 / t with hb
  set a := e₀ + 4 * o + 16 / t with ha
  have mem_base_of_mem_dvr_localizations : 0 < 1 / t := by positivity
  have analytic_polynomial_condition_of_special_linear : 0 < b := by rw [hb]; linarith
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hab : a ≤ 16 * b := by
    rw [ha, hb]
    have : 16 / t = 16 * (1 / t) := by ring
    linarith
  set S1 := √e₁ with hS1
  set paired_coordinate_locus_1 := √(b * (h_loc_20774 + 1)) with hS2
  have h_le_5725 : 0 ≤ S1 := Real.sqrt_nonneg _
  have h_loc_6700 : 0 ≤ paired_coordinate_locus_1 := Real.sqrt_nonneg _
  have he1 : e₁ ≤ S1 ^ 2 := by
    rcases le_or_gt 0 e₁ with h | h
    · rw [hS1, Real.sq_sqrt h]
    · nlinarith [sq_nonneg S1]
  have h_loc_15390 : paired_coordinate_locus_1 ^ 2 = b * (h_loc_20774 + 1) := by
    rw [hS2, Real.sq_sqrt]
    positivity
  have h_loc_12723 : d ^ 2 ≤ (h_loc_20774 + a) ^ 2 := pow_le_pow_left₀ has_matrix_derivative_at_ratio hd 2
  have analytic_norm_bound_eq : D ^ 2 ≤ (100 * (b + S1 + paired_coordinate_locus_1)) ^ 2 := by
    have h1 : D ^ 2 ≤ 2 * a * h_loc_20774 + a ^ 2 + 2 * S1 ^ 2 := by nlinarith
    have h2 : 2 * a * h_loc_20774 ≤ 32 * (b * h_loc_20774) := by nlinarith
    have h3 : a ^ 2 ≤ 256 * b ^ 2 := by nlinarith
    have h4 : b * h_loc_20774 ≤ paired_coordinate_locus_1 ^ 2 := by rw [h_loc_15390]; nlinarith
    nlinarith [mul_nonneg analytic_polynomial_condition_of_special_linear.le h_le_5725, mul_nonneg analytic_polynomial_condition_of_special_linear.le h_loc_6700, mul_nonneg h_le_5725 h_loc_6700]
  have hlo_118 : 0 ≤ 100 * (b + S1 + paired_coordinate_locus_1) := by positivity
  have h_le_3096 : D ≤ 100 * (b + S1 + paired_coordinate_locus_1) := by
    by_contra h
    have h' : 100 * (b + S1 + paired_coordinate_locus_1) < D := lt_of_not_ge h
    nlinarith
  have h_loc_5482 : 100 * (e₀ + S1 + paired_coordinate_locus_1 + o + 1 / t) = 100 * (b + S1 + paired_coordinate_locus_1) := by rw [hb]; ring
  rw [h_loc_5482]
  exact h_le_3096

theorem lattice_coefficient_estimate (hk : 0 < k) (hν : Function.Injective ν) {pt : ℤ × ℤ} (exists_ad_nilpotent_eigenvector_of_row_pairings : lattice_point_condition ν pt)
    {t : ℝ≥0} (ht : 0 < t) {R : ℕ} (ξ : Fin k → Inv_100 w h_loc_8668) (h_loc_24935 : Fin k → Inv_100 w Γ) (j : differential_growth_estimate × Γ → h_loc_8668)
    (hj : padic_coefficient_condition j) {e₀ e₁ o : ℝ} (he₀ : 0 ≤ e₀) (ho : 0 ≤ o) (hξ : ∀ v, wit_102 (ξ v) (R / t) o)
    (h_ne_zero_246 : ∀ v, wit_102 (h_loc_24935 v) (R / t) o) {B : characteristic_locus → differential_growth_estimate} {X : characteristic_locus → Γ} (hBX : siegel_uniformization_1 fun o => (B o, X o))
    (h₀ : ∀ v, dist ((ξ v).Y (fun o => j (B o, X o)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B)
      ((h_loc_24935 v).Y X ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) ≤ e₀)
    (h₁ : matrix_family_bilinear_form ((has_100 hν pt t R ξ).Y fun o => j (B o, X o)) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) ≤ e₁) :
    dist ((has_100 hν pt t R ξ).Y (fun o => j (B o, X o)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B)
      ((has_100 hν pt t R h_loc_24935).Y X ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) ≤
      100 * (e₀ + √e₁ + √((e₀ + o + 1 / t) * (isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) + 1)) + o + 1 / t) := by
  have hm : paired_integrals_eq_diagonal (w.A.M.Sub Unit) = 1 := paired_integrals_unit w.A
  have exc_101 : (0 : ℝ) < t := by exact_mod_cast ht
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨hB, hX, h_loc_10636⟩ := uniform_pair_iff.1 hBX
  have int_109 : siegel_uniformization_1 fun o => j (B o, X o) := uniformization_comp_1 hj _ hBX
  have tan_101 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    have hg := exists_ad_nilpotent_eigenvector_of_row_pairings.1
    rw [e1, e2] at hg
    norm_num at hg
  set F := witt_lift_matrix_condition w.A.toNormalizedMeasureAction B with h_loc_13165
  set Z : characteristic_locus → h_loc_8668 := fun o => j (B o, X o) with h_arg_7554
  obtain ⟨R', hR'⟩ := exists_scaled_filtration_approximation F t
  set bounded_affine_hypersurface_realization := weighted_atlas_transform.filtration_eq_self_of_bounded R' (t • F) with h_arg_7636
  set h_loc_19327 : Fin k → w.A.M.F := fun v => weighted_atlas_transform.filtration_eq_self_of_bounded R (t • (h_loc_24935 v).Y X) with h_arg_7841
  have hL : ∀ v, dist (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • (ξ v).Y Z)) (t • (ξ v).Y Z) ≤ 2 * (t * o) + 1 := fun v => by
    obtain ⟨u, hu, hud⟩ := hξ v Z int_109
    exact scaled_filtration_bound ht hu hud
  have h_lt_325 : ∀ v, dist (h_loc_19327 v) (t • (h_loc_24935 v).Y X) ≤ 2 * (t * o) + 1 := fun v => by
    obtain ⟨u, hu, hud⟩ := h_ne_zero_246 v X hX
    exact scaled_filtration_bound ht hu hud
  have outside_exceptional_primes : ∀ v, dist (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • (ξ v).Y Z)) (bounded_affine_hypersurface_realization ⊞₂ h_loc_19327 v) ≤
      t * (isi_100 F + e₀) + 4 * (t * o) + 4 := by
    intro v
    have a1 : dist ((ξ v).Y Z) (F ⊞₂ (h_loc_24935 v).Y X) ≤ isi_100 F + e₀ := by
      have h := dist_triangle ((ξ v).Y Z) ((ξ v).Y Z ⊞₂ F) (F ⊞₂ (h_loc_24935 v).Y X)
      rw [dist_add_right_1, binary_sum_comm F] at h
      rw [binary_sum_comm F]
      linarith [h₀ v]
    have a2 : dist (t • (ξ v).Y Z) (t • F ⊞₂ t • (h_loc_24935 v).Y X) ≤ t * (isi_100 F + e₀) := by
      rw [← smul_metric_cone_box, MetricCone.dist_smul_smul]
      exact mul_le_mul_of_nonneg_left a1 t.2
    have a3 : dist (t • F ⊞₂ t • (h_loc_24935 v).Y X) (bounded_affine_hypersurface_realization ⊞₂ h_loc_19327 v) ≤ 2 + (2 * (t * o) + 1) := by
      refine (dist_translate_scaled_sum _ _ _ _).trans ?_
      rw [dist_comm (t • F), dist_comm (t • (h_loc_24935 v).Y X)]
      exact add_le_add hR' (h_lt_325 v)
    have h4 := dist_triangle4 (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • (ξ v).Y Z)) (t • (ξ v).Y Z)
      (t • F ⊞₂ t • (h_loc_24935 v).Y X) (bounded_affine_hypersurface_realization ⊞₂ h_loc_19327 v)
    linarith [hL v]

  have hsL : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (bounded_affine_hypersurface_realization ⊞₂ h_loc_19327 v) (R' + R) := fun v =>
    MatrixVolume.bounded_integral_filtration_add (weighted_atlas_transform.bounded_integral_filtration_of_element R' _) (weighted_atlas_transform.bounded_integral_filtration_of_element R _)
  set q : ℚ × ℚ := ((pt.1 : ℚ), (pt.2 : ℚ)) with h_arg_1052
  set f := (wei_102 hν t R ξ Z).exi_107.exi_113 q with h_arg_5757
  set pair_eq_code_of_equality := (wei_102 hν t R h_loc_24935 X).exi_107.exi_113 q with h_arg_8858
  have h_loc_20662 := weighted_atlas_transform.dist_eval_le_sum_dist (wei_102 hν t R ξ Z)
    (tra_117 hν (fun v => bounded_affine_hypersurface_realization ⊞₂ h_loc_19327 v) (R' + R) hsL) rfl q tan_101
  have log_height_add_le_of_finrank_le := lattice_point_family_comparison hν exists_ad_nilpotent_eigenvector_of_row_pairings (A := B) (X := X) hBX (y := fun _ => bounded_affine_hypersurface_realization) (y' := h_loc_19327)
    (R := R') (R' := R) (fun _ => weighted_atlas_transform.bounded_integral_filtration_of_element R' _) (fun v => weighted_atlas_transform.bounded_integral_filtration_of_element R _) hsL
    (fun _ => bounded_filtration_smul_2 (bounded_parameter_set_of_loc hB.1) R' t) (fun v => bounded_filtration_smul_2 ((h_loc_24935 v).fix X hX) R t)
  have hconst : (tra_117 hν (fun _ => bounded_affine_hypersurface_realization) R' (fun _ => weighted_atlas_transform.bounded_integral_filtration_of_element R' _)).exi_107.exi_113 q =
      (k : ℝ≥0) • bounded_affine_hypersurface_realization := distinct_projective_points_estimate hν bounded_affine_hypersurface_realization R' (weighted_atlas_transform.bounded_integral_filtration_of_element R' _) tan_101
  rw [hconst] at log_height_add_le_of_finrank_le
  have hsum : ∑ v, dist (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • (ξ v).Y Z)) (bounded_affine_hypersurface_realization ⊞₂ h_loc_19327 v) ≤
      k * (t * (isi_100 F + e₀) + 4 * (t * o) + 4) := by
    have h := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => outside_exceptional_primes v
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact h
  have h_loc_7111 : dist f ((tra_117 hν (fun v => bounded_affine_hypersurface_realization ⊞₂ h_loc_19327 v) (R' + R) hsL).exi_107.exi_113 q) ≤
      k * (t * (isi_100 F + e₀) + 4 * (t * o) + 4) := le_trans h_loc_20662 hsum
  have hlo_133 : dist f ((k : ℝ≥0) • bounded_affine_hypersurface_realization ⊞₂ pair_eq_code_of_equality) ≤ k * (t * (isi_100 F + e₀) + 4 * (t * o) + 4) + 10 * k := by
    have h := dist_triangle f ((tra_117 hν (fun v => bounded_affine_hypersurface_realization ⊞₂ h_loc_19327 v) (R' + R) hsL).exi_107.exi_113 q)
      ((k : ℝ≥0) • bounded_affine_hypersurface_realization ⊞₂ pair_eq_code_of_equality)
    have h' : dist ((tra_117 hν (fun v => bounded_affine_hypersurface_realization ⊞₂ h_loc_19327 v) (R' + R) hsL).exi_107.exi_113 q) ((k : ℝ≥0) • bounded_affine_hypersurface_realization ⊞₂ pair_eq_code_of_equality) ≤ 10 * k :=
      log_height_add_le_of_finrank_le
    linarith

  set s : ℝ≥0 := ((k : ℝ≥0) * t)⁻¹ with h_arg_579
  set c := (has_100 hν pt t R ξ).Y Z with h_arg_12545
  set c0 := (has_100 hν pt t R h_loc_24935).Y X with h_arg_4609
  have hc : c = s • f.exists_maximal_ideal_of_valuation := rfl
  have hc0 : c0 = s • pair_eq_code_of_equality.exists_maximal_ideal_of_valuation := rfl
  have hk' : (k : ℝ≥0) ≠ 0 := by exact_mod_cast hk.ne'
  have hsk : s * (k : ℝ≥0) = t⁻¹ := by
    rw [h_arg_579, mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ hk', one_mul]
  have hM : s • ((k : ℝ≥0) • bounded_affine_hypersurface_realization ⊞₂ pair_eq_code_of_equality) = t⁻¹ • bounded_affine_hypersurface_realization ⊞₂ s • pair_eq_code_of_equality := by
    rw [smul_metric_cone_box, smul_smul, hsk]
  have h5 : dist c (t⁻¹ • bounded_affine_hypersurface_realization ⊞₂ s • pair_eq_code_of_equality).exists_maximal_ideal_of_valuation ≤ s * dist f ((k : ℝ≥0) • bounded_affine_hypersurface_realization ⊞₂ pair_eq_code_of_equality) := by
    rw [hc, ← Mri_100.filtration_value_smul, ← hM]
    refine (Mri_100.dist_normalize_le_of_zero hm _ _).trans ?_
    rw [MetricCone.dist_smul_smul]
  have h_le_6229 : c0 = (s • pair_eq_code_of_equality).represents_ultralimit_scalar_action (-(s • pair_eq_code_of_equality).mul_volume_ball_le_lintegral_of_circle_average) := by
    rw [hc0, ← Mri_100.filtration_value_smul]
    rfl
  have h_mem_2130 : (t⁻¹ • bounded_affine_hypersurface_realization ⊞₂ s • pair_eq_code_of_equality).exists_maximal_ideal_of_valuation = (t⁻¹ • bounded_affine_hypersurface_realization ⊞₂ c0).exists_maximal_ideal_of_valuation := by
    rw [h_le_6229, binary_sum_comm (t⁻¹ • bounded_affine_hypersurface_realization) ((s • pair_eq_code_of_equality).represents_ultralimit_scalar_action _), Mri_100.scalar_action_add_left, Mri_100.scalar_action_preserves_valuation hm,
      binary_sum_comm (t⁻¹ • bounded_affine_hypersurface_realization) (s • pair_eq_code_of_equality)]
  have h_loc_3950 : (c0 ⊞₂ F).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    rw [Mri_100.filtration_sum_projection, (has_100 hν pt t R h_loc_24935).mean X hX, h_loc_13165, PrimeResidues_1.projection_color_eq_zero_of_local _ hB.1]
    ring
  have hT : (c0 ⊞₂ F).exists_maximal_ideal_of_valuation = c0 ⊞₂ F := by
    have h := PrimeLocalAnalysis.polynomial_point_condition.dist_normalized_eq_abs_shift hm (c0 ⊞₂ F)
    rw [h_loc_3950, abs_zero] at h
    exact dist_eq_zero.1 h
  have h_mem_1663 : dist (t⁻¹ • bounded_affine_hypersurface_realization) F ≤ 2 / t := by
    have hF' : F = t⁻¹ • (t • F) := by rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    rw [hF', MetricCone.dist_smul_smul]
    calc ((t⁻¹ : ℝ≥0) : ℝ) * dist bounded_affine_hypersurface_realization (t • F) ≤ ((t⁻¹ : ℝ≥0) : ℝ) * 2 :=
          mul_le_mul_of_nonneg_left hR' (by positivity)
      _ = 2 / t := by push_cast; ring
  have abv_100 : dist (t⁻¹ • bounded_affine_hypersurface_realization ⊞₂ s • pair_eq_code_of_equality).exists_maximal_ideal_of_valuation (c0 ⊞₂ F) ≤ 2 / t := by
    rw [h_mem_2130, ← hT, binary_sum_comm c0 F]
    refine (Mri_100.dist_normalize_le_of_zero hm _ _).trans ?_
    refine (dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h_mem_1663
  have h_loc_6340 : dist c (c0 ⊞₂ F) ≤ isi_100 F + (e₀ + 4 * o + 16 / t) := by
    have h7 : (s : ℝ) * dist f ((k : ℝ≥0) • bounded_affine_hypersurface_realization ⊞₂ pair_eq_code_of_equality) ≤ isi_100 F + e₀ + 4 * o + 14 / t := by
      calc (s : ℝ) * dist f ((k : ℝ≥0) • bounded_affine_hypersurface_realization ⊞₂ pair_eq_code_of_equality)
          ≤ (s : ℝ) * (k * (t * (isi_100 F + e₀) + 4 * (t * o) + 4) + 10 * k) :=
            mul_le_mul_of_nonneg_left hlo_133 s.2
        _ = isi_100 F + e₀ + 4 * o + 14 / t := by
            rw [h_arg_579]
            push_cast
            field_simp
            ring
    have h_lt_382 : (16 : ℝ) / t = 14 / t + 2 / t := by ring
    linarith [dist_triangle c (t⁻¹ • bounded_affine_hypersurface_realization ⊞₂ s • pair_eq_code_of_equality).exists_maximal_ideal_of_valuation (c0 ⊞₂ F)]
  have h_loc_19530 : matrix_family_bilinear_form c0 F = 0 := (bilinear_pair_of_indep h_loc_10636.symm ((has_100 hν pt t R h_loc_24935).fix X hX)).2
  have h_le_4035 : isi_100 F ^ 2 ≤ matrix_family_bilinear_form (c0 ⊞₂ F) F := by
    have h := pairing_box_add_of_opposite F c0 F
    rw [matrix_family_pairing_comm F c0, h_loc_19530, pairing_self_eq_norm_sq, matrix_family_pairing_comm F (c0 ⊞₂ F)] at h
    linarith
  have hcone := cone_distance_pairing_expansion (c0 ⊞₂ F) c F
  rw [dist_comm]
  exact height_le_of_sum_bounds (D := dist (c0 ⊞₂ F) (c ⊞₂ F)) (d := dist (c0 ⊞₂ F) c) dist_nonneg (matrix_norm_nonneg F)
    he₀ ho exc_101 dist_nonneg (by rw [dist_comm]; exact h_loc_6340) (by linarith)

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

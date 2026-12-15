module

public import P.ConstantSquareCornerBounds_M88703
public import P.BoundedParameterScaling_M11073
import P.DataReindexShift_M26028
import P.LocalizedIndicatorWeightSubEq_M07097
import P.ExistsBoundedLocalIdealExpansion_M19127
import P.DistNormalizeLeOfZero_M88122
import P.FiltrationSumProjection_M65838
import P.IndependentSumMatrixEstimate_M99878
import P.ExistsMaximalIdealOfValuation_M49636
import P.MatrixFamilyPairingComm_M10674
import P.ScaleRadiusOneIff_M73340
import P.ExistsMaximalIdealOfValuation_M89781

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.FiniteSupportMeasure

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel}

theorem scale_bound_smul {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R A : ℕ} (hA : R ≤ A)
    (hu : filtration_level_condition u (R / t)) : (t • u).prime_weight_bound_of_uniform_estimate (A : ℝ≥0) = t • u := by
  have exc_101 : (0 : ℝ) < t := by exact_mod_cast ht
  have hRA : (R : ℝ) ≤ A := by exact_mod_cast hA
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

theorem scaled_filtration_error_le_one {y u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : filtration_level_condition u (R / t)) (hud : dist u y ≤ o) :
    dist (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • y)) (t • y) ≤ 2 * (t * o) + 1 := by
  have hm : paired_integrals_eq_diagonal (w.A.M.Sub Unit) = 1 := paired_integrals_unit w.A
  have hxu : dist (t • y) (t • u) ≤ t * o := by
    rw [Ari_102.MetricCone.dist_smul_smul, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have projection_relations_vanish : dist ((t • y).prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • y)) ≤ 1 := by
    have h1 := Mri_100.dist_discretization_le (δ := 1) (θ := 0) one_pos ((t • y).prime_weight_bound_of_uniform_estimate (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 : dist ((t • y).prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (Mri_100.lipschitz_scaled_projection (R : ℝ≥0)).dist_le_mul (t • y) (t • u)
    rw [scale_bound_smul ht le_rfl hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have h4 := dist_triangle4 (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • y)) ((t • y).prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) (t • u) (t • y)
  linarith [dist_comm (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • y)) ((t • y).prime_weight_bound_of_uniform_estimate (R : ℝ≥0)), dist_comm (t • u) (t • y)]

theorem valuation_projection_add {x y : w.A.M.F} (hy : y.mul_volume_ball_le_lintegral_of_circle_average = 0) : (x ⊞₂ y).exists_maximal_ideal_of_valuation = x.exists_maximal_ideal_of_valuation ⊞₂ y := by
  unfold Mri_100.exists_maximal_ideal_of_valuation
  rw [Mri_100.scalar_action_add_left, Mri_100.filtration_sum_projection, hy, add_zero]

end ExtendedRiemannHypothesis_1.FiniteSupportMeasure

namespace ExtendedRiemannHypothesis_1.complex_period_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.FiniteSupportMeasure

variable {w : com_125.FlatUltrafilterModel}

variable {Γ : Type} [Fintype Γ] {k : ℕ}

theorem witt_complexity_family_bound {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (exists_ad_nilpotent_eigenvector_of_row_pairings : lattice_point_condition ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R R₀ : ℕ} (ρ : Fin k → ℕ) (z : Fin k → Inv_100 w Γ) {o : ℝ}
    (hz : ∀ v, wit_102 (z v) (R / t) o) (h_loc_4881 : ∀ v, wit_102 (square_corner_bounds_map (ρ v : ℝ≥0) id (z v)) (R / t) o)
    (hF : wit_102 (Inv_100.differential_height_data_of_coordinates_2 (w := w) (Γ := Γ) 1) (R₀ / t) o) :
    SquareCornerBounds (has_100 hν pt t R fun v => square_corner_bounds_map (ρ v : ℝ≥0) id (z v))
      (square_corner_bounds_map (((∑ v, ρ v : ℕ) : ℝ≥0) / k) id (has_100 hν pt t R z))
      (10 * (1 + ∑ v, (ρ v : ℝ)) * o + 100 * (1 + ∑ v, (ρ v : ℝ)) / t) := by
  classical
  intro X hX
  have hm : paired_integrals_eq_diagonal (w.A.M.Sub Unit) = 1 := paired_integrals_unit w.A
  have exc_101 : (0 : ℝ) < t := by exact_mod_cast ht
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by exact_mod_cast hk
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have prime_condition_of_integral_matrix : (0 : ℝ) < k * t := mul_pos matrix_comparison_of_local_data exc_101
  set F : w.A.M.F := witt_lift_matrix_condition w.A.toNormalizedMeasureAction X with h_loc_13165
  set S : ℝ := ∑ v, (ρ v : ℝ) with h_loc_17124
  set coordinate_pair_subspace : ℝ≥0 := ((∑ v, ρ v : ℕ) : ℝ≥0) with h_arg_12247
  have hS : 0 ≤ S := Finset.sum_nonneg fun v _ => Nat.cast_nonneg _
  have hSn : (coordinate_pair_subspace : ℝ) = S := by rw [h_arg_12247, h_loc_17124]; push_cast; rfl
  have hρ : ∀ v, ((ρ v : ℝ≥0) : ℝ) = (ρ v : ℝ) := fun v => NNReal.coe_natCast _
  choose u hu hud using fun v => hz v X hX
  choose u' hu' h_arg_2393 using fun v => h_loc_4881 v X hX
  obtain ⟨u₀, h_mem_1062, h_arg_9464⟩ := hF X hX
  have ho : 0 ≤ o := le_trans dist_nonneg (hud ⟨0, hk⟩)
  have h_le_6484 : (Inv_100.differential_height_data_of_coordinates_2 (w := w) (Γ := Γ) 1).Y X = F := by
    rw [show (Inv_100.differential_height_data_of_coordinates_2 (w := w) (Γ := Γ) 1).Y X = (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X from rfl, one_smul]
  have h_loc_3121 : ∀ v, (square_corner_bounds_map (ρ v : ℝ≥0) id (z v)).Y X = (z v).Y X ⊞₂ (ρ v : ℝ≥0) • F := fun v => rfl
  have definable_is_homogeneous : F.mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    have h := Inv_100.projection_coloring_eq_zero (w := w) (Γ := Γ) 1 X hX
    rwa [one_smul] at h
  have spe_100 : dist (weighted_atlas_transform.filtration_eq_self_of_bounded R₀ (t • F)) (t • F) ≤ 2 * (t * o) + 1 := by
    have h := scaled_filtration_error_le_one ht h_mem_1062 h_arg_9464
    rwa [h_le_6484] at h
  obtain ⟨c, hcz, h_loc_24255⟩ := ExtendedRiemannHypothesis_1.FiniteWeightChoice.bounded_parameter_scaling (w := w) X hX ht R₀
  obtain ⟨D, hD⟩ : ∃ D, D = wei_102 hν t R z X := ⟨_, rfl⟩
  obtain ⟨D'', h_loc_10948⟩ : ∃ D, D = wei_102 hν t R (fun v => square_corner_bounds_map (ρ v : ℝ≥0) id (z v)) X := ⟨_, rfl⟩
  have h_loc_5154 : ∀ v, D.z v = weighted_atlas_transform.filtration_eq_self_of_bounded R (t • (z v).Y X) := fun v => by rw [hD]; rfl
  have h_loc_10075 : ∀ v, D''.z v = weighted_atlas_transform.filtration_eq_self_of_bounded R (t • ((z v).Y X ⊞₂ (ρ v : ℝ≥0) • F)) := fun v => by
    rw [h_loc_10948]; rfl
  have h_loc_24954 : D''.g = D.g := by rw [hD, h_loc_10948]; rfl
  have hint : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (D.z v ⊞₂ (ρ v : ℝ≥0) • c.z) (D.R v + ρ v * c.R) := by
    intro v
    have h1 := (scale_radius_one_iff).2 (D.int v)
    have h2 := (scale_radius_one_iff).2 (c.int.smul (ρ v))
    have h3 := scale_radius_condition_1.box one_pos h1 h2
    rw [← Nat.cast_add] at h3
    exact (scale_radius_one_iff).1 h3
  let D' : weighted_atlas_transform.Data_1 w.A.M k :=
    { D with z := fun v => D.z v ⊞₂ (ρ v : ℝ≥0) • c.z, R := fun v => D.R v + ρ v * c.R, int := hint }
  have h_le_267 : ∀ v, Mri_100.weighted_witt_matrix_condition c.z c.z' (D.z v) := fun v => by
    rw [h_loc_5154]; exact h_loc_24255 _ ((z v).fix X hX) R
  have outside_exceptional_primes : ∀ v, dist (D''.z v) (D'.z v) ≤ (2 + (ρ v : ℝ)) * (2 * (t * o) + 1) := by
    intro v
    have e1 := scaled_filtration_error_le_one ht (hu' v) (h_arg_2393 v)
    have e2 := scaled_filtration_error_le_one ht (hu v) (hud v)
    rw [h_loc_3121 v] at e1
    have hs : t • ((z v).Y X ⊞₂ (ρ v : ℝ≥0) • F) = t • (z v).Y X ⊞₂ (ρ v : ℝ≥0) • (t • F) := by
      rw [Ari_102.MetricCone.smul_metric_cone_box, smul_smul, smul_smul, mul_comm]
    have finite_prime_condition_of_max_valuation_diff : dist (t • (z v).Y X ⊞₂ (ρ v : ℝ≥0) • (t • F)) (D'.z v) ≤
        (2 * (t * o) + 1) + (ρ v : ℝ) * (2 * (t * o) + 1) := by
      show dist _ (D.z v ⊞₂ (ρ v : ℝ≥0) • c.z) ≤ _
      rw [h_loc_5154, hcz]
      refine (Ari_102.MetricCone.dist_translate_scaled_sum _ _ _ _).trans (add_le_add ?_ ?_)
      · rw [dist_comm]; exact e2
      · rw [Ari_102.MetricCone.dist_smul_smul, dist_comm, hρ]
        exact mul_le_mul_of_nonneg_left spe_100 (Nat.cast_nonneg _)
    rw [h_loc_10075]
    calc _ ≤ dist (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • ((z v).Y X ⊞₂ (ρ v : ℝ≥0) • F))) (t • ((z v).Y X ⊞₂ (ρ v : ℝ≥0) • F)) +
          dist (t • ((z v).Y X ⊞₂ (ρ v : ℝ≥0) • F)) (D'.z v) := dist_triangle _ _ _
      _ ≤ (2 * (t * o) + 1) + ((2 * (t * o) + 1) + (ρ v : ℝ) * (2 * (t * o) + 1)) :=
          add_le_add e1 (by rw [hs]; exact finite_prime_condition_of_max_valuation_diff)
      _ = (2 + (ρ v : ℝ)) * (2 * (t * o) + 1) := by ring
  have hsum : ∑ v, dist (D''.z v) (D'.z v) ≤ (2 * k + S) * (2 * (t * o) + 1) := by
    calc _ ≤ ∑ v, (2 + (ρ v : ℝ)) * (2 * (t * o) + 1) := Finset.sum_le_sum fun v _ => outside_exceptional_primes v
      _ = (2 * k + S) * (2 * (t * o) + 1) := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  obtain ⟨hgcd, -⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings
  have tan_101 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    rw [e1, e2] at hgcd
    norm_num at hgcd
  have exists_normalized_moment_derivative := weighted_atlas_transform.dist_eval_le_sum_dist D'' D' h_loc_24954 _ tan_101
  have height_bound_scaled_monomial := weighted_atlas_transform.finite_fiber_data_eq c D D' rfl h_le_267 ρ (fun v => rfl) _ tan_101
  have hA : dist (D''.exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ))) (D.exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂ coordinate_pair_subspace • (t • F)) ≤
      (2 * k + 2 * S) * (2 * (t * o) + 1) := by
    have e2 : dist (D'.exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ))) (D.exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂ coordinate_pair_subspace • (t • F)) ≤
        S * (2 * (t * o) + 1) := by
      rw [height_bound_scaled_monomial]
      refine (Ari_102.MetricCone.dist_translate_scaled_sum _ _ _ _).trans ?_
      rw [dist_self, zero_add, Ari_102.MetricCone.dist_smul_smul, hcz, hSn]
      exact mul_le_mul_of_nonneg_left spe_100 hS
    have integral_polynomial_hypothesis_of_aux_conditions := dist_triangle (D''.exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ))) (D'.exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ)))
      (D.exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂ coordinate_pair_subspace • (t • F))
    nlinarith [exists_normalized_moment_derivative.trans hsum]
  have h_loc_21451 : (coordinate_pair_subspace • (t • F)).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.residue_weight_eq_succ, Mri_100.residue_weight_eq_succ, definable_is_homogeneous, mul_zero, mul_zero]
  have aev_102 : (coordinate_pair_subspace / k) • F = ((k : ℝ≥0) * t)⁻¹ • (coordinate_pair_subspace • (t • F)) := by
    rw [smul_smul, smul_smul]
    congr 1
    have height_comparison_of_auxiliary_hypotheses : (t : ℝ≥0) ≠ 0 := ht.ne'
    have analytic_bound_of_normalizer_reduction : (k : ℝ≥0) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp
  have hL : (has_100 hν pt t R fun v => square_corner_bounds_map (ρ v : ℝ≥0) id (z v)).Y X =
      ((k : ℝ≥0) * t)⁻¹ • (D''.exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ))).exists_maximal_ideal_of_valuation := by rw [h_loc_10948]; rfl
  have hR : (square_corner_bounds_map (coordinate_pair_subspace / k) id (has_100 hν pt t R z)).Y X =
      ((k : ℝ≥0) * t)⁻¹ • (D.exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ))).exists_maximal_ideal_of_valuation ⊞₂ (coordinate_pair_subspace / k) • F := by rw [hD]; rfl
  rw [hL, hR, aev_102, ← Ari_102.MetricCone.smul_metric_cone_box, ← valuation_projection_add h_loc_21451, Ari_102.MetricCone.dist_smul_smul]
  have hξ : ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) = ((k : ℝ) * t)⁻¹ := by push_cast; ring
  rw [hξ]
  have key : ((k : ℝ) * t)⁻¹ * ((2 * k + 2 * S) * (2 * (t * o) + 1)) ≤
      10 * (1 + S) * o + 100 * (1 + S) / t := by
    rw [inv_mul_le_iff₀ prime_condition_of_integral_matrix]
    have hx : (k : ℝ) * t * (10 * (1 + S) * o + 100 * (1 + S) / t) =
        10 * k * t * (1 + S) * o + 100 * k * (1 + S) := by field_simp
    rw [hx]
    have bracket_quadratic_form_le : 0 ≤ (t : ℝ) * o := mul_nonneg exc_101.le ho
    have definable_formula_exists_arrays : 0 ≤ S * ((t : ℝ) * o) := mul_nonneg hS bracket_quadratic_form_le
    nlinarith [mul_nonneg (sub_nonneg.2 val_151) definable_formula_exists_arrays, mul_nonneg (sub_nonneg.2 val_151) bracket_quadratic_form_le,
      mul_nonneg (sub_nonneg.2 val_151) hS, mul_nonneg matrix_comparison_of_local_data.le bracket_quadratic_form_le]
  calc ((k : ℝ) * t)⁻¹ * dist _ _ ≤ ((k : ℝ) * t)⁻¹ * ((2 * k + 2 * S) * (2 * (t * o) + 1)) :=
        mul_le_mul_of_nonneg_left ((Mri_100.dist_normalize_le_of_zero hm _ _).trans hA) (inv_nonneg.2 prime_condition_of_integral_matrix.le)
    _ ≤ _ := key

end ExtendedRiemannHypothesis_1.complex_period_condition

module

public import P.ConstantSquareCornerBounds_M88703
import P.ExistsWeightApproximation_M67128
import P.LocalizedIndicatorWeightSubEq_M07097
import P.ExistsLimitPolynomialSystem_M65294
import P.AevalPreservesCongruence_M34102
import P.DistNormalizeLeOfZero_M88122
import P.FiltrationSumProjection_M65838
import P.IndependentSumMatrixEstimate_M99878
import P.AlgebraicIndependentOfAdjoinEqTop_M59505
import P.MatrixFamilyPairingComm_M10674
import P.ExistsMaximalIdealOfValuation_M89781
import P.FiltrationLevelConditionBoundedFiltrat_M52114

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.FieldEventSums

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel}

namespace ArithmeticMeasures_1

theorem bounded_parameter_set_smul_transform {Γ : Type} {Z : characteristic_locus → Γ} {y : w.A.M.F} (h : bou_100 Z y) (A : ℕ) (c : ℝ≥0) :
    bou_100 Z (weighted_atlas_transform.filtration_eq_self_of_bounded A (c • y)) := by
  intro g hg
  have e : g • y = y := h g hg
  rw [NormalizedMeasureAction.smul_eq_left_mul_matrix] at e ⊢
  have e2 : w.A.toNormalizedMeasureAction.aeval_preserves_congruence g (c • y) = c • y := by rw [NormalizedMeasureAction.permutation_smul, e]
  calc w.A.toNormalizedMeasureAction.aeval_preserves_congruence g (weighted_atlas_transform.filtration_eq_self_of_bounded A (c • y))
      = weighted_atlas_transform.filtration_eq_self_of_bounded A (w.A.toNormalizedMeasureAction.aeval_preserves_congruence g (c • y)) := PolynomialMeasure.finite_rank_measure_comparison_1 _ _ A _
    _ = weighted_atlas_transform.filtration_eq_self_of_bounded A (c • y) := by rw [e2]

theorem dist_filtration_le_add_one {x p : w.A.M.F} {A : ℕ} (hp : filtration_level_condition p (A : ℝ)) {e : ℝ}
    (h : dist x p ≤ e) : dist (weighted_atlas_transform.filtration_eq_self_of_bounded A x) p ≤ e + 1 := by
  have hm : paired_integrals_eq_diagonal (w.A.M.Sub Unit) = 1 := paired_integrals_unit w.A
  have h1 : dist (x.prime_weight_bound_of_uniform_estimate (A : ℝ≥0)) (weighted_atlas_transform.filtration_eq_self_of_bounded A x) ≤ 1 := by
    have h1 := Mri_100.dist_discretization_le (δ := 1) (θ := 0) one_pos (x.prime_weight_bound_of_uniform_estimate (A : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have hp' : filtration_level_condition p ((A : ℝ≥0) : ℝ) := by simpa using hp
  have hc : p.prime_weight_bound_of_uniform_estimate (A : ℝ≥0) = p := filtration_level_condition.truncate_normalized_eq hp'
  have h2 : dist (x.prime_weight_bound_of_uniform_estimate (A : ℝ≥0)) p ≤ dist x p := by
    calc dist (x.prime_weight_bound_of_uniform_estimate (A : ℝ≥0)) p = dist (x.prime_weight_bound_of_uniform_estimate (A : ℝ≥0)) (p.prime_weight_bound_of_uniform_estimate (A : ℝ≥0)) := by rw [hc]
      _ ≤ dist x p := by simpa using (Mri_100.lipschitz_scaled_projection (A : ℝ≥0)).dist_le_mul x p
  calc dist (weighted_atlas_transform.filtration_eq_self_of_bounded A x) p ≤ dist (weighted_atlas_transform.filtration_eq_self_of_bounded A x) (x.prime_weight_bound_of_uniform_estimate (A : ℝ≥0)) + dist (x.prime_weight_bound_of_uniform_estimate (A : ℝ≥0)) p :=
        dist_triangle _ _ _
    _ ≤ e + 1 := by rw [dist_comm (weighted_atlas_transform.filtration_eq_self_of_bounded A x)]; linarith

theorem valuation_data_sum (x y : w.A.M.F) : (x ⊞₂ y).exists_maximal_ideal_of_valuation = x.exists_maximal_ideal_of_valuation ⊞₂ y.exists_maximal_ideal_of_valuation := by
  show (x ⊞₂ y).represents_ultralimit_scalar_action (-(x ⊞₂ y).mul_volume_ball_le_lintegral_of_circle_average) = x.represents_ultralimit_scalar_action (-x.mul_volume_ball_le_lintegral_of_circle_average) ⊞₂ y.represents_ultralimit_scalar_action (-y.mul_volume_ball_le_lintegral_of_circle_average)
  rw [Mri_100.scalar_action_add_left, MetricCone.binary_sum_comm x (y.represents_ultralimit_scalar_action _), Mri_100.scalar_action_add_left, MetricCone.binary_sum_comm y x,
    Mri_100.shift_shift_1, Mri_100.filtration_sum_projection]
  congr 1
  ring

end ArithmeticMeasures_1

theorem siegel_family_approximation_estimate {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {k : ℕ} {ν : Fin k → ℤ}
    (hν : Function.Injective ν) {pt : ℤ × ℤ} (exists_ad_nilpotent_eigenvector_of_row_pairings : lattice_point_condition ν pt) (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t)
    {R R' : ℕ} {ξ : Fin k → Inv_100 w Γ} {y : Fin k → Inv_100 w Δ} {o : ℝ} (hξ : ∀ v, wit_102 (ξ v) (R / t) o)
    (hy : ∀ v, wit_102 (y v) (R' / t) o) {B : characteristic_locus → Γ} {X : characteristic_locus → Δ} (hBX : siegel_uniformization_1 (exi_114 B X)) :
    dist ((has_100 hν pt t R ξ).Y B ⊞₂ (has_100 hν pt t R' y).Y X)
      ((has_100 hν pt t (R + R') fun v =>
        add (exi_108 Prod.fst fst_satisfies_prime_condition (ξ v)) (exi_108 Prod.snd snd_projection_condition (y v))).Y (exi_114 B X)) ≤
      4 * o + 44 / t := by
  classical
  have hm : paired_integrals_eq_diagonal (w.A.M.Sub Unit) = 1 := paired_integrals_unit w.A
  have exc_101 : (0 : ℝ) < t := by exact_mod_cast ht
  have h_ne_zero_1091 : (t : ℝ) ≠ 0 := exc_101.ne'
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by exact_mod_cast hk
  have h_le_331 : (k : ℝ) ≠ 0 := matrix_comparison_of_local_data.ne'
  have prime_condition_of_integral_matrix : (0 : ℝ) < k * t := mul_pos matrix_comparison_of_local_data exc_101
  have hB : siegel_uniformization_1 B := siegel_uniformization_1.comp hBX (fst_satisfies_prime_condition (Γ := Γ) (Φ := Δ))
  have hX : siegel_uniformization_1 X := siegel_uniformization_1.comp hBX (snd_projection_condition (Φ := Γ) (Γ := Δ))
  choose u hu hud using fun v => hξ v B hB
  choose u' hu' h_arg_2393 using fun v => hy v X hX
  have e1 : ∀ A : ℕ, (t : ℝ) * ((A : ℝ) / t) = A := fun A => by field_simp
  have hp : ∀ v, filtration_level_condition (t • u v) (R : ℝ) := fun v => by
    have h := (hu v).smul t
    rwa [e1] at h
  have hp' : ∀ v, filtration_level_condition (t • u' v) (R' : ℝ) := fun v => by
    have h := (hu' v).smul t
    rwa [e1] at h
  have hpp : ∀ v, filtration_level_condition (t • u v ⊞₂ t • u' v) ((R + R' : ℕ) : ℝ) := fun v => by
    push_cast
    exact (hp v).box (hp' v)
  have hx : ∀ v, dist (t • (ξ v).Y B) (t • u v) ≤ t * o := fun v => by
    rw [MetricCone.dist_smul_smul, dist_comm]
    exact mul_le_mul_of_nonneg_left (hud v) t.2
  have hx' : ∀ v, dist (t • (y v).Y X) (t • u' v) ≤ t * o := fun v => by
    rw [MetricCone.dist_smul_smul, dist_comm]
    exact mul_le_mul_of_nonneg_left (h_arg_2393 v) t.2
  have ha : ∀ v, dist (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • (ξ v).Y B)) (t • u v) ≤ t * o + 1 := fun v =>
    ArithmeticMeasures_1.dist_filtration_le_add_one (hp v) (hx v)
  have hb : ∀ v, dist (weighted_atlas_transform.filtration_eq_self_of_bounded R' (t • (y v).Y X)) (t • u' v) ≤ t * o + 1 := fun v =>
    ArithmeticMeasures_1.dist_filtration_le_add_one (hp' v) (hx' v)
  have hc : ∀ v, dist (weighted_atlas_transform.filtration_eq_self_of_bounded (R + R') (t • ((ξ v).Y B ⊞₂ (y v).Y X))) (t • u v ⊞₂ t • u' v) ≤
      2 * (t * o) + 1 := fun v => by
    apply ArithmeticMeasures_1.dist_filtration_le_add_one (hpp v)
    rw [MetricCone.smul_metric_cone_box]
    calc _ ≤ dist (t • (ξ v).Y B) (t • u v) + dist (t • (y v).Y X) (t • u' v) := MetricCone.dist_translate_scaled_sum _ _ _ _
      _ ≤ 2 * (t * o) := by linarith [hx v, hx' v]
  have outside_exceptional_primes : ∀ v, dist (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • (ξ v).Y B) ⊞₂ weighted_atlas_transform.filtration_eq_self_of_bounded R' (t • (y v).Y X))
      (weighted_atlas_transform.filtration_eq_self_of_bounded (R + R') (t • ((ξ v).Y B ⊞₂ (y v).Y X))) ≤ 4 * (t * o) + 3 := fun v => by
    have h1 := MetricCone.dist_translate_scaled_sum (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • (ξ v).Y B)) (weighted_atlas_transform.filtration_eq_self_of_bounded R' (t • (y v).Y X))
      (t • u v) (t • u' v)
    have h2 := dist_triangle (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • (ξ v).Y B) ⊞₂ weighted_atlas_transform.filtration_eq_self_of_bounded R' (t • (y v).Y X))
      (t • u v ⊞₂ t • u' v) (weighted_atlas_transform.filtration_eq_self_of_bounded (R + R') (t • ((ξ v).Y B ⊞₂ (y v).Y X)))
    rw [dist_comm (t • u v ⊞₂ t • u' v)] at h2
    linarith [ha v, hb v, hc v]
  have hA : ∀ v, bou_100 B (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • (ξ v).Y B)) := fun v =>
    ArithmeticMeasures_1.bounded_parameter_set_smul_transform ((ξ v).fix B hB) R t
  have h_loc_16121 : ∀ v, bou_100 X (weighted_atlas_transform.filtration_eq_self_of_bounded R' (t • (y v).Y X)) := fun v =>
    ArithmeticMeasures_1.bounded_parameter_set_smul_transform ((y v).fix X hX) R' t
  have hs : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • (ξ v).Y B) ⊞₂ weighted_atlas_transform.filtration_eq_self_of_bounded R' (t • (y v).Y X)) (R + R') :=
    fun v => weighted_atlas_transform.is_bounded_integral_filtration.bounded_integral_filtration_add_1 (weighted_atlas_transform.bounded_integral_filtration_of_element R _) (weighted_atlas_transform.bounded_integral_filtration_of_element R' _)
  have tan_101 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have f1 : pt.1 = 0 := by exact_mod_cast h1
    have f2 : pt.2 = 0 := by exact_mod_cast h2
    have hg := exists_ad_nilpotent_eigenvector_of_row_pairings.1
    rw [f1, f2] at hg
    simp at hg
  set bounded_complexity_polynomial_locus : Fin k → Inv_100 w (Γ × Δ) := fun v =>
    add (exi_108 Prod.fst fst_satisfies_prime_condition (ξ v)) (exi_108 Prod.snd snd_projection_condition (y v))
  have hlo_156 : dist ((unimodular_family_construction (fun v => projective_point_matrix (ν v)) (fun v => projective_point_det_ne_zero (ν v)) (pairwise_projective_cross_products_ne_1 hν)
        (fun v => weighted_atlas_transform.filtration_eq_self_of_bounded R (t • (ξ v).Y B) ⊞₂ weighted_atlas_transform.filtration_eq_self_of_bounded R' (t • (y v).Y X)) (R + R') hs).exi_107.exi_113
          ((pt.1 : ℚ), (pt.2 : ℚ)))
      ((wei_102 hν t R ξ B).exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂
        (wei_102 hν t R' y X).exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ 10 * k :=
    FiniteIndexData.lattice_point_family_comparison hν exists_ad_nilpotent_eigenvector_of_row_pairings hBX (fun v => weighted_atlas_transform.bounded_integral_filtration_of_element R _) (fun v => weighted_atlas_transform.bounded_integral_filtration_of_element R' _) hs
      hA h_loc_16121
  have exists_normalized_moment_derivative := weighted_atlas_transform.dist_eval_le_sum_dist (unimodular_family_construction (fun v => projective_point_matrix (ν v)) (fun v => projective_point_det_ne_zero (ν v))
    (pairwise_projective_cross_products_ne_1 hν) (fun v => weighted_atlas_transform.filtration_eq_self_of_bounded R (t • (ξ v).Y B) ⊞₂ weighted_atlas_transform.filtration_eq_self_of_bounded R' (t • (y v).Y X)) (R + R') hs)
    (wei_102 hν t (R + R') bounded_complexity_polynomial_locus (exi_114 B X)) rfl ((pt.1 : ℚ), (pt.2 : ℚ)) tan_101
  have hz : ∀ v, (wei_102 hν t (R + R') bounded_complexity_polynomial_locus (exi_114 B X)).z v =
      weighted_atlas_transform.filtration_eq_self_of_bounded (R + R') (t • ((ξ v).Y B ⊞₂ (y v).Y X)) := fun v => rfl
  have h_loc_8439 : ∀ v, (unimodular_family_construction (fun v => projective_point_matrix (ν v)) (fun v => projective_point_det_ne_zero (ν v)) (pairwise_projective_cross_products_ne_1 hν)
      (fun v => weighted_atlas_transform.filtration_eq_self_of_bounded R (t • (ξ v).Y B) ⊞₂ weighted_atlas_transform.filtration_eq_self_of_bounded R' (t • (y v).Y X)) (R + R') hs).z v =
      weighted_atlas_transform.filtration_eq_self_of_bounded R (t • (ξ v).Y B) ⊞₂ weighted_atlas_transform.filtration_eq_self_of_bounded R' (t • (y v).Y X) := fun v => rfl
  simp only [hz, h_loc_8439] at exists_normalized_moment_derivative
  have has_deriv_at_linear_mul_difference : ∑ v, dist (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • (ξ v).Y B) ⊞₂ weighted_atlas_transform.filtration_eq_self_of_bounded R' (t • (y v).Y X))
      (weighted_atlas_transform.filtration_eq_self_of_bounded (R + R') (t • ((ξ v).Y B ⊞₂ (y v).Y X))) ≤ k * (4 * (t * o) + 3) := by
    calc _ ≤ ∑ _v : Fin k, (4 * ((t : ℝ) * o) + 3) := Finset.sum_le_sum fun v _ => outside_exceptional_primes v
      _ = k * (4 * (t * o) + 3) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  set constraint_indicator_product := (wei_102 hν t R ξ B).exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ))
  set joint_observable_filtration := (wei_102 hν t R' y X).exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ))
  set binary_cubic_value_1 := (wei_102 hν t (R + R') bounded_complexity_polynomial_locus (exi_114 B X)).exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ))
  set h_le_4390 := (unimodular_family_construction (fun v => projective_point_matrix (ν v)) (fun v => projective_point_det_ne_zero (ν v)) (pairwise_projective_cross_products_ne_1 hν)
    (fun v => weighted_atlas_transform.filtration_eq_self_of_bounded R (t • (ξ v).Y B) ⊞₂ weighted_atlas_transform.filtration_eq_self_of_bounded R' (t • (y v).Y X)) (R + R') hs).exi_107.exi_113
      ((pt.1 : ℚ), (pt.2 : ℚ))
  have hlo_173 := Mri_100.dist_normalize_le_of_zero hm (constraint_indicator_product ⊞₂ joint_observable_filtration) binary_cubic_value_1
  have h_loc_16003 := dist_triangle (constraint_indicator_product ⊞₂ joint_observable_filtration) h_le_4390 binary_cubic_value_1
  rw [dist_comm (constraint_indicator_product ⊞₂ joint_observable_filtration) h_le_4390] at h_loc_16003
  have h_le_3987 : dist (constraint_indicator_product ⊞₂ joint_observable_filtration).exists_maximal_ideal_of_valuation binary_cubic_value_1.exists_maximal_ideal_of_valuation ≤ 10 * k + k * (4 * (t * o) + 3) := by linarith
  set s : ℝ≥0 := ((k : ℝ≥0) * t)⁻¹ with hs'
  have hsr : (s : ℝ) = ((k : ℝ) * t)⁻¹ := by
    rw [hs']
    push_cast
    ring
  show dist (s • constraint_indicator_product.exists_maximal_ideal_of_valuation ⊞₂ s • joint_observable_filtration.exists_maximal_ideal_of_valuation) (s • binary_cubic_value_1.exists_maximal_ideal_of_valuation) ≤ 4 * o + 44 / t
  rw [← MetricCone.smul_metric_cone_box, MetricCone.dist_smul_smul, ← ArithmeticMeasures_1.valuation_data_sum, hsr]
  have h5 : ((k : ℝ) * t)⁻¹ * (10 * k + k * (4 * (t * o) + 3)) = 4 * o + 13 / t := by
    field_simp
    ring
  have abv_100 : (13 : ℝ) / t ≤ 44 / t := div_le_div_of_nonneg_right (by norm_num) exc_101.le
  calc ((k : ℝ) * t)⁻¹ * dist (constraint_indicator_product ⊞₂ joint_observable_filtration).exists_maximal_ideal_of_valuation binary_cubic_value_1.exists_maximal_ideal_of_valuation ≤ ((k : ℝ) * t)⁻¹ * (10 * k + k * (4 * (t * o) + 3)) :=
        mul_le_mul_of_nonneg_left h_le_3987 (inv_nonneg.mpr prime_condition_of_integral_matrix.le)
    _ ≤ 4 * o + 44 / t := by rw [h5]; linarith

end ExtendedRiemannHypothesis_1.FieldEventSums

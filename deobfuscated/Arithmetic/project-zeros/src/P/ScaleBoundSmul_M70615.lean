module

public import P.ExistsBoundAfterMatrixMap_M59365
import P.ExistsWeightApproximation_M67128
import P.LocalizedIndicatorWeightSubEq_M07097
import P.DistNormalizeLeOfZero_M88122
import P.IndependentSumMatrixEstimate_M99878
import P.AlgebraicIndependentOfAdjoinEqTop_M59505
import P.MatrixFamilyPairingComm_M10674
import P.ExistsMaximalIdealOfValuation_M89781

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.MatrixMeasure_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone
open FiniteIndexData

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

theorem smul_filtration_size_le {y u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ} (h_loc_4634 : R ≤ R') {o : ℝ}
    (hu : filtration_level_condition u (R / t)) (hud : dist u y ≤ o) :
    dist (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • y)) (weighted_atlas_transform.filtration_eq_self_of_bounded R' (t • y)) ≤ 2 * (t * o) + 2 := by
  have hm : paired_integrals_eq_diagonal (w.A.M.Sub Unit) = 1 := paired_integrals_unit w.A
  have hxu : dist (t • y) (t • u) ≤ t * o := by
    rw [Ari_102.MetricCone.dist_smul_smul, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have projection_relations_vanish : dist ((t • y).prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • y)) ≤ 1 := by
    have h1 := Mri_100.dist_discretization_le (δ := 1) (θ := 0) one_pos ((t • y).prime_weight_bound_of_uniform_estimate (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have h_loc_7085 : dist ((t • y).prime_weight_bound_of_uniform_estimate (R' : ℝ≥0)) (weighted_atlas_transform.filtration_eq_self_of_bounded R' (t • y)) ≤ 1 := by
    have h1 := Mri_100.dist_discretization_le (δ := 1) (θ := 0) one_pos ((t • y).prime_weight_bound_of_uniform_estimate (R' : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 : dist ((t • y).prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (Mri_100.lipschitz_scaled_projection (R : ℝ≥0)).dist_le_mul (t • y) (t • u)
    rw [scale_bound_smul ht le_rfl hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have c2 : dist ((t • y).prime_weight_bound_of_uniform_estimate (R' : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (Mri_100.lipschitz_scaled_projection (R' : ℝ≥0)).dist_le_mul (t • y) (t • u)
    rw [scale_bound_smul ht h_loc_4634 hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have cc : dist ((t • y).prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) ((t • y).prime_weight_bound_of_uniform_estimate (R' : ℝ≥0)) ≤ 2 * (t * o) := by
    have := dist_triangle ((t • y).prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) (t • u) ((t • y).prime_weight_bound_of_uniform_estimate (R' : ℝ≥0))
    rw [dist_comm (t • u)] at this
    linarith
  have h4 := dist_triangle4 (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • y)) ((t • y).prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) ((t • y).prime_weight_bound_of_uniform_estimate (R' : ℝ≥0))
    (weighted_atlas_transform.filtration_eq_self_of_bounded R' (t • y))
  linarith [dist_comm (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • y)) ((t • y).prime_weight_bound_of_uniform_estimate (R : ℝ≥0))]

theorem finite_family_filtration_bound {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {pt : ℤ × ℤ} (exists_ad_nilpotent_eigenvector_of_row_pairings : lattice_point_condition ν pt) (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ} (h_loc_4634 : R ≤ R')
    (z : Fin k → Inv_100 w Γ) {o : ℝ} (hz : ∀ v, wit_102 (z v) (R / t) o) :
    SquareCornerBounds (has_100 hν pt t R z) (has_100 hν pt t R' z) (4 * o + 4 / t) := by
  classical
  intro X hX
  have hm : paired_integrals_eq_diagonal (w.A.M.Sub Unit) = 1 := paired_integrals_unit w.A
  have exc_101 : (0 : ℝ) < t := by exact_mod_cast ht
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by exact_mod_cast hk
  have prime_condition_of_integral_matrix : (0 : ℝ) < k * t := mul_pos matrix_comparison_of_local_data exc_101
  have hu0 : ∀ v, ∃ u : w.A.M.F, filtration_level_condition u (R / t) ∧ dist u ((z v).Y X) ≤ o := fun v => hz v X hX
  choose u hu hud using hu0
  have ho : 0 ≤ o := le_trans dist_nonneg (hud ⟨0, hk⟩)
  have outside_exceptional_primes : ∀ v, dist (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • (z v).Y X)) (weighted_atlas_transform.filtration_eq_self_of_bounded R' (t • (z v).Y X)) ≤
      2 * (t * o) + 2 := fun v => smul_filtration_size_le ht h_loc_4634 (hu v) (hud v)
  obtain ⟨hg, -⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings
  have tan_101 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    rw [e1, e2] at hg
    norm_num at hg
  obtain ⟨D, hD⟩ : ∃ D, D = wei_102 hν t R z X := ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D', D' = wei_102 hν t R' z X := ⟨_, rfl⟩
  have hgg : D.g = D'.g := by rw [hD, hD']; rfl
  have h_loc_5154 : ∀ v, D.z v = weighted_atlas_transform.filtration_eq_self_of_bounded R (t • (z v).Y X) := fun v => by rw [hD]; rfl
  have h_loc_18643 : ∀ v, D'.z v = weighted_atlas_transform.filtration_eq_self_of_bounded R' (t • (z v).Y X) := fun v => by rw [hD']; rfl
  have exists_normalized_moment_derivative := weighted_atlas_transform.dist_eval_le_sum_dist D D' hgg _ tan_101
  have has_deriv_at_linear_mul_difference : ∑ v, dist (D.z v) (D'.z v) ≤ k * (2 * (t * o) + 2) := by
    calc _ ≤ ∑ _v : Fin k, (2 * ((t : ℝ) * o) + 2) :=
          Finset.sum_le_sum fun v _ => by rw [h_loc_5154, h_loc_18643]; exact outside_exceptional_primes v
      _ = k * (2 * (t * o) + 2) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hlo_173 := Mri_100.dist_normalize_le_of_zero hm (D.exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ))) (D'.exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ)))
  have hY : ∀ (Rx : ℕ) (transform_bivariate : weighted_atlas_transform.Data_1 w.A.M k), transform_bivariate = wei_102 hν t Rx z X →
      (has_100 hν pt t Rx z).Y X = ((k : ℝ≥0) * t)⁻¹ • (transform_bivariate.exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ))).exists_maximal_ideal_of_valuation := by
    intro Rx transform_bivariate h
    rw [h]
    rfl
  rw [hY R D hD, hY R' D' hD', Ari_102.MetricCone.dist_smul_smul]
  have h_mem_1479 : ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) = ((k : ℝ) * t)⁻¹ := by
    push_cast
    ring
  have h5 : ((k : ℝ) * t)⁻¹ * (k * (2 * (t * o) + 2)) = 2 * o + 2 / t := by
    field_simp
  have abv_100 : (2 : ℝ) / t ≤ 4 / t := div_le_div_of_nonneg_right (by norm_num) exc_101.le
  rw [h_mem_1479]
  calc ((k : ℝ) * t)⁻¹ * dist _ _ ≤ ((k : ℝ) * t)⁻¹ * (k * (2 * (t * o) + 2)) :=
        mul_le_mul_of_nonneg_left (hlo_173.trans (exists_normalized_moment_derivative.trans has_deriv_at_linear_mul_difference)) (inv_nonneg.mpr prime_condition_of_integral_matrix.le)
    _ ≤ 4 * o + 4 / t := by rw [h5]; linarith

end ExtendedRiemannHypothesis_1.MatrixMeasure_1

module

public import P.IntegralBlockFormInjective_M84051
public import P.Core_M77016
import P.DataReindexShift_M26028
import P.LocalizedIndicatorWeightSubEq_M07097
import P.ExistsBoundedLocalIdealExpansion_M19127
import P.DistNormalizeLeOfZero_M88122

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition
open MetricCone

variable {M : Fin_101.{0} ℚ} {a c : ℕ}

private theorem integral_size_le_of_bounded (hM : M.paired_integrals_eq_diagonal = 1) {z : M.F} {ρ : ℕ} (h : weighted_atlas_transform.is_bounded_integral_filtration z ρ) : MetricCone.isi_100 z ≤ ρ := by
  obtain ⟨-, low, high⟩ := scale_radius_one_iff.2 h
  have sq := Mri_100.filtration_square_le low high
  rw [show Ari_102.paired_integrals_eq_diagonal (M.Sub Unit) = 1 from hM, mul_one] at sq
  exact (pow_le_pow_iff_left₀ (matrix_norm_nonneg z) (Nat.cast_nonneg ρ) two_ne_zero).1 sq

def exists_admissible_scale_index (ha : 0 < a) (hac : a < c) (z : Fin 4 → M.F) (ρ : Fin 4 → ℕ) (h : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z v) (ρ v)) :
    weighted_atlas_transform.Data_1 M 4 where
  g := ![!![1, 0; 0, 1], !![-1, 1; 1, 0], !![0, 1; 1, 0], !![(c : ℚ), -(a : ℚ); 0, 1]]
  det v := by fin_cases v <;> simp [Matrix.det_fin_two, (ha.trans hac).ne']
  exists_uniform_weight_relation v w h := by
    fin_cases v <;> fin_cases w <;> simp [ha.ne', hac.ne, hac.ne', (ha.trans hac).ne', @eq_comm ℚ 0] at h ⊢
  z := z
  R := ρ
  int := h

variable (ha : 0 < a) (hac : a < c)

theorem local_matrix_at_zero (z : Fin 4 → M.F) (ρ h) : (fun v => (exists_admissible_scale_index ha hac z ρ h).g v 0) =
    ![![1, 0], ![-1, 1], ![0, 1], ![(c : ℚ), -(a : ℚ)]] := by
  funext v
  fin_cases v <;> rfl

theorem uniform_criterion_one_neg_one (z : Fin 4 → M.F) (ρ h) : (exists_admissible_scale_index ha hac z ρ h).uniform_polynomial_criterion (1, -1) := by
  refine ⟨by simp, fun v => ?_⟩
  have : (0 : ℚ) < c + a := by positivity
  fin_cases v <;> simp [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, exists_admissible_scale_index, this.ne']

theorem affine_pair_norm_bound (hM : M.paired_integrals_eq_diagonal = 1) {z₀ z₁ sum_imaginary_smul_eq y : M.F} (ρ) (h : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (![z₀, z₁, sum_imaginary_smul_eq, y] v) (ρ v)) :
    MetricCone.isi_100 ((exists_admissible_scale_index ha hac _ ρ h).exi_113 (1, -1)) ≤
      MetricCone.isi_100 (affine_pair_value hM (integral_block_form ℚ) ![z₀, z₁, sum_imaginary_smul_eq] (0, 1)) + MetricCone.isi_100 y := by
  have p0 : ((1, -1) : ℚ × ℚ) ≠ 0 := by simp
  have bounded_integral_filtration_at_three : ∀ v : Fin 3, weighted_atlas_transform.is_bounded_integral_filtration (![z₀, z₁, sum_imaginary_smul_eq] v) (ρ v.castSucc) := fun v => by
    fin_cases v
    exacts [h 0, h 1, h 2]
  have bounded_integral_filtration_1 : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (![z₀, z₁, sum_imaginary_smul_eq, 0] v) (ρ v) := fun v => by
    fin_cases v
    exacts [h 0, h 1, h 2, weighted_atlas_transform.is_bounded_integral_filtration.exists_bounded_local_ideal_expansion.mono (Nat.zero_le _)]
  obtain ⟨D, hg, hz, -⟩ := exists_projective_data (integral_block_form_injective (K := ℚ)) bounded_integral_filtration_at_three
  have drop : (exists_admissible_scale_index ha hac _ ρ bounded_integral_filtration_1).exi_107.exi_113 (1, -1) = D.exi_107.exi_113 (1, -1) := by
    have e := weighted_atlas_transform.data_reindex_shift D (exists_admissible_scale_index ha hac _ ρ bounded_integral_filtration_1) Fin.castSuccEmb 0 (fun v => ?_) (fun v => ?_) (fun w hw => ?_)
      (1, -1) 1 one_ne_zero
    · simpa using e
    · refine ⟨![1, -1, 1] v, funext fun j => ?_⟩
      rw [hg]
      fin_cases v <;> fin_cases j <;> simp [exists_admissible_scale_index, integral_block_form, weighted_atlas_transform.projective_point_matrix]
    · rw [hz]
      fin_cases v <;> simp [exists_admissible_scale_index]
    · fin_cases w
      exacts [absurd ⟨0, rfl⟩ hw, absurd ⟨1, rfl⟩ hw, absurd ⟨2, rfl⟩ hw, rfl]
  have three : MetricCone.isi_100 (D.exi_107.exi_113 (1, -1)) = MetricCone.isi_100 (affine_pair_value hM (integral_block_form ℚ) ![z₀, z₁, sum_imaginary_smul_eq] (0, 1)) := by
    have e : affine_pair_value hM (integral_block_form ℚ) D.z (1, -1) = D.exi_107.exi_113 (1, -1) := affine_pair_value_eq hM D _ (fun v => ⟨1, by rw [hg, one_smul]⟩) p0
    rw [← e, hz]
    exact affine_pair_metric_cone_identity hM integral_block_form_injective (fun v => ⟨_, bounded_integral_filtration_at_three v⟩) p0 (by simp)
  have exists_eval_growth_lipschitz := weighted_atlas_transform.dist_eval_le_sum_dist (exists_admissible_scale_index ha hac _ ρ h) (exists_admissible_scale_index ha hac _ ρ bounded_integral_filtration_1) rfl (1, -1) p0
  rw [drop, weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion _ (uniform_criterion_one_neg_one ha hac _ ρ h)] at exists_eval_growth_lipschitz
  have sum : ∑ v, dist (![z₀, z₁, sum_imaginary_smul_eq, y] v) (![z₀, z₁, sum_imaginary_smul_eq, 0] v) = MetricCone.isi_100 y := by
    simp [Fin.sum_univ_four, MetricCone.isi_100]
  rw [← three, add_comm, ← sum]
  exact (dist_triangle _ _ _).trans (add_le_add_left exists_eval_growth_lipschitz _)

theorem exceptional_fiber_weight_bound (z : Fin 4 → M.F) (ρ h) :
    weighted_atlas_transform.is_bounded_integral_filtration ((exists_admissible_scale_index ha hac z ρ h).exi_113 (1, -1)) (∑ v, ρ v) :=
  weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion _ (uniform_criterion_one_neg_one ha hac z ρ h) ▸ (exists_admissible_scale_index ha hac z ρ h).integral_filtration_at_infty (by simp)

theorem finite_place_degree_estimate {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} (valuation_polynomial_data : d.prime_measure_condition_10 C) {a b c : ℕ}
    (h : 0 < a ∧ a ≤ b ∧ a + b = c ∧ Nat.Coprime a b) {z₀ z₁ sum_imaginary_smul_eq y : A.M.F} {ρ₀ ρ₁ : ℕ} (h_le_1312 : 1 ≤ ρ₀) (h_le_7006 : 1 ≤ ρ₁)
    (fin : ∀ v, A.type_a_weight_parity_condition (![z₀, z₁, sum_imaginary_smul_eq, y] v)) (int : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (![z₀, z₁, sum_imaginary_smul_eq, y] v) (![ρ₀, ρ₀, ρ₀, ρ₁] v))
    (ν : DenseRationalPlaceSystem.LocalDivisorSpaces A) : ∃ h' : A.M.F, A.type_a_weight_parity_condition h' ∧ weighted_atlas_transform.is_bounded_integral_filtration h' (3 * ρ₀ + ρ₁) ∧
      MetricCone.isi_100 h'.exists_maximal_ideal_of_valuation ≤ (3 * ρ₀ + ρ₁ : ℕ) ∧ ((∀ ℓ ∈ ν.supp, ¬ (ℓ : ℕ) ∣ a * b * c * (a + c)) →
      -d.local_divisor_weight ν y + A.local_exponent_sum_sub_correction a y z₀ + A.local_exponent_sum_sub_correction b y z₁ + A.local_exponent_sum_sub_correction c y sum_imaginary_smul_eq + d.leading_derivative_estimate y z₀ ρ₁ ρ₀ (c / a) ≤
        Real.log c * (MetricCone.isi_100 y.exists_maximal_ideal_of_valuation * (MetricCone.isi_100 (affine_pair_value A.mass (integral_block_form ℚ) ![z₀, z₁, sum_imaginary_smul_eq] (0, 1)) + MetricCone.isi_100 y) +
          9 * ρ₁ ^ 2) + (d.local_divisor_weight ν z₀ + d.local_divisor_weight ν z₁ + d.local_divisor_weight ν sum_imaginary_smul_eq) - d.local_divisor_weight ν h' +
          C * (3 * ρ₀ + ρ₁ : ℕ) ^ 3 * Real.log (2 * (3 * ρ₀ + ρ₁ : ℕ))) := by
  obtain ⟨ha, hab, hc, eventually_distance_bound_of_rationality⟩ := h
  have hac : a < c := by omega
  have range : ∑ v, ![ρ₀, ρ₀, ρ₀, ρ₁] v = 3 * ρ₀ + ρ₁ := by simp [Fin.sum_univ_four]; ring
  have scaled_pair_sum := range ▸ exceptional_fiber_weight_bound ha hac _ _ int
  have exists_maximal_ideal_of_valuation := Mri_100.size_le_of_bounded_filtration (L := A.M.Sub Unit) A.mass ((exists_admissible_scale_index ha hac _ _ int).exi_113 (1, -1))
  refine ⟨_, DenseRationalPlaceSystem.weight_parity_transform _ fin _, scaled_pair_sum, exists_maximal_ideal_of_valuation.trans (integral_size_le_of_bounded A.mass scaled_pair_sum), fun hν => ?_⟩
  have ub := valuation_polynomial_data a b c (exists_admissible_scale_index ha hac _ _ int) ρ₀ ρ₁ ν ha hab hc eventually_distance_bound_of_rationality h_le_1312 h_le_7006 fin rfl (local_matrix_at_zero ha hac _ _ int) hν
  rw [show (exists_admissible_scale_index ha hac _ _ int).arithmetic_compatibility_of_three_comparisons = 3 * ρ₀ + ρ₁ from range] at ub
  have norm := mul_le_mul_of_nonneg_left (exists_maximal_ideal_of_valuation.trans (affine_pair_norm_bound ha hac A.mass _ int))
    (mul_nonneg (Real.log_natCast_nonneg c) (matrix_norm_nonneg y.exists_maximal_ideal_of_valuation))
  refine ub.trans ?_
  change _ * MetricCone.isi_100 y.exists_maximal_ideal_of_valuation * _ + _ + (d.local_divisor_weight ν z₀ + d.local_divisor_weight ν z₁ + d.local_divisor_weight ν sum_imaginary_smul_eq) - _ + _ ≤ _
  linarith

end Ari_102.number_field_zeta_condition

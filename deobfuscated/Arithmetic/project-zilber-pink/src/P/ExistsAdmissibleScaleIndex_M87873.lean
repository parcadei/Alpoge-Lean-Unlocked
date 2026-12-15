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

private theorem integral_size_le_of_bounded (hM : M.paired_integrals_eq_diagonal = 1) {z : M.F} {ρ : ℕ} (h : weighted_atlas_transform.is_bounded_integral_filtration z ρ) : MetricCone.isi_100 z ≤ ρ :=
  have m := scale_radius_one_iff.2 h
  (sq_le_sq₀ (matrix_norm_nonneg z) ρ.cast_nonneg).1 <|
    (Mri_100.filtration_square_le m.2.1 m.2.2).trans (mul_le_of_le_one_right (sq_nonneg _) hM.le)

theorem local_matrix_at_zero (z : Fin 4 → M.F) (ρ h) : (fun v => (exists_admissible_scale_index ha hac z ρ h).g v 0) =
    ![![1, 0], ![-1, 1], ![0, 1], ![(c : ℚ), -(a : ℚ)]] := by
  funext v i
  fin_cases v <;> fin_cases i <;> rfl

theorem uniform_criterion_one_neg_one (z : Fin 4 → M.F) (ρ h) : (exists_admissible_scale_index ha hac z ρ h).uniform_polynomial_criterion (1, -1) := by
  have hc : (0 : ℚ) < c + a := by positivity
  refine ⟨by simp, fun v => ?_⟩
  fin_cases v <;> (simp [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, exists_admissible_scale_index]; try linarith)

theorem affine_pair_norm_bound (hM : M.paired_integrals_eq_diagonal = 1) {z₀ z₁ sum_imaginary_smul_eq y : M.F} (ρ) (h : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (![z₀, z₁, sum_imaginary_smul_eq, y] v) (ρ v)) :
    MetricCone.isi_100 ((exists_admissible_scale_index ha hac _ ρ h).exi_113 (1, -1)) ≤
      MetricCone.isi_100 (affine_pair_value hM (integral_block_form ℚ) ![z₀, z₁, sum_imaginary_smul_eq] (0, 1)) + MetricCone.isi_100 y := by
  have h0 : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (![z₀, z₁, sum_imaginary_smul_eq, 0] v) (ρ v) := fun v => by
    fin_cases v
    exacts [h 0, h 1, h 2, weighted_atlas_transform.is_bounded_integral_filtration.exists_bounded_local_ideal_expansion.mono (Nat.zero_le _)]
  set E := exists_admissible_scale_index ha hac _ ρ h
  set E₀ := exists_admissible_scale_index ha hac _ ρ h0
  have hp : ((1 : ℚ), (-1 : ℚ)) ≠ 0 := by simp
  have exists_eval_growth_lipschitz : dist (E.exi_107.exi_113 (1, -1)) (E₀.exi_107.exi_113 (1, -1)) ≤ MetricCone.isi_100 y := by
    refine (weighted_atlas_transform.dist_eval_le_sum_dist E E₀ rfl (1, -1) hp).trans_eq ?_
    simp [Fin.sum_univ_four, E, E₀, exists_admissible_scale_index, MetricCone.isi_100]
  obtain ⟨D, hg, hz, -⟩ := exists_projective_data (integral_block_form_injective (K := ℚ)) (z := ![z₀, z₁, sum_imaginary_smul_eq])
    (ρ := fun v => ρ (Fin.castSucc v)) fun v => by
      fin_cases v
      exacts [h 0, h 1, h 2]
  have drop : E₀.exi_107.exi_113 (1, -1) = D.exi_107.exi_113 (1, -1) := by
    have := weighted_atlas_transform.data_reindex_shift D E₀ Fin.castSuccEmb 0 (fun v => ?_) (fun v => ?_) (fun w hw => ?_)
      (1, -1) 1 one_ne_zero
    · simpa [Mri_100.scalar_action_zero] using this
    · rw [hg]
      fin_cases v
      exacts [⟨1, by ext i; fin_cases i <;> simp [E₀, exists_admissible_scale_index, weighted_atlas_transform.projective_point_matrix, integral_block_form]⟩,
        ⟨-1, by ext i; fin_cases i <;> simp [E₀, exists_admissible_scale_index, weighted_atlas_transform.projective_point_matrix, integral_block_form]⟩,
        ⟨1, by ext i; fin_cases i <;> simp [E₀, exists_admissible_scale_index, weighted_atlas_transform.projective_point_matrix, integral_block_form]⟩]
    · rw [hz]
      fin_cases v <;> simp [E₀, exists_admissible_scale_index, Mri_100.scalar_action_zero]
    · fin_cases w
      exacts [(hw ⟨0, rfl⟩).elim, (hw ⟨1, rfl⟩).elim, (hw ⟨2, rfl⟩).elim, rfl]
  have integrable_continuous_kernel : ∀ v, ∃ r, weighted_atlas_transform.is_bounded_integral_filtration (![z₀, z₁, sum_imaginary_smul_eq] v) r := fun v => ⟨_, hz ▸ D.int v⟩
  have polynomial_action_on_eigenvector : ∀ {s : ℚ × ℚ}, s ≠ 0 → affine_pair_value hM (integral_block_form ℚ) ![z₀, z₁, sum_imaginary_smul_eq] s = D.exi_107.exi_113 s := fun hs => by
    rw [← hz]
    exact affine_pair_value_eq hM D (integral_block_form ℚ) (fun v => ⟨1, by rw [hg, one_smul]⟩) hs
  have sta_101 := affine_pair_metric_cone_identity hM integral_block_form_injective integrable_continuous_kernel hp (s' := (0, 1)) (by simp)
  rw [polynomial_action_on_eigenvector hp] at sta_101
  rw [← weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion _ (uniform_criterion_one_neg_one ha hac _ ρ h), ← sta_101, ← drop]
  linarith [dist_triangle (E.exi_107.exi_113 (1, -1)) (E₀.exi_107.exi_113 (1, -1)) 0,
    show MetricCone.isi_100 (E.exi_107.exi_113 (1, -1)) = dist (E.exi_107.exi_113 (1, -1)) 0 from rfl,
    show MetricCone.isi_100 (E₀.exi_107.exi_113 (1, -1)) = dist (E₀.exi_107.exi_113 (1, -1)) 0 from rfl]

theorem exceptional_fiber_weight_bound (z : Fin 4 → M.F) (ρ h) :
    weighted_atlas_transform.is_bounded_integral_filtration ((exists_admissible_scale_index ha hac z ρ h).exi_113 (1, -1)) (∑ v, ρ v) := by
  rw [← weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion _ (uniform_criterion_one_neg_one ha hac z ρ h)]
  exact weighted_atlas_transform.Data_1.integral_filtration_at_infty _ (by simp)

theorem finite_place_degree_estimate {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} (valuation_polynomial_data : d.prime_measure_condition_10 C) {a b c : ℕ}
    (h : 0 < a ∧ a ≤ b ∧ a + b = c ∧ Nat.Coprime a b) {z₀ z₁ sum_imaginary_smul_eq y : A.M.F} {ρ₀ ρ₁ : ℕ} (h_le_1312 : 1 ≤ ρ₀) (h_le_7006 : 1 ≤ ρ₁)
    (fin : ∀ v, A.type_a_weight_parity_condition (![z₀, z₁, sum_imaginary_smul_eq, y] v)) (int : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (![z₀, z₁, sum_imaginary_smul_eq, y] v) (![ρ₀, ρ₀, ρ₀, ρ₁] v))
    (ν : DenseRationalPlaceSystem.LocalDivisorSpaces A) : ∃ h' : A.M.F, A.type_a_weight_parity_condition h' ∧ weighted_atlas_transform.is_bounded_integral_filtration h' (3 * ρ₀ + ρ₁) ∧
      MetricCone.isi_100 h'.exists_maximal_ideal_of_valuation ≤ (3 * ρ₀ + ρ₁ : ℕ) ∧ ((∀ ℓ ∈ ν.supp, ¬ (ℓ : ℕ) ∣ a * b * c * (a + c)) →
      -d.local_divisor_weight ν y + A.local_exponent_sum_sub_correction a y z₀ + A.local_exponent_sum_sub_correction b y z₁ + A.local_exponent_sum_sub_correction c y sum_imaginary_smul_eq + d.leading_derivative_estimate y z₀ ρ₁ ρ₀ (c / a) ≤
        Real.log c * (MetricCone.isi_100 y.exists_maximal_ideal_of_valuation * (MetricCone.isi_100 (affine_pair_value A.mass (integral_block_form ℚ) ![z₀, z₁, sum_imaginary_smul_eq] (0, 1)) + MetricCone.isi_100 y) +
          9 * ρ₁ ^ 2) + (d.local_divisor_weight ν z₀ + d.local_divisor_weight ν z₁ + d.local_divisor_weight ν sum_imaginary_smul_eq) - d.local_divisor_weight ν h' +
          C * (3 * ρ₀ + ρ₁ : ℕ) ^ 3 * Real.log (2 * (3 * ρ₀ + ρ₁ : ℕ))) := by
  obtain ⟨ha, hab, hsum, hcop⟩ := h
  have hac : a < c := by omega
  set E := exists_admissible_scale_index ha hac _ _ int
  set h' := E.exi_113 (1, -1)
  have h_loc_4634 : E.arithmetic_compatibility_of_three_comparisons = 3 * ρ₀ + ρ₁ := by
    simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, E, exists_admissible_scale_index, Fin.sum_univ_four]
    ring
  have scaled_pair_sum : weighted_atlas_transform.is_bounded_integral_filtration h' (3 * ρ₀ + ρ₁) := by
    have := exceptional_fiber_weight_bound ha hac _ _ int
    simp only [Fin.sum_univ_four] at this
    convert this using 1
    simp
    ring
  have h_le_230 : MetricCone.isi_100 h' ≤ MetricCone.isi_100 (affine_pair_value A.mass (integral_block_form ℚ) ![z₀, z₁, sum_imaginary_smul_eq] (0, 1)) + MetricCone.isi_100 y :=
    affine_pair_norm_bound ha hac A.mass _ int
  have valuation_relation_comparison : MetricCone.isi_100 h'.exists_maximal_ideal_of_valuation ≤ MetricCone.isi_100 h' := Mri_100.size_le_of_bounded_filtration (L := A.M.Sub Unit) A.mass _
  refine ⟨h', DenseRationalPlaceSystem.weight_parity_transform E fin _, scaled_pair_sum, valuation_relation_comparison.trans (integral_size_le_of_bounded A.mass scaled_pair_sum), fun hν => ?_⟩
  have key : -d.local_divisor_weight ν y + A.local_exponent_sum_sub_correction a y z₀ + A.local_exponent_sum_sub_correction b y z₁ + A.local_exponent_sum_sub_correction c y sum_imaginary_smul_eq + d.leading_derivative_estimate y z₀ ρ₁ ρ₀ (c / a) ≤
      Real.log c * MetricCone.isi_100 y.exists_maximal_ideal_of_valuation * MetricCone.isi_100 h'.exists_maximal_ideal_of_valuation + 9 * ρ₁ ^ 2 * Real.log c +
        (d.local_divisor_weight ν z₀ + d.local_divisor_weight ν z₁ + d.local_divisor_weight ν sum_imaginary_smul_eq) - d.local_divisor_weight ν h' + C * E.arithmetic_compatibility_of_three_comparisons ^ 3 * Real.log (2 * E.arithmetic_compatibility_of_three_comparisons) :=
    valuation_polynomial_data a b c E ρ₀ ρ₁ ν ha hab hsum hcop h_le_1312 h_le_7006 fin rfl (local_matrix_at_zero ha hac _ _ _) hν
  rw [h_loc_4634] at key
  have scaled_span_pow_mul_mem : Real.log c * MetricCone.isi_100 y.exists_maximal_ideal_of_valuation * MetricCone.isi_100 h'.exists_maximal_ideal_of_valuation ≤
      Real.log c *
        (MetricCone.isi_100 y.exists_maximal_ideal_of_valuation * (MetricCone.isi_100 (affine_pair_value A.mass (integral_block_form ℚ) ![z₀, z₁, sum_imaginary_smul_eq] (0, 1)) + MetricCone.isi_100 y)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (valuation_relation_comparison.trans h_le_230) (matrix_norm_nonneg _))
      (Real.log_natCast_nonneg c)
  linarith

end Ari_102.number_field_zeta_condition

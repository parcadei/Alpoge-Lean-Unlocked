module

public import P.FiniteMeasureScaleBounds_M03453
public import P.EvalSumElimEqAlgebraMapMul_M09839

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4.LocalPrimeMeasures.WeightCutoffMeasure

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1 ExtendedRiemannHypothesis_1.CutOutInWeight_1.reindex_root_certificate

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

private theorem measurable_concatenate_intervals (P : RootEnumerationCertificate) (h η : ℝ) (j : ℕ) : Measurable (P.concatenate_intervals h η j) := by
  unfold RootEnumerationCertificate.concatenate_intervals
  refine Measurable.ite (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) ?_ measurable_const
  exact (measurable_of_countable fun z : ℤ => P j (z - 1)).comp
    (Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η))

private theorem concatenated_point_upper_bound (P : RootEnumerationCertificate) (B : ℝ≥0) (hB : ∀ j k, P j k ≤ B) (j : ℕ) (μ : ℝ) :
    P.concatenate_intervals h η j μ ≤ B := by
  unfold RootEnumerationCertificate.concatenate_intervals; split_ifs
  · exact hB _ _
  · exact zero_le

private theorem concatenate_family_bound (P : RootEnumerationCertificate) (m : ℕ) (B : ℝ≥0) (hB : ∀ j k, P j k ≤ B)
    (hanti : ∀ j k, P (j + 1) k ≤ P j k) (hz : ∀ j k, m ≤ j → P j k = 0) :
    com_125.nonnegative_function_family_bound m (P.concatenate_intervals h η) := by
  refine ⟨measurable_concatenate_intervals P h η, ⟨B, concatenated_point_upper_bound P B hB⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold RootEnumerationCertificate.concatenate_intervals; split_ifs
    · exact hanti _ _
    · exact le_refl _
  · funext μ
    simp only [RootEnumerationCertificate.concatenate_intervals, Pi.zero_apply, hz _ _ hj, ite_self]

private theorem scale_root_certificate_le_one (i j : ℕ) (k : ℤ) : matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i j k ≤ 1 := by
  unfold matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 matrix_family_prime_weight_condition.exists_integral_adjoint_separator
  have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
  split_ifs <;> first
      | exact le_refl _
      | exact zero_le
      | exact Real.toNNReal_le_one.mpr (by linarith)

private theorem scale_certificate_eq_zero_of_ge (hr : 0 < r) (i : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i j k = 0 := by
  unfold matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 matrix_family_prime_weight_condition.exists_integral_adjoint_separator
  have h0 : 1 - ((i : ℝ) + j) / r ≤ 0 := by
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    rw [sub_nonpos, le_div_iff₀ hr']
    have : (r : ℝ) ≤ j := by exact_mod_cast hj
    have : (0 : ℝ) ≤ i := by positivity
    linarith
  split_ifs <;> first
      | rfl
      | exact Real.toNNReal_eq_zero.mpr h0
      | (exfalso; omega)

private theorem scale_certificate_antitone_step (i j : ℕ) (k : ℤ) :
    matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i (j + 1) k ≤ matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i j k := by
  unfold matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 matrix_family_prime_weight_condition.exists_integral_adjoint_separator
  split_ifs <;> first
      | exact le_refl _
      | exact zero_le
      | (exfalso; omega)
      | exact Real.toNNReal_le_toNNReal (by push_cast; gcongr; linarith)

private theorem root_transform_le_one (i j : ℕ) (k : ℤ) : transform_root_certificate h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i) j k ≤ 1 := by
  unfold transform_root_certificate
  split_ifs <;> first
      | exact scale_root_certificate_le_one i j k
      | exact le_refl _
      | exact zero_le

private theorem root_field_bound_le_twice_rank (i j : ℕ) (k : ℤ) :
    coordinate_field_const h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i) j k ≤ 2 * (r : ℝ≥0) := by
  unfold coordinate_field_const
  split_ifs
  · calc (r : ℝ≥0) * matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i j k ≤ r * 1 :=
        mul_le_mul_of_nonneg_left (scale_root_certificate_le_one i j k) zero_le
      _ ≤ 2 * r := by rw [mul_one]; exact le_mul_of_one_le_left (zero_le) one_le_two
  · exact_mod_cast Nat.sub_le (2 * r) j
  · exact zero_le
  · exact zero_le

private theorem transform_eq_zero_of_ge_rank (hr : 0 < r) (i : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    transform_root_certificate h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i) j k = 0 := by
  unfold transform_root_certificate
  split_ifs <;> first
      | rfl
      | exact scale_certificate_eq_zero_of_ge hr i hj k
      | (exfalso; omega)

private theorem coordinate_eq_zero_of_ge_rank (hr : 0 < r) (i : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    coordinate_field_const h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i) j k = 0 := by
  unfold coordinate_field_const
  split_ifs <;> first
      | rfl
      | rw [scale_certificate_eq_zero_of_ge hr i hj k, mul_zero]
      | (exfalso; omega)

private theorem transform_succ_le (i j : ℕ) (k : ℤ) :
    transform_root_certificate h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i) (j + 1) k ≤ transform_root_certificate h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i) j k := by
  unfold transform_root_certificate
  split_ifs <;> first
      | exact scale_certificate_antitone_step i j k
      | exact le_refl _
      | exact zero_le
      | (exfalso; omega)

private theorem coordinate_succ_le (i j : ℕ) (k : ℤ) :
    coordinate_field_const h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i) (j + 1) k ≤ coordinate_field_const h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i) j k := by
  unfold coordinate_field_const
  split_ifs <;> first
      | exact mul_le_mul_of_nonneg_left (scale_certificate_antitone_step i j k) zero_le
      | exact le_refl _
      | exact zero_le
      | (exfalso; omega)
      | exact_mod_cast (by omega : 2 * r - (j + 1) ≤ 2 * r - j)

private theorem root_certificate_weight_le_one (i l j : ℕ) (k : ℤ) : reindex_root_certificate.root_certificate_at h η β r k₀ i l j k ≤ 1 := by
  unfold reindex_root_certificate.root_certificate_at
  refine div_le_one_of_le₀ ?_ zero_le
  calc ((coordinates_of_weight_operator β r - l : ℕ) : ℝ≥0) * transform_root_certificate h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i) j k
        + coordinate_field_const h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i) j k
      ≤ ((coordinates_of_weight_operator β r - l : ℕ) : ℝ≥0) * 1 + 2 * (r : ℝ≥0) :=
        add_le_add (mul_le_mul_of_nonneg_left (root_transform_le_one i j k) zero_le) (root_field_bound_le_twice_rank i j k)
    _ = ((coordinates_of_weight_operator β r - l : ℕ) : ℝ≥0) + 2 * r := by rw [mul_one]

private theorem reindexed_root_antitone (i l j : ℕ) (k : ℤ) :
    reindex_root_certificate.root_certificate_at h η β r k₀ i l (j + 1) k ≤ reindex_root_certificate.root_certificate_at h η β r k₀ i l j k := by
  unfold reindex_root_certificate.root_certificate_at
  refine div_le_div_of_nonneg_right ?_ zero_le
  exact add_le_add (mul_le_mul_of_nonneg_left (transform_succ_le i j k) zero_le) (coordinate_succ_le i j k)

private theorem reindexed_root_eq_zero (hr : 0 < r) (i l : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    reindex_root_certificate.root_certificate_at h η β r k₀ i l j k = 0 := by
  unfold reindex_root_certificate.root_certificate_at
  rw [transform_eq_zero_of_ge_rank hr i hj k, coordinate_eq_zero_of_ge_rank hr i hj k, mul_zero, zero_add, zero_div]

theorem reindexed_family_nonnegative {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : FiniteScaleParameters h η β r k₀) {n : ℕ} (hrn : r ≤ n) (i l : ℕ) :
    com_125.nonnegative_function_family_bound n (preserves_sum_symplectic_forms h η β r k₀ i l) := by
  have hr : 0 < r := hN.one_le_rank
  exact concatenate_family_bound _ n 1 (root_certificate_weight_le_one i l) (reindexed_root_antitone i l)
    (fun j k hj => reindexed_root_eq_zero hr i l (le_trans hrn hj) k)

theorem reindexed_weight_le_one {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : FiniteScaleParameters h η β r k₀) (i l m : ℕ) (μ : ℝ) :
    preserves_sum_symplectic_forms h η β r k₀ i l m μ ≤ 1 := by
  exact concatenated_point_upper_bound _ 1 (root_certificate_weight_le_one i l) m μ

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4.LocalPrimeMeasures.WeightCutoffMeasure

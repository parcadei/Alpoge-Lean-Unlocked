module
public import P.DerivationExpansionComparison_M85044
public import P.SublatticeWeightTop_M83406
public import P.ReprEqTraceMul_M01379
public import P.OnePointFactorNeZero_M86677
public import P.ExistsFiniteFiberOffExceptionalSet_M49581
public import P.IsUnitOfSpecializedBlockMatrix_M20613
public import P.ArithmeticCompatibilityOfThreeComparis_M54693

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal
namespace com_125.Field.AdelicMeasure_6.GaloisMeasure_2
open Ari_102 MetricCone Had_100

namespace LocalMass

variable {L : Type} [Field L] [NumberField L]

theorem house_zero_3 : NumberField.house (0 : L) = 0 := by
  simpa using NumberField.house_intCast (K := L) (0 : ℤ)

theorem house_coeff_mul_linear_le_1 (p : (𝓞 L)[X]) (a b : 𝓞 L) {B H : ℝ}
    (hB : ∀ i, NumberField.house ((p.coeff i : 𝓞 L) : L) ≤ B) (ha : NumberField.house ((a : 𝓞 L) : L) ≤ H)
    (hb : NumberField.house ((b : 𝓞 L) : L) ≤ H) (i : ℕ) :
    NumberField.house (((p * (C a * X + C b)).coeff i : 𝓞 L) : L) ≤ 2 * H * B := by
  have hB0 : 0 ≤ B := le_trans (NumberField.house_nonneg _) (hB 0)
  have h_ne_zero_173 : 0 ≤ H := le_trans (NumberField.house_nonneg _) ha
  have hsplit : p * (C a * X + C b) = C a * (p * X) + C b * p := by ring
  rw [hsplit, coeff_add, coeff_C_mul, coeff_C_mul]
  have polynomial_estimate_of_embedding_weights : NumberField.house (((b * p.coeff i : 𝓞 L)) : L) ≤ H * B := by
    push_cast
    exact (NumberField.house_mul_le _ _).trans (mul_le_mul hb (hB i) (NumberField.house_nonneg _) h_ne_zero_173)
  cases i with
  | zero =>
    rw [coeff_mul_X_zero, mul_zero, zero_add]
    nlinarith
  | succ n =>
    rw [coeff_mul_X]
    have hap : NumberField.house (((a * p.coeff n : 𝓞 L)) : L) ≤ H * B := by
      push_cast
      exact (NumberField.house_mul_le _ _).trans (mul_le_mul ha (hB n) (NumberField.house_nonneg _) h_ne_zero_173)
    have : NumberField.house (((a * p.coeff n + b * p.coeff (n + 1) : 𝓞 L)) : L) ≤
        NumberField.house (((a * p.coeff n : 𝓞 L)) : L) + NumberField.house (((b * p.coeff (n + 1) : 𝓞 L)) : L) := by
      push_cast
      exact NumberField.house_add_le _ _
    linarith

theorem house_coeff_mul_linear_pow_le (a b : 𝓞 L) {H : ℝ} (ha : NumberField.house ((a : 𝓞 L) : L) ≤ H)
    (hb : NumberField.house ((b : 𝓞 L) : L) ≤ H) (m : ℕ) :
    ∀ (p : (𝓞 L)[X]) {B : ℝ}, (∀ i, NumberField.house ((p.coeff i : 𝓞 L) : L) ≤ B) →
      ∀ i, NumberField.house (((p * (C a * X + C b) ^ m).coeff i : 𝓞 L) : L) ≤ (2 * H) ^ m * B := by
  induction m with
  | zero => intro p B hB i; simpa using hB i
  | succ m ih =>
    intro p B hB i
    rw [pow_succ, ← mul_assoc]
    have := house_coeff_mul_linear_le_1 (p * (C a * X + C b) ^ m) a b (ih p hB) ha hb i
    calc _ ≤ 2 * H * ((2 * H) ^ m * B) := this
      _ = (2 * H) ^ (m + 1) * B := by ring

theorem house_coeff_mul_prod_linear_pow_le {ι : Type} [DecidableEq ι] (a b : ι → 𝓞 L) (m : ι → ℕ) {H : ℝ}
    (ha : ∀ v, NumberField.house ((a v : 𝓞 L) : L) ≤ H) (hb : ∀ v, NumberField.house ((b v : 𝓞 L) : L) ≤ H)
    (s : Finset ι) :
    ∀ (p : (𝓞 L)[X]) {B : ℝ}, (∀ i, NumberField.house ((p.coeff i : 𝓞 L) : L) ≤ B) →
      ∀ i, NumberField.house (((p * ∏ v ∈ s, (C (a v) * X + C (b v)) ^ m v).coeff i : 𝓞 L) : L) ≤
        (2 * H) ^ (∑ v ∈ s, m v) * B := by
  induction s using Finset.induction_on with
  | empty => intro p B hB i; simpa using hB i
  | insert w s hw ih =>
    intro p B hB i
    rw [Finset.prod_insert hw, Finset.sum_insert hw]
    have twisted_real_part_cosine_bound : p * ((C (a w) * X + C (b w)) ^ m w * ∏ v ∈ s, (C (a v) * X + C (b v)) ^ m v) =
        (p * ∏ v ∈ s, (C (a v) * X + C (b v)) ^ m v) * (C (a w) * X + C (b w)) ^ m w := by ring
    rw [twisted_real_part_cosine_bound]
    have := house_coeff_mul_linear_pow_le (a w) (b w) (ha w) (hb w) (m w) _ (ih p hB) i
    calc _ ≤ (2 * H) ^ m w * ((2 * H) ^ (∑ v ∈ s, m v) * B) := this
      _ = (2 * H) ^ (m w + ∑ v ∈ s, m v) * B := by ring

def matrix_product_polynomial {k : ℕ} (exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (R : Fin k → ℕ) : (𝓞 L)[X] :=
  ∏ v, weighted_atlas_transform.matrix_row_polynomial (exists_factorial_unit_threshold_of_std v) 0 ^ (2 * R v)

theorem house_matrix_polynomial_coeff_le {k : ℕ} (exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (R : Fin k → ℕ) {H : ℝ}
    (hg : ∀ v i j, NumberField.house ((exists_factorial_unit_threshold_of_std v i j : 𝓞 L) : L) ≤ H) (i : ℕ) :
    NumberField.house (((matrix_product_polynomial exists_factorial_unit_threshold_of_std R).coeff i : 𝓞 L) : L) ≤ (2 * H) ^ (2 * ∑ v, R v) := by
  have h1 : ∀ j, NumberField.house ((((1 : (𝓞 L)[X]).coeff j : 𝓞 L)) : L) ≤ 1 := by
    intro j
    rw [coeff_one]
    split_ifs
    · simpa using (NumberField.house_intCast (K := L) (1 : ℤ)).le
    · simp [house_zero_3]
  have := house_coeff_mul_prod_linear_pow_le (fun v => exists_factorial_unit_threshold_of_std v 0 0) (fun v => exists_factorial_unit_threshold_of_std v 0 1) (fun v => 2 * R v)
    (fun v => hg v 0 0) (fun v => hg v 0 1) Finset.univ 1 h1 i
  rw [one_mul, mul_one, ← Finset.mul_sum] at this
  simpa [matrix_product_polynomial, weighted_atlas_transform.matrix_row_polynomial] using this

theorem house_transform_entry_le {k : ℕ} (exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (R : Fin k → ℕ) {H : ℝ}
    (hH : 1 ≤ H) (hg : ∀ v i j, NumberField.house ((exists_factorial_unit_threshold_of_std v i j : 𝓞 L) : L) ≤ H) (e e' : ℕ) (r : Fin e')
    (j : Fin e) :
    NumberField.house (((weighted_atlas_transform.rectangular_polynomial_matrix (matrix_product_polynomial exists_factorial_unit_threshold_of_std R) e e' r j : 𝓞 L)) : L) ≤ (2 * H) ^ (2 * ∑ v, R v) := by
  simp only [weighted_atlas_transform.rectangular_polynomial_matrix, coeff_mul_X_pow']
  split_ifs
  · exact house_matrix_polynomial_coeff_le exists_factorial_unit_threshold_of_std R hg _
  · have : (0 : ℝ) ≤ (2 * H) ^ (2 * ∑ v, R v) := by positivity
    simpa [house_zero_3] using this

end LocalMass

namespace LocalMass

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem generated_sublattice_of_lifts {k : ℕ} (E : h.IntegralUnimodularLifts k) (e : ℕ) : h.W.GeneratedSublattice (E.map_111 e) := by
  unfold weighted_atlas_transform.Data_1.map_111
  exact weighted_atlas_transform.PolynomialMatrices_2.generated_sublattice_finset_inf fun v =>
    int_102.GeneratedSublattice.map _ (weighted_atlas_transform.PolynomialMatrixFamilies.generated_sublattice_product fun _ => (E.fin v).2 _)

theorem generated_sublattice_degree_map {k : ℕ} (E : h.IntegralUnimodularLifts k) (e e' : ℕ) : h.W.GeneratedSublattice (E.map_product_le_add_degree e e') := by
  unfold weighted_atlas_transform.Data_1.map_product_le_add_degree
  rw [← Finset.sup_univ_eq_iSup]
  refine Finset.sup_induction (int_102.GeneratedSublattice.bot _) (fun _ h1 _ h2 => int_102.GeneratedSublattice.sup h1 h2) ?_
  intro i _
  exact int_102.GeneratedSublattice.map _ (generated_sublattice_of_lifts h E e)

theorem unimodular_coefficient_matrix_bound {k : ℕ} (E : h.IntegralUnimodularLifts k) (e e' : ℕ) :
    weighted_atlas_transform.rectangular_polynomial_matrix E.composite_factor_eq_mul e e' = toF (weighted_atlas_transform.rectangular_polynomial_matrix (matrix_product_polynomial E.exists_factorial_unit_threshold_of_std E.R) e e') := by
  show _ = (weighted_atlas_transform.rectangular_polynomial_matrix (matrix_product_polynomial E.exists_factorial_unit_threshold_of_std E.R) e e').map (algebraMap (𝓞 L) L)
  rw [weighted_atlas_transform.map_polynomial_coefficient_matrix]
  congr 1
  simp only [weighted_atlas_transform.Data_1.composite_factor_eq_mul, matrix_product_polynomial, Polynomial.map_prod, Polynomial.map_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [E.cast v]
  simp [weighted_atlas_transform.matrix_row_polynomial, toF, Matrix.map_apply]

end LocalMass

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

open LocalMass in
theorem exists_unimodular_degree_shift_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.IntegralUnimodularLifts k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.arithmetic_compatibility_of_three_comparisons →
    -h.finite_model_statistic (E.map_product_le_add_degree_1 e e) ≤ -h.finite_model_statistic (E.map_product_le_add_degree e (e + 2 * E.arithmetic_compatibility_of_three_comparisons)) + unimodular_lift_bound_3 h c E 1 := by
  obtain ⟨extension_set_of_finset, extension_size_le, hreg⟩ := GaloisArithmetic_1.base_change_coordinate_bound h
  have h_ne_zero_543 : 0 ≤ Real.log extension_set_of_finset := Real.log_nonneg extension_size_le
  have h_le_8600 : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  refine ⟨4 * Real.log extension_set_of_finset + 158 + 30 * Real.log (Fintype.card h.D), by positivity, ?_⟩
  intro k E e he1 intertwine_transformed_operator
  have hF : E.map_product_le_add_degree_1 e e =
      (E.map_product_le_add_degree e (e + 2 * E.arithmetic_compatibility_of_three_comparisons)).exi_108 (toF (weighted_atlas_transform.rectangular_polynomial_matrix (matrix_product_polynomial E.exists_factorial_unit_threshold_of_std E.R) e (e + 2 * E.arithmetic_compatibility_of_three_comparisons))) := by
    rw [← unimodular_coefficient_matrix_bound h E]
    simp only [weighted_atlas_transform.Data_1.map_product_le_add_degree_1, min_eq_left (by omega : e ≤ 2 * E.arithmetic_compatibility_of_three_comparisons + 1)]
  have hle_101 : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have h_loc_19215 : E.arithmetic_compatibility_of_three_comparisons = ∑ v, E.R v := rfl
  have h_loc_2879 : ∀ i j, NumberField.house
      (((weighted_atlas_transform.rectangular_polynomial_matrix (matrix_product_polynomial E.exists_factorial_unit_threshold_of_std E.R) e (e + 2 * E.arithmetic_compatibility_of_three_comparisons)) i j : 𝓞 L) : L) ≤ (2 * (E.H : ℝ)) ^ (2 * E.arithmetic_compatibility_of_three_comparisons) := by
    intro i j
    have := house_transform_entry_le E.exists_factorial_unit_threshold_of_std E.R hle_101 (fun v a b => E.bound v a b) e _ i j
    rwa [← h_loc_19215] at this
  have h_loc_4964 : (1 : ℝ) ≤ (2 * (E.H : ℝ)) ^ (2 * E.arithmetic_compatibility_of_three_comparisons) := one_le_pow₀ (by linarith)
  have hN : 1 ≤ extension_set_of_finset * (2 * (E.H : ℝ)) ^ (2 * E.arithmetic_compatibility_of_three_comparisons) := by nlinarith
  have key := h.toExt.log_card_error_lower_bound (E.map_product_le_add_degree e (e + 2 * E.arithmetic_compatibility_of_three_comparisons)) (generated_sublattice_degree_map h E e _)
    (weighted_atlas_transform.rectangular_polynomial_matrix (matrix_product_polynomial E.exists_factorial_unit_threshold_of_std E.R) e (e + 2 * E.arithmetic_compatibility_of_three_comparisons)) hN (hreg _ _ h_loc_2879)
  rw [← hF] at key
  simp only [Fintype.card_fin] at key
  push_cast at key
  have hM : ((e : ℝ) + 2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ)) * Real.log (extension_set_of_finset * (2 * (E.H : ℝ)) ^ (2 * E.arithmetic_compatibility_of_three_comparisons)) +
      3 * scaled_observable_preserves_invariant_tensors (e + 2 * (e + 2 * E.arithmetic_compatibility_of_three_comparisons)) +
      3 * ((e : ℝ) + 2 * ((e : ℝ) + 2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ))) * Real.log (Fintype.card h.D) ≤
      unimodular_lift_bound_3 h (4 * Real.log extension_set_of_finset + 158 + 30 * Real.log (Fintype.card h.D)) E 1 := by
    have analytic_geometry : 0 ≤ 4 * Real.log extension_set_of_finset + 158 + 30 * Real.log (Fintype.card h.D) := by positivity
    have hR1 : (1 : ℝ) ≤ E.arithmetic_compatibility_of_three_comparisons := by exact_mod_cast (by omega : 1 ≤ E.arithmetic_compatibility_of_three_comparisons)
    have h_lt_922 : (1 : ℝ) ≤ e := by exact_mod_cast he1
    have h_loc_21604 : (e : ℝ) ≤ 2 * E.arithmetic_compatibility_of_three_comparisons := by exact_mod_cast intertwine_transformed_operator
    set x : ℝ := (E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1 with hx
    set ℓ := Real.log (2 * (E.H : ℝ) * x) with hℓ
    have hx2 : 2 ≤ x := by linarith
    have h_le_8815 : 4 ≤ 2 * (E.H : ℝ) * x := by nlinarith
    have h_le_7570 : 1 ≤ ℓ := by
      have h4 : Real.log 4 ≤ ℓ := Real.log_le_log (by norm_num) h_le_8815
      have h42 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_gt_d9
      linarith
    have h_le_6106 : 0 ≤ Real.log (2 * (E.H : ℝ)) := Real.log_nonneg (by linarith)
    have h_le_5084 : Real.log (2 * (E.H : ℝ)) ≤ ℓ := Real.log_le_log (by linarith) (by nlinarith)
    have h_le_5243 : Real.log (extension_set_of_finset * (2 * (E.H : ℝ)) ^ (2 * E.arithmetic_compatibility_of_three_comparisons)) =
        Real.log extension_set_of_finset + 2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) * Real.log (2 * (E.H : ℝ)) := by
      rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]; push_cast; ring
    have hn1 : (1 : ℝ) ≤ (e : ℝ) + 2 * ((e : ℝ) + 2 * E.arithmetic_compatibility_of_three_comparisons) := by linarith
    have hn2 : (e : ℝ) + 2 * ((e : ℝ) + 2 * E.arithmetic_compatibility_of_three_comparisons) ≤ 10 * x := by linarith
    have exists_homogeneous_specialization : scaled_observable_preserves_invariant_tensors (e + 2 * (e + 2 * E.arithmetic_compatibility_of_three_comparisons)) ≤ 10 * x * (5 * ℓ) := by
      unfold scaled_observable_preserves_invariant_tensors
      push_cast
      have exh_100 : Real.log (2 * ((e : ℝ) + 2 * ((e : ℝ) + 2 * E.arithmetic_compatibility_of_three_comparisons))) ≤ 5 * ℓ := by
        have h_loc_22771 : 5 * ℓ = Real.log ((2 * (E.H : ℝ) * x) ^ 5) := by
          rw [Real.log_pow]; push_cast; ring
        rw [h_loc_22771]
        apply Real.log_le_log (by linarith)
        have h_le_3210 : (4 : ℝ) ^ 4 ≤ (2 * (E.H : ℝ) * x) ^ 4 := pow_le_pow_left₀ (by norm_num) h_le_8815 4
        have h5 : (4 : ℝ) ^ 4 * (2 * (E.H : ℝ) * x) ≤ (2 * (E.H : ℝ) * x) ^ 5 := by
          rw [pow_succ]; exact mul_le_mul_of_nonneg_right h_le_3210 (by linarith)
        nlinarith
      have hle_124 : 0 ≤ Real.log (2 * ((e : ℝ) + 2 * ((e : ℝ) + 2 * E.arithmetic_compatibility_of_three_comparisons))) := Real.log_nonneg (by linarith)
      exact mul_le_mul hn2 exh_100 hle_124 (by linarith)
    have h_le_4819 : 1 ≤ x ^ 2 * ℓ := by nlinarith
    have hP1 : x ≤ x ^ 3 * ℓ := by
      have := mul_le_mul_of_nonneg_left h_le_4819 (by linarith : (0 : ℝ) ≤ x)
      nlinarith
    have hP2 : x ^ 2 * ℓ ≤ x ^ 3 * ℓ := by
      have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ x) (by positivity : (0 : ℝ) ≤ x ^ 2 * ℓ)
      nlinarith
    have h_loc_4302 : x * ℓ ≤ x ^ 3 * ℓ := by
      have hx1 : (1 : ℝ) ≤ x ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_right hx1 (by positivity : (0 : ℝ) ≤ x * ℓ)
      nlinarith
    have hA : (e : ℝ) + 2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ≤ 4 * x := by linarith
    have h_ne_zero_861 : 0 ≤ (e : ℝ) + 2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) := by linarith
    have h_loc_23495 : ((e : ℝ) + 2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ)) * Real.log extension_set_of_finset ≤ 4 * Real.log extension_set_of_finset * (x ^ 3 * ℓ) := by
      have := mul_le_mul_of_nonneg_right hA h_ne_zero_543
      have := mul_le_mul_of_nonneg_left hP1 h_ne_zero_543
      linarith
    have h_loc_22676 : ((e : ℝ) + 2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ)) * (2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) * Real.log (2 * (E.H : ℝ))) ≤ 8 * (x ^ 3 * ℓ) := by
      have hb : 2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) * Real.log (2 * (E.H : ℝ)) ≤ 2 * x * ℓ :=
        mul_le_mul (by linarith) h_le_5084 h_le_6106 (by linarith)
      have := mul_le_mul hA hb (mul_nonneg (by linarith) h_le_6106) (by linarith)
      linarith
    have matrix_submodule_bound_combined : 3 * scaled_observable_preserves_invariant_tensors (e + 2 * (e + 2 * E.arithmetic_compatibility_of_three_comparisons)) ≤ 150 * (x ^ 3 * ℓ) := by linarith
    have integral_base_of_positive_level : 3 * ((e : ℝ) + 2 * ((e : ℝ) + 2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ))) * Real.log (Fintype.card h.D) ≤
        30 * Real.log (Fintype.card h.D) * (x ^ 3 * ℓ) := by
      have := mul_le_mul_of_nonneg_right hn2 h_le_8600
      have := mul_le_mul_of_nonneg_left hP1 h_le_8600
      linarith
    have hS := sum_height_nonneg h E
    have h_loc_12195 : unimodular_lift_bound_3 h (4 * Real.log extension_set_of_finset + 158 + 30 * Real.log (Fintype.card h.D)) E 1 =
        (4 * Real.log extension_set_of_finset + 158 + 30 * Real.log (Fintype.card h.D)) * x * (∑ v, h.height_1 (E.z v)) +
          (4 * Real.log extension_set_of_finset + 158 + 30 * Real.log (Fintype.card h.D)) * (x ^ 3 * ℓ) := by
      simp only [unimodular_lift_bound_3, hx, hℓ, Nat.cast_one, Real.log_one]; ring
    have hCS : 0 ≤ (4 * Real.log extension_set_of_finset + 158 + 30 * Real.log (Fintype.card h.D)) * x * (∑ v, h.height_1 (E.z v)) := by
      have : 0 ≤ x := by linarith
      positivity
    rw [h_le_5243, mul_add, h_loc_12195]
    linarith
  linarith

end com_125.Field.AdelicMeasure_6.GaloisMeasure_2

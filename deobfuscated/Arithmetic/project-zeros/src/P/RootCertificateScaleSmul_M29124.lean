module
public import P.CoordinatesOfWeightOperator_M75473
public import P.RationalBoxApproximation_M51188

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.ModularMeasure_5

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1

variable {Φ : Type}

def root_certificate_of_scale (h η β : ℝ) (r : ℕ) (k₀ : ℤ) (x : AdmissibleScale Φ β r) : RootEnumerationCertificate := fun j k =>
  (((coordinates_of_weight_operator β r - (x.2 : ℕ) : ℕ) : ℝ≥0) * transform_root_certificate h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ x.1.2) j k +
      coordinate_field_const h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ x.1.2) j k) / (((coordinates_of_weight_operator β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r)

theorem scale_root_eq_zero_of_le {η : ℝ} {r : ℕ} {k₀ : ℤ} (hr : 1 ≤ r) (i : ℕ) :
    (∀ j k, matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i j k ≤ 1) ∧ (∀ k, Antitone fun j => matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i j k) ∧
      ∀ j k, r ≤ j → matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i j k = 0 := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  refine ⟨fun j k => ?_, fun k j j' h_loc_15441 => ?_, fun j k hj => ?_⟩
  · unfold matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 matrix_family_prime_weight_condition.exists_integral_adjoint_separator
    have hx : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    split_ifs
    · exact Real.toNNReal_le_one.mpr (by linarith)
    · exact le_refl _
    · exact zero_le_one
    · exact zero_le_one
  · dsimp only
    unfold matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 matrix_family_prime_weight_condition.exists_integral_adjoint_separator
    split_ifs <;> first
      | exact Real.toNNReal_le_toNNReal (by gcongr)
      | exact le_refl _
      | exact zero_le
      | omega
  · have hrj : (r : ℝ) ≤ j := by exact_mod_cast hj
    have hx : (1 : ℝ) - ((i : ℝ) + j) / r ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hr']
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
    have h_loc_17545 : ¬ j < r := by omega
    unfold matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 matrix_family_prime_weight_condition.exists_integral_adjoint_separator
    split_ifs <;> simp_all

theorem determinant_bound_of_interval {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : FiniteScaleParameters h η β r k₀) {k : ℤ}
    (hk : interval_index_condition h η β k) : determinant_equation_bound η k₀ k := by
  obtain ⟨h1, h2⟩ := hk
  have hh := hN.h_pos
  have hη := hN.inv_sq_pos
  have hβ := hN.beta_le_one_twentieth
  have h_ne_zero_1056 := hN.beta_condition
  unfold scale_by_seven_fifths at h1 h2
  unfold is_term_mul at h2
  have he1 : 1 < Real.exp (k * η) := by
    have e : 7 / 5 * h * (1 - β) = h * (7 / 5 * (1 - β)) := by ring
    rw [e] at h1
    have := le_of_mul_le_mul_left h1 hh
    linarith
  have h_lt_380 : (0 : ℝ) < k := by
    by_contra hc
    push Not at hc
    have : (k : ℝ) * η ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hη.le
    have := Real.exp_le_one_iff.mpr this
    linarith
  have matrix_comparison_of_local_data : (0 : ℤ) < k := by exact_mod_cast h_lt_380
  refine ⟨le_trans hN.initial_index_nonpos matrix_comparison_of_local_data.le, ?_⟩
  have intertwine_transformed_operator : Real.exp ((k + 1) * η) < 2 := by
    have e : 7 / 5 * h * (1 + β) = h * (7 / 5 * (1 + β)) := by ring
    rw [e] at h2
    have := le_of_mul_le_mul_left h2 hh
    linarith
  have h3 : ((k : ℝ) + 1) * η < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact intertwine_transformed_operator
  have h4 : (k : ℝ) < Real.log 2 / η := by
    rw [lt_div_iff₀ hη]
    nlinarith
  exact Int.lt_ceil.mpr h4

theorem affine_relation_system_threshold {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : FiniteScaleParameters h η β r k₀) (x : AdmissibleScale Φ β r) :
    (root_certificate_of_scale h η β r k₀ x).AffineRelationSystem r k₀ (integer_threshold η) := by
  obtain ⟨hle, hanti, house_zero_2⟩ := scale_root_eq_zero_of_le (η := η) (k₀ := k₀) hN.one_le_rank (x.1.2 : ℕ)
  have hr := hN.one_le_rank
  have com_102 : ∀ j k, root_certificate_of_scale h η β r k₀ x j k =
      (((coordinates_of_weight_operator β r - (x.2 : ℕ) : ℕ) : ℝ≥0) * transform_root_certificate h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ x.1.2) j k +
        coordinate_field_const h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ x.1.2) j k) / (((coordinates_of_weight_operator β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r) :=
    fun j k => rfl
  have h_loc_14491 : ∀ k, Antitone fun j => transform_root_certificate h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ x.1.2) j k := by
    intro k j j' h_loc_15441
    dsimp only
    unfold transform_root_certificate
    split_ifs <;> first | exact hanti k h_loc_15441 | exact le_refl _ | exact zero_le | omega
  have h_loc_23004 : ∀ k, Antitone fun j => coordinate_field_const h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ x.1.2) j k := by
    intro k j j' h_loc_15441
    dsimp only
    unfold coordinate_field_const
    split_ifs <;> first
      | exact mul_le_mul_of_nonneg_left (hanti k h_loc_15441) zero_le
      | exact Nat.cast_le.mpr (by omega)
      | exact zero_le
      | exact le_refl _
      | omega
  have hb_le_iterate_two_pow : ∀ j k, transform_root_certificate h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ x.1.2) j k ≤ 1 := by
    intro j k
    unfold transform_root_certificate
    split_ifs
    · exact hle j k
    · exact le_refl _
    · exact zero_le_one
    · exact zero_le_one
  have hc_le : ∀ j k, coordinate_field_const h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ x.1.2) j k ≤ 2 * r := by
    intro j k
    unfold coordinate_field_const
    split_ifs
    · calc (r : ℝ≥0) * matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ x.1.2 j k ≤ r * 1 := mul_le_mul_of_nonneg_left (hle j k) zero_le
        _ ≤ 2 * r := by rw [mul_one]; exact le_mul_of_one_le_left (zero_le) one_le_two
    · have : ((2 * r - j : ℕ) : ℝ≥0) ≤ ((2 * r : ℕ) : ℝ≥0) := Nat.cast_le.mpr (by omega)
      exact this.trans_eq (by push_cast; ring)
    · exact zero_le
    · exact zero_le
  have analytic_polynomial_condition_of_special_linear : ∀ j k, r ≤ j → transform_root_certificate h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ x.1.2) j k = 0 := by
    intro j k hj
    have h_loc_17545 : ¬ j < r := by omega
    unfold transform_root_certificate
    split_ifs <;> simp_all
  have hc0 : ∀ j k, r ≤ j → coordinate_field_const h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ x.1.2) j k = 0 := by
    intro j k hj
    have h_loc_17545 : ¬ j < r := by omega
    unfold coordinate_field_const
    split_ifs <;> simp_all
  have hoff : ∀ k, ¬ (k₀ ≤ k ∧ k < integer_threshold η) → ¬ interval_index_condition h η β k ∧ ¬ determinant_equation_bound η k₀ k :=
    fun k hk => ⟨fun hI => hk (determinant_bound_of_interval hN hI), hk⟩
  refine ⟨fun k => ?_, fun j k => ?_, fun j k hj => ?_, fun j k eva_108 => ?_⟩
  · intro j j' h_loc_15441
    dsimp only
    rw [com_102, com_102]
    gcongr
    · exact h_loc_14491 k h_loc_15441
    · exact h_loc_23004 k h_loc_15441
  · rw [com_102]
    refine div_le_one_of_le₀ (add_le_add ?_ (hc_le j k)) (zero_le)
    exact mul_le_of_le_one_right (zero_le) (hb_le_iterate_two_pow j k)
  · rw [com_102, analytic_polynomial_condition_of_special_linear j k hj, hc0 j k hj]
    simp
  · by_contra hk
    obtain ⟨hI, hW⟩ := hoff k hk
    apply eva_108
    rw [com_102]
    unfold transform_root_certificate coordinate_field_const
    simp [hI, hW]

theorem root_certificate_scale_smul {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : FiniteScaleParameters h η β r k₀) (x : AdmissibleScale Φ β r) :
    ((((coordinates_of_weight_operator β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r) • root_certificate_of_scale h η β r k₀ x) =
      (scale_threshold β r : ℝ≥0) • root_certificate_of_scale_1 (β := β) h η k₀ x := by
  have hr := hN.one_le_rank
  have h_le_4404 : (0 : ℝ≥0) < 2 * r := by
    have : (0 : ℝ≥0) < r := by exact_mod_cast hr
    positivity
  have hc : (((coordinates_of_weight_operator β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r) ≠ 0 :=
    (add_pos_of_nonneg_of_pos (zero_le) h_le_4404).ne'
  have hρ : (scale_threshold β r : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by unfold scale_threshold; omega)
  funext j k
  simp only [Pi.smul_apply, smul_eq_mul, root_certificate_of_scale, root_certificate_of_scale_1, reindex_root_certificate]
  rw [mul_div_cancel₀ _ hc, mul_div_cancel₀ _ hρ]

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.ModularMeasure_5

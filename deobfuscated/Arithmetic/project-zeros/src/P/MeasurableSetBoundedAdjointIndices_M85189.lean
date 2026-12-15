module
public import P.NonnegativeBoundProfile_M19487
public import P.FamilyBoundSmulOfLe_M32778

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.ContinuousIntegrals_1

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.DiscreteScaleBounds ExtendedRiemannHypothesis_1.PrimePolynomialMeasure

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

theorem measurable_growth_coordinate (a : ℝ) (e : ℕ) : Measurable (growth_coordinate_locus a e) := by
  unfold growth_coordinate_locus
  exact Continuous.measurable (by fun_prop)

theorem growth_coordinate_nonneg (a : ℝ) (e : ℕ) (μ : ℝ) : 0 ≤ growth_coordinate_locus a e μ := le_max_left _ _

theorem growth_coordinate_le {a μ : ℝ} (ha : 0 ≤ a) (e : ℕ) (hμ : μ < 0.76 * a) : growth_coordinate_locus a e μ ≤ a := by
  unfold growth_coordinate_locus
  have := abs_nonneg (a - e * μ)
  exact max_le ha (by linarith)

theorem representation_index_le_half (i : Fin (r + 1)) : ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r i ≤ r / 2 := by
  unfold ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation
  have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  linarith

theorem measurable_set_bounded_adjoint_indices (a : ℝ) {B : Set ℝ} (hB : MeasurableSet B) (e : ℕ) :
    MeasurableSet (bou_104 a B e) := by
  unfold bou_104 real_parameter_region
  refine (hB.diff ?_).inter ?_
  · exact measurableSet_Ici
  · exact measurableSet_lt (Continuous.measurable (by fun_prop)) (Continuous.measurable (by fun_prop))

theorem measurable_set_scale_transform (a lo : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet (scale_set_transform a lo B) := by
  unfold scale_set_transform
  refine (MeasurableSet.union ?_ (Finset.measurableSet_biUnion _ fun e _ => measurable_set_bounded_adjoint_indices a hB e)).compl
  unfold real_parameter_region
  exact measurableSet_Ici

theorem sign_order_of_nonnegative_profile (L : Non_100 p n) : sign_order_condition_1 n (sign_order_data_of_two_families r L.a L.b L.c) :=
  ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.PrimeIntegrability_1.profile_sign_order L

theorem sign_order_of_measurable_set (L : Non_100 p n) {B : Set ℝ} (hB : MeasurableSet B) (e : ℕ) :
    sign_order_condition_1 n (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e) := by
  obtain ⟨commute_adjoin_of_commute_pow, ⟨Int_101, hBc⟩, hca, _⟩ := L.nonnegative_family_bound_at_c
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hei_109 := measurable_set_bounded_adjoint_indices (L.a : ℝ) hB e
  intro i
  refine ⟨fun m => ?_, ⟨(3 * (L.a : ℝ) * (Int_101 + r / 2) + L.a * r).toNNReal, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · refine Measurable.indicator ?_ hei_109
    by_cases hm : m < L.Gen_100
    · simp only [hm, ↓reduceIte]
      have hc := commute_adjoin_of_commute_pow m
      have hg := measurable_growth_coordinate (L.a : ℝ) e
      fun_prop
    · simp only [hm, ↓reduceIte]
      exact measurable_const
  · simp only [sign_order_data_of_real_set, Set.indicator]
    split_ifs with hμ hm
    · apply Real.toNNReal_le_toNNReal
      have h_loc_9494 : μ < 0.76 * (L.a : ℝ) := by
        have h := hμ.1.2
        simp only [real_parameter_region, Set.mem_setOf_eq, not_le] at h
        exact h
      have hc : (L.c m μ : ℝ) ≤ Int_101 := by exact_mod_cast hBc m μ
      have hg0 := growth_coordinate_nonneg (L.a : ℝ) e μ
      have hg := growth_coordinate_le ha e h_loc_9494
      have h1 : growth_coordinate_locus L.a e μ * ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r i ≤ growth_coordinate_locus L.a e μ * (r / 2) :=
        mul_le_mul_of_nonneg_left (representation_index_le_half i) hg0
      have h2 : growth_coordinate_locus L.a e μ * (r / 2) ≤ L.a * (r / 2) := mul_le_mul_of_nonneg_right hg (by positivity)
      have h3 : (L.a : ℝ) * L.c m μ ≤ L.a * Int_101 := mul_le_mul_of_nonneg_left hc ha
      have h4 : (0 : ℝ) ≤ L.a * r := mul_nonneg ha hr
      linarith
    · exact zero_le'
    · exact zero_le'
  · simp only [sign_order_data_of_real_set, Set.indicator]
    split_ifs with hμ h1 h2
    · apply Real.toNNReal_le_toNNReal
      have hc : (L.c (m + 1) μ : ℝ) ≤ L.c m μ := by exact_mod_cast hca m μ
      have h3 : (L.a : ℝ) * L.c (m + 1) μ ≤ L.a * L.c m μ := mul_le_mul_of_nonneg_left hc ha
      linarith
    all_goals first
      | exact zero_le'
      | exact le_refl _
      | exact absurd (by omega : m < L.Gen_100) h2
  · funext μ
    have hD : ¬ m < L.Gen_100 := by
      have := L.generation_degree_le
      omega
    simp [sign_order_data_of_real_set, hD]

theorem sign_order_of_measurable (L : Non_100 p n) {B : Set ℝ} (hB : MeasurableSet B) :
    sign_order_condition_1 n (sign_order_data_of_bound_families r L.a L.lo L.b L.c B) := by
  obtain ⟨dedekind_bound_of_eliminant, _, hba, hbz⟩ := L.nonnegative_family_bound_at_b
  obtain ⟨commute_adjoin_of_commute_pow, ⟨Int_101, hBc⟩, hca, hcz⟩ := L.nonnegative_family_bound_at_c
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have h_mem_588 := measurable_set_scale_transform (L.a : ℝ) L.lo hB
  intro i
  refine ⟨fun m => ?_, ⟨(3 * (L.a : ℝ) * (Int_101 + r)).toNNReal, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · refine Measurable.indicator ?_ h_mem_588
    have hb := dedekind_bound_of_eliminant m
    have hc := commute_adjoin_of_commute_pow m
    fun_prop
  · simp only [sign_order_data_of_bound_families, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have hc : (L.c m μ : ℝ) ≤ Int_101 := by exact_mod_cast hBc m μ
      have hb1 : (L.b m μ : ℝ) ≤ 1 := by exact_mod_cast L.weight_le_one m μ
      have h3 : (L.a : ℝ) * L.c m μ ≤ L.a * Int_101 := mul_le_mul_of_nonneg_left hc ha
      have h4 : (L.a : ℝ) * r * L.b m μ ≤ L.a * r * 1 := mul_le_mul_of_nonneg_left hb1 (mul_nonneg ha hr)
      have h5 : (0 : ℝ) ≤ L.a * r := mul_nonneg ha hr
      nlinarith
    · exact zero_le'
  · simp only [sign_order_data_of_bound_families, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have hc : (L.c (m + 1) μ : ℝ) ≤ L.c m μ := by exact_mod_cast hca m μ
      have hb : (L.b (m + 1) μ : ℝ) ≤ L.b m μ := by exact_mod_cast hba m μ
      have h3 : (L.a : ℝ) * L.c (m + 1) μ ≤ L.a * L.c m μ := mul_le_mul_of_nonneg_left hc ha
      have h4 : (L.a : ℝ) * r * L.b (m + 1) μ ≤ L.a * r * L.b m μ :=
        mul_le_mul_of_nonneg_left hb (mul_nonneg ha hr)
      nlinarith
    · exact le_refl _
  · funext μ
    have analytic_polynomial_condition_of_special_linear : L.b m = 0 := hbz m (L.generation_degree_le.trans hm)
    have hc0 : L.c m = 0 := hcz m (L.generation_degree_le.trans hm)
    simp [sign_order_data_of_bound_families, analytic_polynomial_condition_of_special_linear, hc0]

end ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.ContinuousIntegrals_1

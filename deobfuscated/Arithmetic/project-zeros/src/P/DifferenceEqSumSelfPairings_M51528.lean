module
public import P.PrimeConditionChangePoint_M58295
public import P.IntegralZeroSetBounds_M47483
public import P.EventuallyTopOfFiniteRange_M41808
public import P.ValuationExtensionChangePoint_M10975
public import P.BoundedOfTendsto_M73124
public import P.ExistsUniformWeightPowerBound_M00188
public import P.PrimeWeightBoundOfUniformEstimate_M26905

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100

open Ari_102 Ari_102.PrimeLocalAnalysis com_125.Field ExtendedRiemannHypothesis_1.Sub_100.Closed_1

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PrimeIdealModel 𝔽 O M P 𝔓)

open Classical in
def difference_eq_sum_self_pairings (n : B.T.toCommensurableSublatticeFamily.X) (z : M.F) : B.T.toCommensurableSublatticeFamily.X :=
  if h : TrivialPolynomialReduction B.T n.pt.1 then trdeg_of_independent_coordinate_polynomials h ((B.prime_condition_change_point n.pt.1 h).exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent z) else n

variable {B} {n : B.T.toCommensurableSublatticeFamily.X}

theorem valuation_image_identity (h : TrivialPolynomialReduction B.T n.pt.1) (z : M.F) :
    difference_eq_sum_self_pairings B n z = trdeg_of_independent_coordinate_polynomials h ((B.prime_condition_change_point n.pt.1 h).exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent z) := by
  unfold difference_eq_sum_self_pairings
  rw [dif_pos h]

theorem change_point_density_zero (h : TrivialPolynomialReduction B.T n.pt.1) (hn : B.exists_alg_closed_valuation_extension.compact_chart_density_gluing n = 0) {m : B.T.toCommensurableSublatticeFamily.X}
    (hm : B.exists_alg_closed_valuation_extension.compact_chart_density_gluing m = 0) : (B.prime_condition_change_point n.pt.1 h).exists_alg_closed_valuation_extension.compact_chart_density_gluing ((trdeg_of_independent_coordinate_polynomials h).symm m) = 0 := by
  have h1 := Closed_1.chart_density_difference h ((trdeg_of_independent_coordinate_polynomials h).symm m).pt.2
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h1
  have h2 : B.T.toCommensurableSublatticeFamily.compact_chart_density_gluing ((trdeg_of_independent_coordinate_polynomials h).symm m).pt.1 = B.T.toCommensurableSublatticeFamily.compact_chart_density_gluing m.pt.1 :=
    congrArg B.T.toCommensurableSublatticeFamily.compact_chart_density_gluing (comap_symm_point h m)
  have h3 : B.T.toCommensurableSublatticeFamily.compact_chart_density_gluing m.pt.1 = 0 := hm
  have h4 : B.T.toCommensurableSublatticeFamily.compact_chart_density_gluing n.pt.1 = 0 := hn
  show (B.T.prime_condition_change_point n.pt.1 h).toCommensurableSublatticeFamily.compact_chart_density_gluing ((trdeg_of_independent_coordinate_polynomials h).symm m).pt.1 = 0
  linarith

theorem average_norm_point_bound (h : TrivialPolynomialReduction B.T n.pt.1) (S : M.Sub Unit) (m : B.T.toCommensurableSublatticeFamily.X) :
    (B.prime_condition_change_point n.pt.1 h).exists_alg_closed_valuation_extension.T.relative_subobject_weight ((B.prime_condition_change_point n.pt.1 h).exists_alg_closed_valuation_extension.disjoint_average_norm_dist_bounds S) ((trdeg_of_independent_coordinate_polynomials h).symm m).pt.1 =
      B.exists_alg_closed_valuation_extension.T.relative_subobject_weight (B.exists_alg_closed_valuation_extension.disjoint_average_norm_dist_bounds S) m.pt.1 - B.exists_alg_closed_valuation_extension.T.relative_subobject_weight (B.exists_alg_closed_valuation_extension.disjoint_average_norm_dist_bounds S) n.pt.1 := by
  have e := relative_weight_reduction h (B.prime_congruence_1 S).1 m.pt.2
  have e2 : ((trdeg_of_independent_coordinate_polynomials h).symm m).pt.1 = m.pt.1 := comap_symm_point h m
  rw [e2]
  exact e

theorem continuous_value_of_density_zero (v : Place_1 (M.Sub Unit)) {k : v.T.toCommensurableSublatticeFamily.X} (hk : v.compact_chart_density_gluing k = 0) :
    Continuous fun y : M.F => v.b y k := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨2 * dist k ProjectiveKobayashiChain.o, by positivity⟩)
    fun y y' => ?_).continuous
  have l := (v.filtration_projection_properties y y').2.2.2.2 k ProjectiveKobayashiChain.o hk v.map_origin_eq_zero
  rw [v.base_value_eq_zero, v.base_value_eq_zero, sub_self, sub_zero] at l
  have exists_square_decomposition_of_quartic := Mri_100.projection_dist_le_1 v.pairing_singleton_eq_integral y y'
  rw [Real.dist_eq]
  show |v.b y k - v.b y' k| ≤ 2 * dist k ProjectiveKobayashiChain.o * dist y y'
  calc |v.b y k - v.b y' k| ≤ dist y.exists_maximal_ideal_of_valuation y'.exists_maximal_ideal_of_valuation * dist k ProjectiveKobayashiChain.o := l
    _ ≤ (2 * dist y y') * dist k ProjectiveKobayashiChain.o := mul_le_mul_of_nonneg_right exists_square_decomposition_of_quartic dist_nonneg
    _ = 2 * dist k ProjectiveKobayashiChain.o * dist y y' := by ring

theorem change_point_value (h : TrivialPolynomialReduction B.T n.pt.1) (hn : B.exists_alg_closed_valuation_extension.compact_chart_density_gluing n = 0) (y : M.F) {m : B.T.toCommensurableSublatticeFamily.X}
    (hm : B.exists_alg_closed_valuation_extension.compact_chart_density_gluing m = 0) :
    (B.prime_condition_change_point n.pt.1 h).exists_alg_closed_valuation_extension.b y ((trdeg_of_independent_coordinate_polynomials h).symm m) = B.exists_alg_closed_valuation_extension.b y m - B.exists_alg_closed_valuation_extension.b y n := by
  have hm' := change_point_density_zero h hn hm
  have hfin : ∀ y : M.F, (Set.range y.step).Finite →
      (B.prime_condition_change_point n.pt.1 h).exists_alg_closed_valuation_extension.b y ((trdeg_of_independent_coordinate_polynomials h).symm m) = B.exists_alg_closed_valuation_extension.b y m - B.exists_alg_closed_valuation_extension.b y n := by
    intro y hy
    rw [Place_1.coefficient_eq_step_integral _ y hy _ hm', Place_1.coefficient_eq_step_integral _ y hy _ hm,
      Place_1.coefficient_eq_step_integral _ y hy _ hn, ← MeasureTheory.integral_sub
        (FiniteStepFiltration.step_subobject_weight_bound _ hy hm) (FiniteStepFiltration.step_subobject_weight_bound _ hy hn)]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun β =>
      average_norm_point_bound h (y.step β) m)
  have key := Continuous.ext_on Mri_100.dense_finite_range_filtrations (continuous_value_of_density_zero _ hm')
    ((continuous_value_of_density_zero _ hm).sub (continuous_value_of_density_zero _ hn)) fun y hy => hfin y hy
  exact congrFun key y

theorem tendsto_valuation_height (h : TrivialPolynomialReduction B.T n.pt.1) (z : M.F) (hδ : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1)) :
    Tendsto (fun k : ℕ => trdeg_of_independent_coordinate_polynomials h ((B.prime_condition_change_point n.pt.1 h).exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent (z.modular_transition (1 / ((k : ℝ) + 1)) 0 (hδ k))))
      atTop (𝓝 (trdeg_of_independent_coordinate_polynomials h ((B.prime_condition_change_point n.pt.1 h).exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent z))) := by
  have h_loc_18941 : paired_integrals_eq_diagonal (M.Sub Unit) = 1 := B.exists_alg_closed_valuation_extension.pairing_singleton_eq_integral
  have hc : Tendsto (fun k : ℕ => (B.prime_condition_change_point n.pt.1 h).exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent (z.modular_transition (1 / ((k : ℝ) + 1)) 0 (hδ k)))
      atTop (𝓝 ((B.prime_condition_change_point n.pt.1 h).exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent z)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (g := fun k : ℕ => 2 * (1 / ((k : ℝ) + 1))) (fun k => dist_nonneg)
      (fun k => ?_) ?_
    · have l1 := ((B.prime_condition_change_point n.pt.1 h).exists_alg_closed_valuation_extension.filtration_projection_properties (z.modular_transition (1 / ((k : ℝ) + 1)) 0 (hδ k)) z).1
      have exists_square_decomposition_of_quartic := Mri_100.projection_dist_le_1 B.exists_alg_closed_valuation_extension.pairing_singleton_eq_integral (z.modular_transition (1 / ((k : ℝ) + 1)) 0 (hδ k)) z
      have exi_119 := Mri_100.dist_discretization_le (θ := 0) (hδ k) z
      rw [h_loc_18941, Real.sqrt_one, mul_one, dist_comm] at exi_119
      linarith
    · have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
      rwa [mul_zero] at this
  exact ((trdeg_of_independent_coordinate_polynomials h).continuous.tendsto _).comp hc

theorem translated_point_trivial_reduction (h : TrivialPolynomialReduction B.T n.pt.1) {z : M.F} {a : ℝ} (hz : filtration_level_condition z a) :
    TrivialPolynomialReduction B.T (difference_eq_sum_self_pairings B n z).pt.1 := by
  rw [valuation_image_identity h]
  obtain ⟨φ, hφ⟩ := IdealMeasure.valuation_extension_change_point B h (a + 1)
  have hδ : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  have hδ1 : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ 1 := fun k => by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hb := ExtendedMeasure.bounded_of_tendsto (tendsto_valuation_height h z hδ) fun k =>
    (congrArg (fun p => B.T.Bounded_1 p φ) (change_point_fst h _)).mpr
      (hφ _ (filtration_level_condition.finite_range_modular_transition hz (hδ k))
        (filtration_level_condition.indexed_presentation_estimate (filtration_level_condition.modular_transition hz (hδ k)) (by linarith [hδ1 k])))
  exact ⟨(trdeg_of_independent_coordinate_polynomials h ((B.prime_condition_change_point n.pt.1 h).exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent z)).pt.2, φ, hb⟩

theorem self_pairing_chart_identity (h : TrivialPolynomialReduction B.T n.pt.1) (z : M.F) : B.exists_alg_closed_valuation_extension.compact_chart_density_gluing (difference_eq_sum_self_pairings B n z) = B.exists_alg_closed_valuation_extension.compact_chart_density_gluing n := by
  rw [valuation_image_identity h]
  have h0 : (B.T.prime_condition_change_point n.pt.1 h).toCommensurableSublatticeFamily.compact_chart_density_gluing ((B.prime_condition_change_point n.pt.1 h).exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent z).pt.1 = 0 :=
    ((B.prime_condition_change_point n.pt.1 h).exists_alg_closed_valuation_extension.filtration_projection_properties z z).2.1
  have h1 := Closed_1.chart_density_difference h ((B.prime_condition_change_point n.pt.1 h).exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent z).pt.2
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h1
  have h2 : B.T.toCommensurableSublatticeFamily.compact_chart_density_gluing (trdeg_of_independent_coordinate_polynomials h ((B.prime_condition_change_point n.pt.1 h).exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent z)).pt.1 =
      B.T.toCommensurableSublatticeFamily.compact_chart_density_gluing ((B.prime_condition_change_point n.pt.1 h).exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent z).pt.1 :=
    congrArg B.T.toCommensurableSublatticeFamily.compact_chart_density_gluing (change_point_fst h _)
  show B.T.toCommensurableSublatticeFamily.compact_chart_density_gluing (trdeg_of_independent_coordinate_polynomials h ((B.prime_condition_change_point n.pt.1 h).exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent z)).pt.1 = B.T.toCommensurableSublatticeFamily.compact_chart_density_gluing n.pt.1
  linarith

end ExtendedRiemannHypothesis_1.Sub_100

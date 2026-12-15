module
public import P.Cone_M68587
public import P.TangentMinorCrossIdentity_M83340
import P.MeasureComplFundamentalInterval_M70446

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.OrthogonalIdempotentDecomposition_1
open PrimeLocalAnalysis hiding tangent_minor_cross_identity
open number_field_zeta_condition.scale_lift_block_sum_laws

variable {p : ℕ} {U : Set ℝ} {η l μ : ℝ} {g : ℝ → ℝ≥0}

instance is_finite_measure_real_line : IsFiniteMeasure (rea_101 p) := by
  refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top (b := ∫⁻ _ in Set.Ico (1 : ℝ) p, 1) (by simp) ?_)
  refine setLIntegral_mono' measurableSet_Ico fun μ hμ => ?_
  exact ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ hμ.1)
theorem measure_compl_fundamental_interval : rea_101 p (Set.Ico 1 (p : ℝ))ᶜ = 0 := PrimeMeasureBounds_6.measure_compl_fundamental_interval
theorem almost_everywhere_avoids_countable_set {s : Set ℝ} (hs : s.Countable) : ∀ᵐ μ ∂rea_101 p, μ ∉ s :=
  (withDensity_absolutelyContinuous _ _).ae_le (hs.ae_notMem _)

theorem lo_lt_specialization (hη : 0 < η) (hl : 0 < l) : lo η l < specialize_at_vanishing_parameter η l := by
  rw [lo, specialize_at_vanishing_parameter]
  nlinarith
theorem window_endpoints_bounds (hη : 0 < η) (hl : 0 < l) (h : exists_group_factorization η l ⊆ Set.Ioo 2 (p / 2 : ℝ)) :
    2 ≤ lo η l ∧ specialize_at_vanishing_parameter η l ≤ p / 2 := (Set.Ioo_subset_Ioo_iff (lo_lt_specialization hη hl)).1 h
theorem elimination_data_of_window_bounds (hp : 7 ≤ p) (hη : 0 < η) (complex_coordinates : η < 1 / 4) (hl : 0 < l) (h : 2 ≤ lo η l ∧ specialize_at_vanishing_parameter η l ≤ p / 2) :
    HomogeneousEliminationData p η l := by
  rw [lo, specialize_at_vanishing_parameter] at h
  exact ⟨hp, hη, complex_coordinates, by nlinarith [h.1], by nlinarith [h.2]⟩

theorem sum_window_indicator_of_mem {Λ : Finset ℝ} (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → specialize_at_vanishing_parameter η l ≤ lo η l') (c : ℝ → ℝ≥0)
    (hl : l ∈ Λ) (hμ : μ ∈ exists_group_factorization η l) : (∑ l ∈ Λ, c l • window_indicator η l) μ = c l := by
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem l hl fun l' hl' e => by
    simp [window_indicator, Set.indicator_of_notMem fun hμ' => e (PrimeResidueMeasures.window_index_unique hd hl' hl hμ' hμ)]]
  simp [window_indicator, hμ]
theorem sum_window_indicator_of_not_mem {Λ : Finset ℝ} (c : ℝ → ℝ≥0) (hμ : ∀ l ∈ Λ, μ ∉ exists_group_factorization η l) :
    (∑ l ∈ Λ, c l • window_indicator η l) μ = 0 := by
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun l hl => by simp [window_indicator, hμ l hl]

def exists_exponential_counting_parameters (p : ℕ) (η : ℝ) : ℕ := ⌈p / (tangent_minor_cross_identity η - 1)⌉₊
open Classical in
def eli_100 (p : ℕ) (U : Set ℝ) (η : ℝ) : Finset ℝ :=
  ((Finset.range (exists_exponential_counting_parameters p η)).image (exists_balanced_affine_rescaling 1 η 2)).filter fun l => exists_group_factorization η l ⊆ U
def con_101 (p : ℕ) (U : Set ℝ) (η : ℝ) (g : ℝ → ℝ≥0) : ℝ → ℝ≥0 := ∑ l ∈ eli_100 p U η, g (lo η l) • window_indicator η l

theorem factorization_subset_of_mem (hl : l ∈ eli_100 p U η) : exists_group_factorization η l ⊆ U := by
  classical exact (Finset.mem_filter.1 hl).2
theorem exists_center_of_proper_1 (hl : l ∈ eli_100 p U η) : ∃ k, exists_balanced_affine_rescaling 1 η 2 k = l := by
  classical
  obtain ⟨k, -, e⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hl).1
  exact ⟨k, e⟩
theorem lift_eq_zero_outside (hμ : μ ∉ U) : con_101 p U η g μ = 0 :=
  sum_window_indicator_of_not_mem _ fun _ hl h => hμ (factorization_subset_of_mem hl h)

section scale_radius_condition_1
variable (hη : 0 < η) (complex_coordinates : η < 1 / 4)
include hη complex_coordinates

theorem pos_of_mem_prime_set (hl : l ∈ eli_100 p U η) : 0 < l := by
  obtain ⟨k, rfl⟩ := exists_center_of_proper_1 hl
  have := one_pos.trans (small_parameter_bounds hη complex_coordinates).1
  exact div_pos (by positivity) (by linarith)
theorem unique_elimination_index : ∀ l ∈ eli_100 p U η, ∀ l' ∈ eli_100 p U η, l < l' → specialize_at_vanishing_parameter η l ≤ lo η l' := by
  intro l hl l' hl' h
  obtain ⟨k, rfl⟩ := exists_center_of_proper_1 hl
  obtain ⟨k', rfl⟩ := exists_center_of_proper_1 hl'
  rw [balanced_rescaling_succ, lo_balanced_rescaling complex_coordinates]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (small_parameter_bounds hη complex_coordinates).1.le
    ((balanced_rescaling_strict_mono (by norm_num) hη complex_coordinates two_pos).lt_iff_lt.1 h)) (by norm_num)
theorem separated_prime_scales_of_interval (hp : 7 ≤ p) (hU : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) : PrimeResidueMeasures.SeparatedPrimeScales p η (eli_100 p U η) :=
  ⟨fun _ hl => elimination_data_of_window_bounds hp hη complex_coordinates (pos_of_mem_prime_set hη complex_coordinates hl)
    (window_endpoints_bounds hη (pos_of_mem_prime_set hη complex_coordinates hl) ((factorization_subset_of_mem hl).trans hU)), unique_elimination_index hη complex_coordinates⟩

theorem prime_le_exponential_bound : (p : ℝ) ≤ tangent_minor_cross_identity η ^ exists_exponential_counting_parameters p η := by
  have r := (small_parameter_bounds hη complex_coordinates).1
  have many : p / (tangent_minor_cross_identity η - 1) ≤ exists_exponential_counting_parameters p η := Nat.le_ceil _
  rw [div_le_iff₀ (by linarith)] at many
  linarith [one_add_mul_sub_le_pow (a := tangent_minor_cross_identity η) (by linarith) (exists_exponential_counting_parameters p η)]

theorem exists_nearby_point_realizing_lift (hμ : μ ∈ Set.Ioo 2 (p / 2 : ℝ)) (off : ∀ k : ℕ, μ ≠ 2 * tangent_minor_cross_identity η ^ k)
    (ball : Metric.closedBall μ (η * μ) ⊆ U) : ∃ x, dist x μ ≤ η * μ ∧ con_101 p U η g μ = g x := by
  classical
  obtain ⟨r₁, r₂, -⟩ := small_parameter_bounds hη complex_coordinates
  obtain ⟨k, low, high⟩ := exists_nat_pow_near (x := μ / 2) (by linarith [hμ.1]) r₁
  have pos : 0 < tangent_minor_cross_identity η ^ k := by positivity
  have h_loc_16945 : lo η (exists_balanced_affine_rescaling 1 η 2 k) = 2 * tangent_minor_cross_identity η ^ k := by rw [lo_balanced_rescaling complex_coordinates, one_mul]
  have h_loc_13620 : specialize_at_vanishing_parameter η (exists_balanced_affine_rescaling 1 η 2 k) = 2 * tangent_minor_cross_identity η ^ (k + 1) := by rw [balanced_rescaling_succ, one_mul]
  have mem : μ ∈ exists_group_factorization η (exists_balanced_affine_rescaling 1 η 2 k) := by
    rw [exists_group_factorization, h_loc_16945, h_loc_13620]
    exact ⟨lt_of_le_of_ne (by linarith) (off k).symm, by linarith⟩
  have short : 2 * tangent_minor_cross_identity η ^ (k + 1) - 2 * tangent_minor_cross_identity η ^ k ≤ η * μ := by
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left r₂ pos.le, mul_le_mul_of_nonneg_left low hη.le]
  have lt : k < exists_exponential_counting_parameters p η := by
    refine (pow_lt_pow_iff_right₀ r₁).1 (lt_of_lt_of_le ?_ (prime_le_exponential_bound hη complex_coordinates))
    linarith [hμ.1, hμ.2]
  have sub : exists_group_factorization η (exists_balanced_affine_rescaling 1 η 2 k) ⊆ U := fun x hx => ball (by
    rw [exists_group_factorization, h_loc_16945, h_loc_13620] at hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> linarith [hx.1, hx.2])
  refine ⟨_, ?_, sum_window_indicator_of_mem (unique_elimination_index hη complex_coordinates) _
    (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_range.2 lt), sub⟩) mem⟩
  rw [h_loc_16945, Real.dist_eq, abs_le]
  constructor <;> nlinarith [hμ.1]

theorem witt_level_representation_bound (hU : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) {C : ℝ≥0} (hC : ∀ x ∈ Set.Ico (1 : ℝ) p, g x ≤ C) (μ : ℝ) :
    con_101 p U η g μ ≤ C := by
  by_cases hμ : ∃ l ∈ eli_100 p U η, μ ∈ exists_group_factorization η l
  · obtain ⟨l, hl, hμ⟩ := hμ
    obtain ⟨low, high⟩ := window_endpoints_bounds hη (pos_of_mem_prime_set hη complex_coordinates hl) ((factorization_subset_of_mem hl).trans hU)
    refine (sum_window_indicator_of_mem (unique_elimination_index hη complex_coordinates) _ hl hμ).trans_le (hC _ ⟨by linarith, ?_⟩)
    linarith [hμ.1, hμ.2]
  · exact (sum_window_indicator_of_not_mem _ fun l hl h => hμ ⟨l, hl, h⟩).trans_le zero_le
end scale_radius_condition_1

def relation_term_weight (n : ℕ) : ℝ := 1 / (n + 1) / 5
theorem relation_weight_pos (n : ℕ) : 0 < relation_term_weight n := by unfold relation_term_weight; positivity
theorem relation_weight_lt_quarter (n : ℕ) : relation_term_weight n < 1 / 4 := by
  have : 1 / (n + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
  rw [relation_term_weight]
  linarith
theorem relation_weight_tendsto_zero : Tendsto relation_term_weight atTop (𝓝 0) := by
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 5
  rwa [zero_div] at this

theorem indexed_valuation_bound (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) (hg : Continuous g)
    (off : ∀ n k : ℕ, μ ≠ 2 * tangent_minor_cross_identity (relation_term_weight n) ^ k) :
    Tendsto (fun n => con_101 p U (relation_term_weight n) g μ) atTop (𝓝 (U.indicator g μ)) := by
  by_cases hμ : μ ∈ U
  · rw [Set.indicator_of_mem hμ]
    refine tendsto_def.2 fun V hV => ?_
    obtain ⟨r, hr, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (inter_mem (hU.mem_nhds hμ) (hg.continuousAt.preimage_mem_nhds hV))
    have small : Tendsto (fun n => relation_term_weight n * μ) atTop (𝓝 0) := by simpa using relation_weight_tendsto_zero.mul_const μ
    filter_upwards [small.eventually_le_const hr] with n hn
    obtain ⟨x, hx, e⟩ := exists_nearby_point_realizing_lift (g := g) (relation_weight_pos n) (relation_weight_lt_quarter n) (hU' hμ) (off n)
      ((Metric.closedBall_subset_closedBall hn).trans (sub.trans Set.inter_subset_left))
    rw [Set.mem_preimage, e]
    exact (sub (hx.trans hn)).2
  · simp only [lift_eq_zero_outside hμ, Set.indicator_of_notMem hμ, tendsto_const_nhds]

variable [Fact p.Prime]
theorem lift_measurable_bounded_on_interval : measurable_bounded_on_fundamental_interval p (con_101 p U η g) := PrimeResidueMeasures.measurable_bounded_weighted_sum fun l _ => (window_indicator_measurable_bounded_1 η l).smul _

theorem tendsto_integral_rescaled_step (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) (hg : Continuous g)
    (hg' : measurable_bounded_on_fundamental_interval p g) :
    Tendsto (fun n => ∫ μ, ((U.indicator g μ : ℝ≥0) - con_101 p U (relation_term_weight n) g μ : ℝ) ^ 2 ∂rea_101 p) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hg'.2
  have hC' : ∀ x ∈ Set.Ico (1 : ℝ) p, g x ≤ C := fun x hx => hC ⟨x, hx, rfl⟩
  have lim := tendsto_integral_of_dominated_convergence (μ := rea_101 p) (f := fun _ => (0 : ℝ))
    (F := fun n μ => ((U.indicator g μ : ℝ≥0) - con_101 p U (relation_term_weight n) g μ : ℝ) ^ 2) (fun _ => (C : ℝ) ^ 2)
    (fun n => ?_) (integrable_const _) (fun n => ?_) ?_
  · simpa using lim
  · exact (((hg'.1.indicator hU.measurableSet).coe_nnreal_real.sub
      lift_measurable_bounded_on_interval.1.coe_nnreal_real).pow_const 2).aestronglyMeasurable
  · filter_upwards [mem_ae_iff.2 (measure_compl_fundamental_interval (p := p))] with μ hμ
    have h₁ : ((U.indicator g μ : ℝ≥0) : ℝ) ≤ C := (Set.indicator_le_self U g μ).trans (hC' μ hμ)
    have h₂ : (con_101 p U (relation_term_weight n) g μ : ℝ) ≤ C := witt_level_representation_bound (relation_weight_pos n) (relation_weight_lt_quarter n) hU' hC' μ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine sq_le_sq' ?_ ?_ <;> linarith [(U.indicator g μ).coe_nonneg, (con_101 p U (relation_term_weight n) g μ).coe_nonneg]
  · filter_upwards [almost_everywhere_avoids_countable_set (p := p)
      (Set.countable_range fun q : ℕ × ℕ => 2 * tangent_minor_cross_identity (relation_term_weight q.1) ^ q.2)] with μ hμ
    have := NNReal.tendsto_coe.2 (indexed_valuation_bound hU hU' hg fun n k e => hμ ⟨(n, k), e.symm⟩)
    simpa using (this.const_sub ((U.indicator g μ : ℝ≥0) : ℝ)).pow 2

theorem exists_cell_measure_of_steps (hp : 7 ≤ p) (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) (hg : Continuous g)
    (hg' : measurable_bounded_on_fundamental_interval p g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (Λ : Finset ℝ), η < ε ∧ PrimeResidueMeasures.SeparatedPrimeScales p η Λ ∧ (∀ l ∈ Λ, exists_group_factorization η l ⊆ U) ∧
      ∫ μ, ((U.indicator g μ : ℝ≥0) - (∑ l ∈ Λ, g (lo η l) • window_indicator η l) μ : ℝ) ^ 2 ∂rea_101 p < ε := by
  obtain ⟨n, exists_integral_tuple_of_valuation_bound, close⟩ := ((relation_weight_tendsto_zero.eventually_lt_const hε).and
    ((tendsto_integral_rescaled_step hU hU' hg hg').eventually_lt_const hε)).exists
  exact ⟨relation_term_weight n, eli_100 p U (relation_term_weight n), exists_integral_tuple_of_valuation_bound, separated_prime_scales_of_interval (relation_weight_pos n) (relation_weight_lt_quarter n) hp hU',
    fun _ => factorization_subset_of_mem, close⟩

end Ari_102.Pri_101.OrthogonalIdempotentDecomposition_1

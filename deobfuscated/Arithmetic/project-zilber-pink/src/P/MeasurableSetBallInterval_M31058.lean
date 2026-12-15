module
public import P.TowerErrorProfileBound_M99931

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
namespace com_125

open com_125.ValuativeRankOneBounds MeasureTheory

private def continuous_weight_1 (B : ℕ) (c : ℝ) (d : ℕ) (y : ℝ) : ℝ := if d < scale_cutoff_2 B c y then 1 else 0

private def continuous_measure_profile (B A : ℕ) (j u w : ℝ) (a d : ℕ) : ℝ → ℝ :=
  (Set.Ioc j u).indicator fun μ =>
    (continuous_weight_1 B (integral_error_bound B A a) d (μ / w) - continuous_weight_1 B (integral_error_bound B A (a + 1)) d (μ / w)) / μ

private def ball_progression_weight (g : FiniteSetWithZeroAndFinset) (B A : ℕ) (w : ℝ) (a d i : ℕ) : ℝ :=
  continuous_weight_1 B (integral_error_bound B A (a + 1)) d (g.β * Real.exp (i * g.η) / w) -
    continuous_weight_1 B (integral_error_bound B A (a + 1)) d (g.β * Real.exp ((i + 1) * g.η) / w)

private def finite_ball_weight (g : FiniteSetWithZeroAndFinset) (B A : ℕ) (w : ℝ) (L I a d : ℕ) (μ : ℝ) : ℝ :=
  ∑ i ∈ Finset.Ico L I, (g.tendsto_centered_value_log i).indicator (fun x => ball_progression_weight g B A w a d i / x) μ

private theorem antitone_scale_cutoff (B : ℕ) (c : ℝ) : Antitone fun μ : ℝ => scale_cutoff_2 B c μ := by
  intro μ μ' h
  unfold scale_cutoff_2
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, hi.2.trans_le (indexed_mass_antitone B i h)⟩

private theorem measurable_continuous_weight_div (B : ℕ) (c : ℝ) (d : ℕ) {w : ℝ} (hw : 0 < w) :
    Measurable fun μ : ℝ => continuous_weight_1 B c d (μ / w) := by
  have hmono : Antitone fun μ : ℝ => scale_cutoff_2 B c (μ / w) :=
    fun x y hxy => antitone_scale_cutoff B c (div_le_div_of_nonneg_right hxy hw.le)
  have hm := hmono.measurable
  unfold continuous_weight_1
  exact Measurable.ite (hm (MeasurableSet.of_discrete (s := {n : ℕ | d < n}))) measurable_const
    measurable_const

private theorem continuous_weight_bounds (B : ℕ) (c : ℝ) (d : ℕ) (y : ℝ) : 0 ≤ continuous_weight_1 B c d y ∧ continuous_weight_1 B c d y ≤ 1 := by
  unfold continuous_weight_1
  split_ifs <;> norm_num

private theorem sum_continuous_weight_le_cutoff (B : ℕ) (c : ℝ) (n : ℕ) (y : ℝ) :
    ∑ d ∈ Finset.Ico 1 n, continuous_weight_1 B c d y ≤ scale_cutoff_2 B c y := by
  unfold continuous_weight_1
  rw [Finset.sum_boole]
  have hsub : (Finset.Ico 1 n).filter (fun d => d < scale_cutoff_2 B c y) ⊆ Finset.range (scale_cutoff_2 B c y) := by
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_range] at hd ⊢
    exact hd.2
  have h := Finset.card_le_card hsub
  rw [Finset.card_range] at h
  exact_mod_cast h

private theorem integrable_continuous_measure_profile {B A : ℕ} {j u w : ℝ} (hj : 0 < j) (hw : 0 < w) (a d : ℕ) :
    Integrable (continuous_measure_profile B A j u w a d) := by
  unfold continuous_measure_profile
  rw [integrable_indicator_iff measurableSet_Ioc]
  have hmeas : Measurable fun μ : ℝ =>
      (continuous_weight_1 B (integral_error_bound B A a) d (μ / w) - continuous_weight_1 B (integral_error_bound B A (a + 1)) d (μ / w)) / μ :=
    ((measurable_continuous_weight_div B _ d hw).sub (measurable_continuous_weight_div B _ d hw)).div measurable_id
  refine Measure.integrableOn_of_bounded (M := j⁻¹) ?_ hmeas.aestronglyMeasurable ?_
  · rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    have hμ0 : 0 < μ := lt_trans hj hμ.1
    have h1 := continuous_weight_bounds B (integral_error_bound B A a) d (μ / w)
    have h2 := continuous_weight_bounds B (integral_error_bound B A (a + 1)) d (μ / w)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hμ0]
    have habs : |continuous_weight_1 B (integral_error_bound B A a) d (μ / w) - continuous_weight_1 B (integral_error_bound B A (a + 1)) d (μ / w)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    calc _ ≤ 1 / μ := div_le_div_of_nonneg_right habs hμ0.le
      _ ≤ j⁻¹ := by
        rw [one_div]
        exact inv_anti₀ hj hμ.1.le

private theorem ball_scale_pos (g : FiniteSetWithZeroAndFinset) (i : ℕ) : 0 < g.β * Real.exp (i * g.η) :=
  mul_pos g.beta_condition (Real.exp_pos _)

private theorem truncated_weight_integrable_on (g : FiniteSetWithZeroAndFinset) (i : ℕ) (c : ℝ) :
    IntegrableOn (fun x : ℝ => c / x) (g.tendsto_centered_value_log i) := by
  have hp := ball_scale_pos g i
  have hc : ContinuousOn (fun x : ℝ => c / x)
      (Set.Icc (g.β * Real.exp (i * g.η)) (g.β * Real.exp ((i + 1) * g.η))) :=
    continuousOn_const.div continuousOn_id fun x hx => (lt_of_lt_of_le hp hx.1).ne'
  exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

private theorem measurable_set_ball_interval_1 (g : FiniteSetWithZeroAndFinset) (i : ℕ) : MeasurableSet (g.tendsto_centered_value_log i) := measurableSet_Ioc

private theorem integrable_ball_indicator_div (g : FiniteSetWithZeroAndFinset) (i : ℕ) (c : ℝ) :
    Integrable fun μ => (g.tendsto_centered_value_log i).indicator (fun x : ℝ => c / x) μ :=
  (integrable_indicator_iff (measurable_set_ball_interval_1 g i)).2 (truncated_weight_integrable_on g i c)

private theorem integrable_mesh_sum (g : FiniteSetWithZeroAndFinset) (B A : ℕ) (w : ℝ) (L I a d : ℕ) :
    Integrable (finite_ball_weight g B A w L I a d) := by
  unfold finite_ball_weight
  exact integrable_finsetSum _ fun i _ => integrable_ball_indicator_div g i _

private theorem exponential_interval_indicator_integral (g : FiniteSetWithZeroAndFinset) (i : ℕ) (c : ℝ) :
    ∫ x in g.tendsto_centered_value_log i, c / x = c * g.η := by
  have hp := ball_scale_pos g i
  have hq : 0 < g.β * Real.exp ((i + 1) * g.η) := mul_pos g.beta_condition (Real.exp_pos _)
  have hpq : g.β * Real.exp (i * g.η) ≤ g.β * Real.exp ((i + 1) * g.η) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [g.inv_sq_pos])) g.beta_condition.le
  unfold FiniteSetWithZeroAndFinset.tendsto_centered_value_log
  rw [← intervalIntegral.integral_of_le hpq]
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hp hq, mul_div_mul_left _ _ g.beta_condition.ne',
    ← Real.exp_sub, Real.log_exp]
  ring

private theorem mesh_sum_apply (g : FiniteSetWithZeroAndFinset) (B A : ℕ) (w : ℝ) (L I a d : ℕ) :
    ∫ μ in Set.Ioi (0 : ℝ), finite_ball_weight g B A w L I a d μ = ∑ i ∈ Finset.Ico L I, ball_progression_weight g B A w a d i * g.η := by
  unfold finite_ball_weight
  rw [integral_finsetSum _ fun i _ => (integrable_ball_indicator_div g i _).integrableOn]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsub : g.tendsto_centered_value_log i ⊆ Set.Ioi 0 := fun x hx => lt_trans (ball_scale_pos g i) hx.1
  rw [setIntegral_indicator (measurable_set_ball_interval_1 g i), Set.inter_eq_right.2 hsub, exponential_interval_indicator_integral]

private theorem continuous_weight_difference_eq (g : FiniteSetWithZeroAndFinset) (B A : ℕ) (w : ℝ) (a d : ℕ) {L I : ℕ} (h_loc_6367 : L ≤ I) :
    ∑ i ∈ Finset.Ico L I, ball_progression_weight g B A w a d i =
      continuous_weight_1 B (integral_error_bound B A (a + 1)) d (g.β * Real.exp (L * g.η) / w) -
        continuous_weight_1 B (integral_error_bound B A (a + 1)) d (g.β * Real.exp (I * g.η) / w) := by
  induction I, h_loc_6367 using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, ih]
    unfold ball_progression_weight
    push_cast
    ring

private theorem mesh_coefficient_sum_le (g : FiniteSetWithZeroAndFinset) (B A : ℕ) {w : ℝ} (hw : 0 < w) (a n : ℕ) {L I : ℕ}
    (h_loc_6367 : L ≤ I) :
    ∑ d ∈ Finset.Ico 1 n, ∑ i ∈ Finset.Ico L I, ball_progression_weight g B A w a d i ≤ (finite_measure_bound_3 B : ℝ) / 8 + 3 := by
  simp_rw [continuous_weight_difference_eq g B A w a _ h_loc_6367]
  set y := g.β * Real.exp (L * g.η) / w
  have hy : 0 < y := div_pos (ball_scale_pos g L) hw
  have hc : 0 ≤ integral_error_bound B A (a + 1) := by
    unfold integral_error_bound measure_threshold
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num)
      (Real.log_nonneg (by unfold finite_measure_bound_3; norm_cast; omega)))) (Nat.cast_nonneg _)
  calc _ ≤ ∑ d ∈ Finset.Ico 1 n, continuous_weight_1 B (integral_error_bound B A (a + 1)) d y :=
        Finset.sum_le_sum fun d _ => by linarith [(continuous_weight_bounds B (integral_error_bound B A (a + 1)) d
          (g.β * Real.exp (I * g.η) / w)).1]
    _ ≤ scale_cutoff_2 B (integral_error_bound B A (a + 1)) y := sum_continuous_weight_le_cutoff _ _ _ _
    _ ≤ hom_congruence_of_trace_nondegenerate B (integral_error_bound B A (a + 1)) y := by
        unfold hom_congruence_of_trace_nondegenerate
        exact_mod_cast le_max_right _ _
    _ ≤ _ := polynomial_cost_le_iterate hc hy

private theorem integral_profile_le_log {B A m' : ℕ} {j u w : ℝ} (hj : 0 < j) (h_loc_21321 : j ≤ u) (hw : 0 < w)
    (h_exists_53 : finite_measure_bound_3 B ≤ m') (n : ℕ) :
    ∑ a ∈ Finset.range A, ∑ d ∈ Finset.Ico 1 n, ∫ μ in Set.Ioi (0 : ℝ), continuous_measure_profile B A j u w a d μ ≤
      m' * Real.log (u / j) := by
  have hint := fun a d => integrable_continuous_measure_profile (B := B) (A := A) (u := u) hj hw a d
  have hswap : ∑ a ∈ Finset.range A, ∑ d ∈ Finset.Ico 1 n, ∫ μ in Set.Ioi (0 : ℝ), continuous_measure_profile B A j u w a d μ =
      ∫ μ in Set.Ioi (0 : ℝ), ∑ a ∈ Finset.range A, ∑ d ∈ Finset.Ico 1 n, continuous_measure_profile B A j u w a d μ := by
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun d _ => (hint a d).integrableOn]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun d _ => (hint a d).integrableOn]
  have hu : 0 < u := lt_of_lt_of_le hj h_loc_21321
  have noe_100 : IntegrableOn (fun x : ℝ => (m' : ℝ) / x) (Set.Ioc j u) := by
    have hc : ContinuousOn (fun x : ℝ => (m' : ℝ) / x) (Set.Icc j u) :=
      continuousOn_const.div continuousOn_id fun x hx => (lt_of_lt_of_le hj hx.1).ne'
    exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [hswap]
  calc _ ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc j u).indicator (fun x : ℝ => (m' : ℝ) / x) μ := by
        refine setIntegral_mono
          (integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun d _ => hint a d).integrableOn
          ((integrable_indicator_iff measurableSet_Ioc).2 noe_100).integrableOn fun μ => ?_
        by_cases hμ : μ ∈ Set.Ioc j u
        · have hμ0 : 0 < μ := lt_trans hj hμ.1
          simp only [continuous_measure_profile, Set.indicator_of_mem hμ]
          rw [Finset.sum_comm]
          simp_rw [← Finset.sum_div]
          apply div_le_div_of_nonneg_right _ hμ0.le
          have h_mem_1115 : ∀ d, ∑ a ∈ Finset.range A, (continuous_weight_1 B (integral_error_bound B A a) d (μ / w) -
              continuous_weight_1 B (integral_error_bound B A (a + 1)) d (μ / w)) =
              continuous_weight_1 B (integral_error_bound B A 0) d (μ / w) - continuous_weight_1 B (integral_error_bound B A A) d (μ / w) :=
            fun d => Finset.sum_range_sub' (fun a => continuous_weight_1 B (integral_error_bound B A a) d (μ / w)) A
          simp_rw [h_mem_1115]
          calc _ ≤ ∑ d ∈ Finset.Ico 1 n, continuous_weight_1 B (integral_error_bound B A 0) d (μ / w) :=
                Finset.sum_le_sum fun d _ => by
                  linarith [(continuous_weight_bounds B (integral_error_bound B A A) d (μ / w)).1]
            _ ≤ scale_cutoff_2 B (integral_error_bound B A 0) (μ / w) := sum_continuous_weight_le_cutoff _ _ _ _
            _ ≤ (finite_measure_bound_3 B : ℝ) := by
                exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range _).le
            _ ≤ m' := by exact_mod_cast h_exists_53
        · simp [continuous_measure_profile, Set.indicator_of_notMem hμ]
    _ = m' * Real.log (u / j) := by
        have hsub : Set.Ioc j u ⊆ Set.Ioi 0 := fun x hx => lt_trans hj hx.1
        rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 hsub,
          ← intervalIntegral.integral_of_le h_loc_21321]
        simp_rw [div_eq_mul_inv]
        rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hj hu, div_eq_mul_inv]

section
variable {κ : ℕ} {ω : indexed_polynomial_family_parameter_condition} {g : FiniteSetWithZeroAndFinset} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ} {iA is_term_binary_apply : ℕ → ℕ}

def binary_scale_weight (hT : FiniteBallScaleParameters g L m (2 ^ h) k wd r iA is_term_binary_apply) (ℓ : ℝ) (α a : Fin (2 ^ h)) (d : ℕ) : ℝ :=
  ∫ μ in Set.Ioi (0 : ℝ),
    ((tower_error_profile m (2 ^ h) k wd (r α) (ball_weight_function g L m ℓ wd) (tower_constants_at hT α a α.isLt) α a d μ : ℝ) -
      ((tower_constants_at hT α a α.isLt).measure_profile (iA α) d μ : ℝ)) ^ 2 / μ

private theorem finite_error_le_integral (hR : MeasureParameterBounds κ ω g L m h k Y ℓ S G wd)
    (hT : FiniteBallScaleParameters g L m (2 ^ h) k wd r iA is_term_binary_apply) (hE : finite_ball_bound_condition g L m h ℓ wd iA is_term_binary_apply)
    (α a : Fin (2 ^ h)) {d : ℕ} (hd : 1 ≤ d) :
    binary_scale_weight hT ℓ α a d ≤
      (∫ μ in Set.Ioi (0 : ℝ), continuous_measure_profile (measure_index_bound m) (2 ^ h) (g.ball_scale_bound L)
          (g.β * Real.exp (iA α * g.η)) (r α * wd) a d μ) +
        ∫ μ in Set.Ioi (0 : ℝ), finite_ball_weight g (measure_index_bound m) (2 ^ h) (r α * wd) L (iA α) a d μ := by
  have hj : 0 < g.ball_scale_bound L := mul_pos g.beta_condition (Real.exp_pos _)
  have h_loc_11880 := hT.mem_iff_sub_const_bounded α α.isLt
  have hw : 0 < r α * wd := mul_pos (by linarith [h_loc_11880.1]) hT.coordinate_weight_pos_1
  have h1 := integrable_continuous_measure_profile (B := measure_index_bound m) (A := 2 ^ h) (u := g.β * Real.exp (iA α * g.η)) hj hw a d
  have h2 := integrable_mesh_sum g (measure_index_bound m) (2 ^ h) (r α * wd) L (iA α) a d
  rw [← integral_add h1.integrableOn h2.integrableOn]
  refine integral_mono_of_nonneg ?_ (h1.add h2).integrableOn ?_
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    exact div_nonneg (sq_nonneg _) (le_of_lt hμ)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    have hμ0 : 0 < μ := hμ
    beta_reduce
    by_cases h_loc_6509 : μ ≤ g.ball_scale_bound L
    · rw [tower_error_profile_bound hR hT hE α a d hμ0 h_loc_6509]
      have hf : continuous_measure_profile (measure_index_bound m) (2 ^ h) (g.ball_scale_bound L) (g.β * Real.exp (iA α * g.η)) (r α * wd) a d μ
          = 0 := Set.indicator_of_notMem (fun h' => not_lt.2 h_loc_6509 h'.1) _
      have ht : finite_ball_weight g (measure_index_bound m) (2 ^ h) (r α * wd) L (iA α) a d μ = 0 := by
        unfold finite_ball_weight
        refine Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem (fun h' => ?_) _
        have h_loc_11844 : L ≤ i := (Finset.mem_Ico.1 hi).1
        have hle : g.ball_scale_bound L ≤ g.β * Real.exp (i * g.η) := by
          unfold FiniteSetWithZeroAndFinset.ball_scale_bound FiniteSetWithZeroAndFinset.finite_ball_bound
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
            (by exact_mod_cast h_loc_11844) g.inv_sq_pos.le)) g.beta_condition.le
        exact absurd (lt_of_le_of_lt hle h'.1) (not_lt.2 h_loc_6509)
      simp [hf, ht]
    · have h_lt_498 : g.ball_scale_bound L < μ := lt_of_not_ge h_loc_6509
      refine (div_le_div_of_nonneg_right (tower_error_above_cutoff hR hT hE α a hd h_lt_498) hμ0.le).trans
        (le_of_eq ?_)
      rw [add_div, Finset.sum_div]
      congr 1
      · unfold continuous_measure_profile continuous_weight_1
        by_cases h_ne_zero_69 : μ ≤ g.β * Real.exp (iA α * g.η)
        · rw [Set.indicator_of_mem (show μ ∈ Set.Ioc (g.ball_scale_bound L) _ from ⟨h_lt_498, h_ne_zero_69⟩)]
          simp [h_ne_zero_69]
        · rw [Set.indicator_of_notMem (fun h' => h_ne_zero_69 h'.2)]
          simp [h_ne_zero_69]
      · unfold finite_ball_weight
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h_loc_12518 : μ ∈ g.tendsto_centered_value_log i
        · rw [Set.indicator_of_mem h_loc_12518, Set.indicator_of_mem h_loc_12518, Pi.one_apply, one_mul]
          rfl
        · rw [Set.indicator_of_notMem h_loc_12518, Set.indicator_of_notMem h_loc_12518, zero_mul, zero_div]

theorem sum_finite_error_le (hR : MeasureParameterBounds κ ω g L m h k Y ℓ S G wd)
    (hT : FiniteBallScaleParameters g L m (2 ^ h) k wd r iA is_term_binary_apply) (hE : finite_ball_bound_condition g L m h ℓ wd iA is_term_binary_apply)
    (α : Fin (2 ^ h)) :
    ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.Ico 1 (2 * m), binary_scale_weight hT ℓ α a d ≤
      m * (Real.log ((m : ℝ) * wd / g.ball_scale_bound L) + 1) + (2 : ℝ) ^ h * g.η * ((m : ℝ) / 8 + 3) := by
  have hα := α.isLt
  have hj : 0 < g.ball_scale_bound L := mul_pos g.beta_condition (Real.exp_pos _)
  have h_loc_11880 := hT.mem_iff_sub_const_bounded α hα
  have hw : 0 < r α * wd := mul_pos (by linarith [h_loc_11880.1]) hT.coordinate_weight_pos_1
  have h_loc_18223 := hT.coordinate_weight_pos_1
  have h_loc_10509 := hE.1 α hα
  have h_le_4147 : 12 ≤ m := hT.m_ge
  have hm : (12 : ℝ) ≤ m := by exact_mod_cast h_le_4147
  have h_exists_53 : finite_measure_bound_3 (measure_index_bound m) ≤ m := by
    unfold finite_measure_bound_3 measure_index_bound
    omega
  have h_loc_6367 : L ≤ iA α := (hT.tiles α hα).1
  have h_le_538 : g.ball_scale_bound L ≤ wd := by
    have hp : (1 : ℝ) ≤ (m : ℝ) ^ (40 * κ + 2) := one_le_pow₀ (by linarith)
    exact le_trans (le_mul_of_one_le_right hj.le hp) hR.half_le_step
  have h_loc_21321 : g.ball_scale_bound L ≤ g.β * Real.exp (iA α * g.η) := by
    have h_lt_1131 := h_loc_10509.2.2.1
    nlinarith
  have h_loc_17493 : 0 < (m : ℝ) * wd / g.ball_scale_bound L := div_pos (by positivity) hj
  have exh_100 : Real.log (g.β * Real.exp (iA α * g.η) / g.ball_scale_bound L) ≤
      Real.log ((m : ℝ) * wd / g.ball_scale_bound L) + 1 := by
    have he : 1.3 * Real.exp g.η ≤ Real.exp 1 := by
      have h1 : Real.exp 1 = Real.exp (1 - g.η) * Real.exp g.η := by
        rw [← Real.exp_add]
        ring_nf
      have h2 : (1 - g.η) + 1 ≤ Real.exp (1 - g.η) := Real.add_one_le_exp _
      have h3 := g.scale_eq_4
      rw [h1]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    have hu := h_loc_10509.2.2.2.1
    have hle : g.β * Real.exp (iA α * g.η) / g.ball_scale_bound L ≤ (m : ℝ) * wd / g.ball_scale_bound L * Real.exp 1 := by
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hj.le
      calc _ ≤ 1.3 * ((m : ℝ) * wd) * Real.exp g.η := hu
        _ = ((m : ℝ) * wd) * (1.3 * Real.exp g.η) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
    calc _ ≤ Real.log ((m : ℝ) * wd / g.ball_scale_bound L * Real.exp 1) :=
          Real.log_le_log (div_pos (lt_of_lt_of_le hj h_loc_21321) hj) hle
      _ = _ := by rw [Real.log_mul h_loc_17493.ne' (Real.exp_pos _).ne', Real.log_exp]
  have h_loc_15793 : ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.Ico 1 (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
      continuous_measure_profile (measure_index_bound m) (2 ^ h) (g.ball_scale_bound L) (g.β * Real.exp (iA α * g.η)) (r α * wd) a d μ ≤
      m * (Real.log ((m : ℝ) * wd / g.ball_scale_bound L) + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun a => ∑ d ∈ Finset.Ico 1 (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
      continuous_measure_profile (measure_index_bound m) (2 ^ h) (g.ball_scale_bound L) (g.β * Real.exp (iA α * g.η)) (r α * wd) a d μ)]
    exact (integral_profile_le_log hj h_loc_21321 hw h_exists_53 _).trans
      (mul_le_mul_of_nonneg_left exh_100 (Nat.cast_nonneg _))
  have h_loc_13279 : ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.Ico 1 (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
      finite_ball_weight g (measure_index_bound m) (2 ^ h) (r α * wd) L (iA α) a d μ ≤
      (2 : ℝ) ^ h * g.η * ((m : ℝ) / 8 + 3) := by
    have bounded_field_representation_one : ∀ a : Fin (2 ^ h), ∑ d ∈ Finset.Ico 1 (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
        finite_ball_weight g (measure_index_bound m) (2 ^ h) (r α * wd) L (iA α) a d μ ≤ g.η * ((m : ℝ) / 8 + 3) := by
      intro a
      simp_rw [mesh_sum_apply, ← Finset.sum_mul]
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ g.inv_sq_pos.le
      refine (mesh_coefficient_sum_le g _ _ hw _ _ h_loc_6367).trans ?_
      have : (finite_measure_bound_3 (measure_index_bound m) : ℝ) ≤ m := by exact_mod_cast h_exists_53
      linarith
    calc _ ≤ ∑ _a : Fin (2 ^ h), g.η * ((m : ℝ) / 8 + 3) := Finset.sum_le_sum fun a _ => bounded_field_representation_one a
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
  calc _ ≤ ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.Ico 1 (2 * m),
        ((∫ μ in Set.Ioi (0 : ℝ), continuous_measure_profile (measure_index_bound m) (2 ^ h) (g.ball_scale_bound L)
            (g.β * Real.exp (iA α * g.η)) (r α * wd) a d μ) +
          ∫ μ in Set.Ioi (0 : ℝ), finite_ball_weight g (measure_index_bound m) (2 ^ h) (r α * wd) L (iA α) a d μ) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun d hd =>
          finite_error_le_integral hR hT hE α a (Finset.mem_Ico.1 hd).1
    _ = _ := by simp only [Finset.sum_add_distrib]
    _ ≤ _ := add_le_add h_loc_15793 h_loc_13279

end

end com_125

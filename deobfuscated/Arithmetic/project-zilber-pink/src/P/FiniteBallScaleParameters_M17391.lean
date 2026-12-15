module
public import P.BallScaleBound_M18546
public import P.MeasureProfileApproximation_M61043

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open com_125.ValuativeRankOneBounds

def measure_index_bound (m : ℕ) : ℕ := m / 4 - 1

def finite_count_bound (m A k a : ℕ) : ℕ := hom_congruence_of_trace_nondegenerate (measure_index_bound m) (integral_error_bound (measure_index_bound m) A a) (1 / (2 * k))

def finite_ball_iteration_bound (g : FiniteSetWithZeroAndFinset) (L m A k : ℕ) (wd r : ℝ) (is_term_binary_apply a i : ℕ) : ℕ :=
  if i < L then finite_count_bound m A k a
  else if i < is_term_binary_apply then
    hom_congruence_of_trace_nondegenerate (measure_index_bound m) (integral_error_bound (measure_index_bound m) A (a + 1)) (g.β * Real.exp (i * g.η) / (r * wd))
  else 0

def profile_weight (m A : ℕ) (wd r : ℝ) (a : ℕ) (μ : ℝ) : ℝ :=
  depth (finite_measure_bound_3 (measure_index_bound m)) (integral_error_bound (measure_index_bound m) A (a + 1)) (μ / (r * wd)) / (μ / (r * wd))

structure FiniteBallScaleParameters (g : FiniteSetWithZeroAndFinset) (L m A k : ℕ) (wd : ℝ) (r : ℕ → ℝ) (iA is_term_binary_apply : ℕ → ℕ) : Prop where
  m_ge : 12 ≤ m
  cartan_matrix_a_pos_def : 1 ≤ A
  index_le_bound : m ≤ A
  length_pos_1 : 1 ≤ L
  order_mul_eta_le_one : (m : ℝ) * g.η ≤ 1
  k_pos : 1 ≤ k
  coordinate_weight_pos_1 : 0 < wd
  mem_iff_sub_const_bounded : ∀ α < A, r α ∈ Set.Icc (3 / 4 : ℝ) 2
  tiles : ∀ α < A, L ≤ iA α ∧ iA α ≤ is_term_binary_apply α ∧ is_term_binary_apply α ≤ g.K
  inv_double_le_measure_ratio : ∀ α < A, 1 / (2 * (k : ℝ)) ≤ g.ball_scale_bound L / (r α * wd)
  top_eq : ∀ α < A, r α * ((m : ℝ) ^ 2 * wd) = g.β * Real.exp (is_term_binary_apply α * g.η)
  mul_lower_le_error : ∀ α < A, 2 * (m * wd) / 3 ≤ g.β * Real.exp (iA α * g.η)

private lemma two_le_measure_index_bound_2 {m : ℕ} (hm : 12 ≤ m) : 2 ≤ measure_index_bound m := by
  unfold measure_index_bound; omega

private lemma measure_index_le {m : ℕ} (hm : 12 ≤ m) : (finite_measure_bound_3 (measure_index_bound m) : ℝ) ≤ m := by
  have : finite_measure_bound_3 (measure_index_bound m) ≤ m := by unfold finite_measure_bound_3 measure_index_bound; omega
  exact_mod_cast this

private lemma one_le_finite_measure_bound (B₁ : ℕ) : (1 : ℝ) ≤ finite_measure_bound_3 B₁ := by
  have : 1 ≤ finite_measure_bound_3 B₁ := by unfold finite_measure_bound_3; omega
  exact_mod_cast this

private lemma measure_threshold_nonneg_1 (B₁ : ℕ) : 0 ≤ measure_threshold B₁ := by
  unfold measure_threshold
  exact mul_nonneg (by norm_num) (Real.log_nonneg (one_le_finite_measure_bound B₁))

private lemma integral_error_nonneg_1 (B₁ A a : ℕ) : 0 ≤ integral_error_bound B₁ A a := by
  unfold integral_error_bound
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (measure_threshold_nonneg_1 B₁)) (Nat.cast_nonneg _)

private lemma integral_error_bound_mono (B₁ A : ℕ) {a b : ℕ} (hab : a ≤ b) :
    integral_error_bound B₁ A a ≤ integral_error_bound B₁ A b := by
  unfold integral_error_bound
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hab) (measure_threshold_nonneg_1 B₁)

private lemma depth_count_antitone (B₁ : ℕ) {c c' : ℝ} (hc : c ≤ c') (μ : ℝ) :
    hom_congruence_of_trace_nondegenerate B₁ c' μ ≤ hom_congruence_of_trace_nondegenerate B₁ c μ := by
  unfold hom_congruence_of_trace_nondegenerate scale_cutoff_2
  apply max_le_max (le_refl 1)
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, lt_of_le_of_lt hc hi.2⟩

private lemma ball_endpoint_mono (g : FiniteSetWithZeroAndFinset) {s t : ℝ} (hst : s ≤ t) :
    g.β * Real.exp (s * g.η) ≤ g.β * Real.exp (t * g.η) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hst g.inv_sq_pos.le)) g.beta_condition.le

private lemma ball_scale_bound_eq (g : FiniteSetWithZeroAndFinset) (L : ℕ) : g.ball_scale_bound L = g.β * Real.exp (L * g.η) := rfl

private lemma integral_error_le_finite_count (m A k a : ℕ) {y : ℝ} (hy : 1 / (2 * (k : ℝ)) ≤ y) :
    hom_congruence_of_trace_nondegenerate (measure_index_bound m) (integral_error_bound (measure_index_bound m) A (a + 1)) y ≤ finite_count_bound m A k a := by
  unfold finite_count_bound
  exact (depth_count_antitone _ (integral_error_bound_mono _ _ (Nat.le_succ a)) y).trans
    (trace_congruence_antitone _ _ hy)

theorem h_arg_4371.finite_ball_iteration_antitone {g : FiniteSetWithZeroAndFinset} {L m A k : ℕ} {wd : ℝ} {r : ℕ → ℝ} {iA is_term_binary_apply : ℕ → ℕ}
    (h : FiniteBallScaleParameters g L m A k wd r iA is_term_binary_apply) {α : ℕ} (hα : α < A) (a : ℕ) :
    Antitone (finite_ball_iteration_bound g L m A k wd (r α) (is_term_binary_apply α) a) := by
  have hr : 0 < r α * wd := mul_pos (by linarith [(h.mem_iff_sub_const_bounded α hα).1]) h.coordinate_weight_pos_1
  intro i j hij
  simp only [finite_ball_iteration_bound]
  by_cases hj : j < L
  · simp only [hj, lt_of_le_of_lt hij hj, ↓reduceIte, le_refl]
  · by_cases h_loc_6798 : j < is_term_binary_apply α
    · simp only [hj, h_loc_6798, ↓reduceIte]
      by_cases hi : i < L
      · simp only [hi, ↓reduceIte]
        apply integral_error_le_finite_count
        refine (h.inv_double_le_measure_ratio α hα).trans (div_le_div_of_nonneg_right ?_ hr.le)
        rw [ball_scale_bound_eq]
        exact ball_endpoint_mono g (by exact_mod_cast (not_lt.mp hj))
      · simp only [hi, lt_of_le_of_lt hij h_loc_6798, ↓reduceIte]
        exact trace_congruence_antitone _ _
          (div_le_div_of_nonneg_right (ball_endpoint_mono g (by exact_mod_cast hij)) hr.le)
    · simp only [hj, h_loc_6798, ↓reduceIte]
      exact Nat.zero_le _

private lemma measure_index_integral_error_bound {m : ℕ} (hm : 12 ≤ m) (A a : ℕ) {y : ℝ} (hy : 0 < y) :
    depth (finite_measure_bound_3 (measure_index_bound m) : ℝ) (integral_error_bound (measure_index_bound m) A (a + 1)) y / y ≤
        hom_congruence_of_trace_nondegenerate (measure_index_bound m) (integral_error_bound (measure_index_bound m) A (a + 1)) y ∧
      (hom_congruence_of_trace_nondegenerate (measure_index_bound m) (integral_error_bound (measure_index_bound m) A (a + 1)) y : ℝ) ≤
        depth (finite_measure_bound_3 (measure_index_bound m) : ℝ) (integral_error_bound (measure_index_bound m) A (a + 1)) y / y + 6 := by
  have hB := two_le_measure_index_bound_2 hm
  have h1 := depth_le_mul_count hB (integral_error_nonneg_1 (measure_index_bound m) A (a + 1)) hy
  have h2 := mul_count_le_depth_add hB (integral_error_nonneg_1 (measure_index_bound m) A (a + 1)) hy
  constructor
  · rw [div_le_iff₀ hy]
    linarith
  · rw [show depth (finite_measure_bound_3 (measure_index_bound m) : ℝ) (integral_error_bound (measure_index_bound m) A (a + 1)) y / y + 6 =
        (depth (finite_measure_bound_3 (measure_index_bound m) : ℝ) (integral_error_bound (measure_index_bound m) A (a + 1)) y + 6 * y) / y by
        rw [add_div, mul_div_assoc, div_self hy.ne', mul_one], le_div_iff₀ hy]
    linarith

def tower_constants_at {g : FiniteSetWithZeroAndFinset} {L m A k : ℕ} {wd : ℝ} {r : ℕ → ℝ} {iA is_term_binary_apply : ℕ → ℕ}
    (h : FiniteBallScaleParameters g L m A k wd r iA is_term_binary_apply) (α a : ℕ) (hα : α < A) : Tow_100 g L where
  exists_common_period_mod_ideal := finite_ball_iteration_bound g L m A k wd (r α) (is_term_binary_apply α) a
  anti := h_arg_4371.finite_ball_iteration_antitone h hα a
  flat := by
    intro i hi
    have := h.length_pos_1
    unfold finite_ball_iteration_bound
    split_ifs <;> first | rfl | omega
  zero := by
    intro i hi
    have := h.tiles α hα
    unfold finite_ball_iteration_bound
    split_ifs <;> first | rfl | omega

variable {g : FiniteSetWithZeroAndFinset} {L m A k : ℕ} {wd : ℝ} {r : ℕ → ℝ} {iA is_term_binary_apply : ℕ → ℕ} (h : FiniteBallScaleParameters g L m A k wd r iA is_term_binary_apply)
include h

private lemma weight_pos_and_ratio_ge {α : ℕ} (hα : α < A) {μ : ℝ} (hμ : g.ball_scale_bound L ≤ μ) :
    0 < r α * wd ∧ 0 < μ ∧ 1 / (2 * (k : ℝ)) ≤ μ / (r α * wd) := by
  have hr0 : 0 < r α := by linarith [(h.mem_iff_sub_const_bounded α hα).1]
  have hrw := mul_pos hr0 h.coordinate_weight_pos_1
  have hj : 0 < g.ball_scale_bound L := by
    rw [ball_scale_bound_eq]
    exact mul_pos g.beta_condition (Real.exp_pos _)
  exact ⟨hrw, hj.trans_le hμ, (h.inv_double_le_measure_ratio α hα).trans (div_le_div_of_nonneg_right hμ hrw.le)⟩

theorem tower_constants_n {α : ℕ} (hα : α < A) (a : ℕ) : (tower_constants_at h α a hα).n = finite_count_bound m A k a := by
  have := h.length_pos_1
  show finite_ball_iteration_bound g L m A k wd (r α) (is_term_binary_apply α) a 0 = _
  unfold finite_ball_iteration_bound
  split_ifs <;> first | rfl | omega

theorem ball_iteration_eq_one {α : ℕ} (hα : α < A) (a : ℕ) {i : ℕ} (hi : iA α ≤ i) (hi' : i < is_term_binary_apply α) :
    finite_ball_iteration_bound g L m A k wd (r α) (is_term_binary_apply α) a i = 1 := by
  obtain ⟨h_loc_11844, -, -⟩ := h.tiles α hα
  have rea_104 := (h.mem_iff_sub_const_bounded α hα).2
  have hr0 : 0 < r α := by linarith [(h.mem_iff_sub_const_bounded α hα).1]
  have h_loc_18223 := h.coordinate_weight_pos_1
  have hmw := measure_index_le h.m_ge
  have hei_109 := (h.mul_lower_le_error α hα).trans (ball_endpoint_mono g (by exact_mod_cast hi : (iA α : ℝ) ≤ i))
  have h_loc_23611 : ¬ i < L := by omega
  unfold finite_ball_iteration_bound
  simp only [h_loc_23611, hi', ↓reduceIte]
  apply hom_congruence_eq_one_1 (integral_error_nonneg_1 _ _ _)
  rw [le_div_iff₀ (mul_pos hr0 h_loc_18223)]
  nlinarith [mul_nonneg (sub_nonneg.2 hmw) (mul_nonneg hr0.le h_loc_18223.le),
    mul_nonneg (sub_nonneg.2 rea_104) (mul_nonneg h_loc_18223.le (Nat.cast_nonneg (α := ℝ) m))]

theorem finite_count_bound_le_twice (a : ℕ) (ha : a < A) : finite_count_bound m A k a ≤ 2 * m := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (by have := h.k_pos; omega)
  have hμ : (0 : ℝ) < 1 / (2 * (k : ℝ)) := div_pos one_pos (by linarith)
  have hle := polynomial_cost_le_iterate (B₁ := measure_index_bound m) (integral_error_nonneg_1 (measure_index_bound m) A a) hμ
  have hmw := measure_index_le h.m_ge
  have hm : (12 : ℝ) ≤ m := by exact_mod_cast h.m_ge
  have : (finite_count_bound m A k a : ℝ) ≤ 2 * m := by
    unfold finite_count_bound
    linarith
  exact_mod_cast this

theorem measurable_profile_weight (α a : ℕ) : Measurable (profile_weight m A wd (r α) a) := by
  have hmono : Monotone (depth (finite_measure_bound_3 (measure_index_bound m) : ℝ) (integral_error_bound (measure_index_bound m) A (a + 1))) :=
    depth_monotone (by linarith [one_le_finite_measure_bound (measure_index_bound m)]) (integral_error_nonneg_1 _ _ _)
  have coefficient_linear_map_3 : Measurable fun μ : ℝ => μ / (r α * wd) := measurable_id.div_const _
  exact (hmono.measurable.comp coefficient_linear_map_3).div coefficient_linear_map_3

theorem profile_weight_bounds {α a : ℕ} (hα : α < A) (ha : a < A) {μ : ℝ} (hμ : g.ball_scale_bound L ≤ μ) :
    0 ≤ profile_weight m A wd (r α) a μ ∧ profile_weight m A wd (r α) a μ ≤ min (m : ℝ) (m * wd / μ) := by
  obtain ⟨hrw, hμ0, -⟩ := weight_pos_and_ratio_ge h hα hμ
  have rea_104 := (h.mem_iff_sub_const_bounded α hα).2
  have h_loc_18223 := h.coordinate_weight_pos_1
  have hy : 0 < μ / (r α * wd) := div_pos hμ0 hrw
  have hmw := measure_index_le h.m_ge
  have h_loc_10241 := one_le_finite_measure_bound (measure_index_bound m)
  have has_matrix_derivative_at_ratio : 0 ≤ depth (finite_measure_bound_3 (measure_index_bound m) : ℝ) (integral_error_bound (measure_index_bound m) A (a + 1))
      (μ / (r α * wd)) := ENNReal.toReal_nonneg
  have h_le_4336 := depth_le_explicit_bound (m := (finite_measure_bound_3 (measure_index_bound m) : ℝ)) (c := integral_error_bound (measure_index_bound m) A (a + 1))
    (by linarith) hy
  have stable_subspace_of_commuting_span := mul_le_mul_of_nonneg_left (min_le_left (μ / (r α * wd)) 1)
    (by linarith : (0 : ℝ) ≤ finite_measure_bound_3 (measure_index_bound m))
  have h_loc_21585 := mul_le_mul_of_nonneg_left (min_le_right (μ / (r α * wd)) 1)
    (by linarith : (0 : ℝ) ≤ finite_measure_bound_3 (measure_index_bound m))
  unfold profile_weight
  generalize depth (finite_measure_bound_3 (measure_index_bound m) : ℝ) (integral_error_bound (measure_index_bound m) A (a + 1))
    (μ / (r α * wd)) = D at has_matrix_derivative_at_ratio h_le_4336 ⊢
  have hlo_152 : D ≤ m / 8 := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨div_nonneg has_matrix_derivative_at_ratio hy.le, le_min ?_ ?_⟩
  · rw [div_le_iff₀ hy]
    nlinarith [mul_le_mul_of_nonneg_right hmw hy.le, mul_nonneg hm0 hy.le]
  · rw [div_div_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hμ0.le
    nlinarith [mul_le_mul hlo_152 (mul_le_mul_of_nonneg_right rea_104 h_loc_18223.le) hrw.le
      (by positivity : (0 : ℝ) ≤ m / 8), mul_nonneg hm0 h_loc_18223.le]

theorem profile_weight_growth_bound {α a : ℕ} (hα : α < A) (ha : a < A) {μ μ' : ℝ} (hμ : g.ball_scale_bound L ≤ μ)
    (hμμ' : μ ≤ μ') : profile_weight m A wd (r α) a μ' ≤ profile_weight m A wd (r α) a μ + 10 := by
  obtain ⟨hrw, hμ0, -⟩ := weight_pos_and_ratio_ge h hα hμ
  have hy : 0 < μ / (r α * wd) := div_pos hμ0 hrw
  have hy' : 0 < μ' / (r α * wd) := div_pos (hμ0.trans_le hμμ') hrw
  have h1 := (measure_index_integral_error_bound h.m_ge A a hy').1
  have h2 := (measure_index_integral_error_bound h.m_ge A a hy).2
  have h3 : (hom_congruence_of_trace_nondegenerate (measure_index_bound m) (integral_error_bound (measure_index_bound m) A (a + 1)) (μ' / (r α * wd)) : ℝ) ≤
      hom_congruence_of_trace_nondegenerate (measure_index_bound m) (integral_error_bound (measure_index_bound m) A (a + 1)) (μ / (r α * wd)) := by
    exact_mod_cast trace_congruence_antitone _ _ (div_le_div_of_nonneg_right hμμ' hrw.le)
  unfold profile_weight
  linarith

theorem mul_profile_weight_mono {α a : ℕ} (hα : α < A) (ha : a < A) {μ μ' : ℝ} (hμ : g.ball_scale_bound L ≤ μ)
    (hμμ' : μ ≤ μ') : μ * profile_weight m A wd (r α) a μ ≤ μ' * profile_weight m A wd (r α) a μ' := by
  obtain ⟨hrw, hμ0, -⟩ := weight_pos_and_ratio_ge h hα hμ
  have key : ∀ ν : ℝ, 0 < ν → ν * profile_weight m A wd (r α) a ν =
      r α * wd * depth (finite_measure_bound_3 (measure_index_bound m) : ℝ) (integral_error_bound (measure_index_bound m) A (a + 1)) (ν / (r α * wd)) := by
    intro ν hν
    have := hν.ne'
    have := hrw.ne'
    unfold profile_weight
    field_simp
  rw [key μ hμ0, key μ' (hμ0.trans_le hμμ')]
  exact mul_le_mul_of_nonneg_left (depth_monotone (by linarith [one_le_finite_measure_bound (measure_index_bound m)])
    (integral_error_nonneg_1 _ _ _) (div_le_div_of_nonneg_right hμμ' hrw.le)) hrw.le

theorem profile_weight_le_tower_scale {α a : ℕ} (hα : α < A) (ha : a < A) {μ : ℝ} (hμ : g.ball_scale_bound L ≤ μ)
    (hμ' : μ ≤ r α * ((m : ℝ) ^ 2 * wd)) :
    profile_weight m A wd (r α) a μ ≤ (tower_constants_at h α a hα).real_scale_1 μ := by
  classical
  obtain ⟨hrw, hμ0, h_loc_6437⟩ := weight_pos_and_ratio_ge h hα hμ
  obtain ⟨-, h_mem_2404, hTK⟩ := h.tiles α hα
  have hL := h.length_pos_1
  have hy : 0 < μ / (r α * wd) := div_pos hμ0 hrw
  have hF := (measure_index_integral_error_bound h.m_ge A a hy).1
  have htop : μ ≤ g.β * Real.exp (is_term_binary_apply α * g.η) := hμ'.trans_eq (h.top_eq α hα)
  have h_lt_641 : g.β < μ := by
    have h_loc_5586 : 0 < (L : ℝ) * g.η := mul_pos (by exact_mod_cast hL) g.inv_sq_pos
    rw [ball_scale_bound_eq] at hμ
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((L : ℝ) * g.η)) g.beta_condition.le,
      mul_pos g.beta_condition h_loc_5586]
  have hex : ∃ n : ℕ, μ ≤ g.β * Real.exp (n * g.η) := ⟨is_term_binary_apply α, htop⟩
  have hspec := Nat.find_spec hex
  have h_le_4595 := Nat.find_min' hex htop
  have stable_subspace_of_commuting_span : ∀ j < Nat.find hex, ¬ μ ≤ g.β * Real.exp (j * g.η) := fun j hj => Nat.find_min hex hj
  generalize Nat.find hex = n₀ at hspec h_le_4595 stable_subspace_of_commuting_span
  have hn1 : n₀ ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero, zero_mul, Real.exp_zero, mul_one] at hspec
    linarith
  obtain ⟨i₀, rfl⟩ : ∃ i₀, n₀ = i₀ + 1 := ⟨n₀ - 1, by omega⟩
  have hei_109 : g.β * Real.exp (i₀ * g.η) < μ := not_le.mp (stable_subspace_of_commuting_span i₀ (by omega))
  have height_linear_forms_le : μ ≤ g.β * Real.exp ((i₀ + 1 : ℝ) * g.η) := by exact_mod_cast hspec
  have h_loc_21171 : i₀ < g.K := by omega
  have hft : (tower_constants_at h α a hα).real_scale_1 μ = (finite_ball_iteration_bound g L m A k wd (r α) (is_term_binary_apply α) a i₀ : ℝ) := by
    simp only [Tow_100.real_scale_1, tower_constants_at, not_le.mpr h_lt_641, ↓reduceIte]
    rw [Finset.sum_eq_single i₀]
    · have hmem : μ ∈ g.tendsto_centered_value_log i₀ := by
        simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc]
        exact ⟨hei_109, height_linear_forms_le⟩
      rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
    · intro j _ hj
      have hnot : μ ∉ g.tendsto_centered_value_log j := by
        intro hm
        simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc] at hm
        rcases lt_or_gt_of_ne hj with hlt | hgt
        · have := ball_endpoint_mono g (by exact_mod_cast (show j + 1 ≤ i₀ by omega) : (j : ℝ) + 1 ≤ i₀)
          linarith [hm.2]
        · have := ball_endpoint_mono g (by exact_mod_cast (show i₀ + 1 ≤ j by omega) : (i₀ : ℝ) + 1 ≤ j)
          linarith [hm.1]
      rw [Set.indicator_of_notMem hnot, mul_zero]
    · intro hn
      exact absurd (Finset.mem_range.mpr h_loc_21171) hn
  rw [hft]
  unfold profile_weight
  refine hF.trans ?_
  have hle : hom_congruence_of_trace_nondegenerate (measure_index_bound m) (integral_error_bound (measure_index_bound m) A (a + 1)) (μ / (r α * wd)) ≤
      finite_ball_iteration_bound g L m A k wd (r α) (is_term_binary_apply α) a i₀ := by
    have exists_strip_exp_power : i₀ < is_term_binary_apply α := by omega
    unfold finite_ball_iteration_bound
    by_cases hi : i₀ < L
    · simp only [hi, ↓reduceIte]
      exact integral_error_le_finite_count m A k a h_loc_6437
    · simp only [hi, exists_strip_exp_power, ↓reduceIte]
      exact trace_congruence_antitone _ _ (div_le_div_of_nonneg_right hei_109.le hrw.le)
  exact_mod_cast hle

end com_125

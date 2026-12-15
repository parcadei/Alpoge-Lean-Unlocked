module

public import P.ExistsSeqLiftWithAlgebraicExtension_M03765

@[expose] public section

open Filter Topology Set
open scoped NNReal
noncomputable section
namespace Ari_102
namespace Had_100
variable {X : Type*} [MetricSpace X] {γ γ' : ℝ≥0 → X} {c c' : ℝ}

def curve_distance (γ : ℝ≥0 → X) (n : X) (t : ℝ≥0) : ℝ := (dist (γ 0) (γ t) ^ 2 - dist n (γ t) ^ 2) / (2 * t)

theorem matrix_entry_eq_curve_limit {n : X} {b : ℝ} (h : Tendsto (curve_distance γ n) atTop (𝓝 b)) : modular_matrix_entry γ n = b := h.limUnder_eq

theorem matrix_entry_isometry {Y : Type*} [MetricSpace Y] {g : X → Y} (hg : Isometry g) (γ : ℝ≥0 → X) (n : X) :
    modular_matrix_entry (fun t => g (γ t)) (g n) = modular_matrix_entry γ n := by
  simp only [modular_matrix_entry, hg.dist_eq]

theorem tendsto_const_div_twice_at_top (a : ℝ) : Tendsto (fun t : ℝ≥0 => a / (2 * (t : ℝ))) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id |>.const_mul_atTop two_pos)

theorem two_point_test_value_zero (γ : ℝ≥0 → X) : modular_matrix_entry γ (γ 0) = 0 :=
  matrix_entry_eq_curve_limit (tendsto_const_nhds.congr fun t => by rw [curve_distance, sub_self, zero_div])

theorem constant_curve_growth (p : X) : curve_growth_condition_1 (fun _ => p) 0 := fun _ _ => by rw [dist_self, zero_mul]

theorem constant_matrix_entry_zero (p n : X) : modular_matrix_entry (fun _ => p) n = 0 :=
  matrix_entry_eq_curve_limit ((tendsto_const_div_twice_at_top (-dist n p ^ 2)).congr fun t => by simp [curve_distance])

theorem curve_growth_condition_1.dist_paired_coordinates (h : curve_growth_condition_1 γ c) (t : ℝ≥0) : dist (γ 0) (γ t) = c * t := by
  rw [h, NNReal.coe_zero, zero_sub, abs_neg, abs_of_nonneg t.coe_nonneg]

variable [Had_100 X]

theorem curve_growth_condition_1.iterate_subset_eq_scaled_coordinates (h : curve_growth_condition_1 γ c) {s t : ℝ≥0} (hst : s ≤ t) (ht : 0 < t) :
    γ s = exists_iterate_stable_prime_subset (γ 0) (γ t) (s / t) := by
  have ht' : (0 : ℝ) < t := ht
  have hst' : (s : ℝ) ≤ t := hst
  have cn := dist_sq_geodesic_le (γ 0) (γ t) (γ s) (t := s / t) ⟨by positivity, (div_le_one ht').2 hst'⟩
  rw [dist_comm (γ s) (γ 0), h.dist_paired_coordinates, h.dist_paired_coordinates, h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst')] at cn
  have zero : (1 - (s : ℝ) / t) * (c * s) ^ 2 + s / t * (c * (t - s)) ^ 2 - s / t * (1 - s / t) * (c * t) ^ 2 = 0 := by
    field_simp
    ring
  rw [zero] at cn
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm cn (sq_nonneg _)))

theorem curve_growth_condition_1.antitone_curve_distance_penalty (h : curve_growth_condition_1 γ c) (n : X) :
    AntitoneOn (fun t : ℝ≥0 => curve_distance γ n t + dist n (γ 0) ^ 2 / (2 * t)) (Ioi 0) := by
  intro s hs t ht hst
  have hs' : (0 : ℝ) < s := hs
  have ht' : (0 : ℝ) < t := ht
  have hst' : (s : ℝ) ≤ t := hst
  have cn := dist_sq_geodesic_le (γ 0) (γ t) n (t := s / t) ⟨by positivity, (div_le_one ht').2 hst'⟩
  rw [← h.iterate_subset_eq_scaled_coordinates hst ht, h.dist_paired_coordinates] at cn
  simp only [curve_distance, h.dist_paired_coordinates, ← add_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have key : (t : ℝ) * dist n (γ s) ^ 2 ≤
      (t - s) * dist n (γ 0) ^ 2 + s * dist n (γ t) ^ 2 - s * (t - s) * t * c ^ 2 := by
    refine (mul_le_mul_of_nonneg_left cn ht'.le).trans_eq ?_
    field_simp
  nlinarith

omit [Had_100 X] in
theorem curve_growth_condition_1.curve_distance_lower_bound (h : curve_growth_condition_1 γ c) (n : X) {t : ℝ≥0} (ht : 0 < t) :
    -(c * dist n (γ 0)) ≤ curve_distance γ n t + dist n (γ 0) ^ 2 / (2 * t) := by
  have ht' : (0 : ℝ) < t := ht
  have exi_200 := dist_triangle n (γ 0) (γ t)
  rw [h.dist_paired_coordinates] at exi_200
  have sq := pow_le_pow_left₀ dist_nonneg exi_200 2
  rw [curve_distance, h.dist_paired_coordinates, ← add_div, le_div_iff₀ (by positivity)]
  nlinarith

theorem curve_growth_condition_1.curve_distance_limit_and_bound (h : curve_growth_condition_1 γ c) (n : X) : Tendsto (curve_distance γ n) atTop (𝓝 (modular_matrix_entry γ n)) ∧
    ∀ t, 0 < t → modular_matrix_entry γ n ≤ curve_distance γ n t + dist n (γ 0) ^ 2 / (2 * t) := by
  set g := fun t : ℝ≥0 => curve_distance γ n t + dist n (γ 0) ^ 2 / (2 * t) with hg
  have anti : Antitone fun t : ℝ≥0 => g (max t 1) := fun s t hst =>
    h.antitone_curve_distance_penalty n (lt_max_of_lt_right one_pos) (lt_max_of_lt_right one_pos) (max_le_max_right 1 hst)
  have bdd : BddBelow (range fun t : ℝ≥0 => g (max t 1)) :=
    ⟨_, by rintro _ ⟨t, rfl⟩; exact h.curve_distance_lower_bound n (lt_max_of_lt_right one_pos)⟩
  have lim : Tendsto g atTop (𝓝 (⨅ t, g (max t 1))) := by
    refine (tendsto_atTop_ciInf anti bdd).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [max_eq_left ht]
  have lim' : Tendsto (curve_distance γ n) atTop (𝓝 (⨅ t, g (max t 1))) := by
    have := lim.sub (tendsto_const_div_twice_at_top (dist n (γ 0) ^ 2))
    rw [sub_zero] at this
    exact this.congr fun t => add_sub_cancel_right _ _
  rw [matrix_entry_eq_curve_limit lim']
  refine ⟨lim', fun t ht => le_of_tendsto lim ?_⟩
  filter_upwards [eventually_ge_atTop t] with s hs
  exact h.antitone_curve_distance_penalty n ht (ht.trans_le hs) hs

theorem curve_growth_condition_1.tendsto_curve_distance (h : curve_growth_condition_1 γ c) (n : X) : Tendsto (curve_distance γ n) atTop (𝓝 (modular_matrix_entry γ n)) :=
  (h.curve_distance_limit_and_bound n).1

theorem curve_growth_condition_1.dist_sq_endpoint_le (h : curve_growth_condition_1 γ c) (n : X) :
    dist n (γ 1) ^ 2 ≤ dist n (γ 0) ^ 2 + c ^ 2 - 2 * modular_matrix_entry γ n := by
  have := (h.curve_distance_limit_and_bound n).2 1 one_pos
  rw [curve_distance, h.dist_paired_coordinates, NNReal.coe_one] at this
  linarith

theorem curve_growth_condition_1.curve_entry_difference_lipschitz (h : curve_growth_condition_1 γ c) (h' : curve_growth_condition_1 γ' c') {D : ℝ} (hD : ∀ t, dist (γ t) (γ' t) ≤ D * t)
    (n n' : X) : (modular_matrix_entry γ n - modular_matrix_entry γ' n) - (modular_matrix_entry γ n' - modular_matrix_entry γ' n') ≤ D * dist n n' := by
  refine le_of_tendsto (((h.tendsto_curve_distance n).sub (h'.tendsto_curve_distance n)).sub
    ((h.tendsto_curve_distance n').sub (h'.tendsto_curve_distance n'))) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht' : (0 : ℝ) < t := ht
  have q := exists_hermitian_quadratic_potential n n' (γ t) (γ' t)
  have := mul_le_mul_of_nonneg_left (hD t) (dist_nonneg (x := n) (y := n'))
  simp only [curve_distance, ← sub_div]
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem curve_growth_condition_1.matrix_entry_difference_lipschitz (h : curve_growth_condition_1 γ c) (h' : curve_growth_condition_1 γ' c') {D : ℝ} (hD : ∀ t, dist (γ t) (γ' t) ≤ D * t)
    (n n' : X) : |(modular_matrix_entry γ n - modular_matrix_entry γ' n) - (modular_matrix_entry γ n' - modular_matrix_entry γ' n')| ≤ D * dist n n' := by
  have h₁ := h.curve_entry_difference_lipschitz h' hD n n'
  have h₂ := h.curve_entry_difference_lipschitz h' hD n' n
  rw [dist_comm n' n] at h₂
  exact abs_le.2 ⟨by linarith, h₁⟩

theorem curve_growth_condition_1.modular_entry_lipschitz_1 (h : curve_growth_condition_1 γ c) (n n' : X) : |modular_matrix_entry γ n - modular_matrix_entry γ n'| ≤ c * dist n n' := by
  simpa only [constant_matrix_entry_zero, sub_zero] using h.matrix_entry_difference_lipschitz (constant_curve_growth (γ 0))
    (fun t => by rw [dist_comm, h.dist_paired_coordinates]) n n'

theorem curve_growth_condition_1.continuous_modular_matrix_entry (h : curve_growth_condition_1 γ c) : Continuous (modular_matrix_entry γ) :=
  (LipschitzWith.of_dist_le' (K := c) fun n n' => h.modular_entry_lipschitz_1 n n').continuous

theorem curve_growth_condition_1.matrix_entry_reparametrize (h : curve_growth_condition_1 γ c) (ξ : ℝ≥0) (n : X) : modular_matrix_entry (fun t => γ (t * ξ)) n = ξ * modular_matrix_entry γ n := by
  rcases eq_zero_or_pos ξ with rfl | hξ
  · simp only [mul_zero, constant_matrix_entry_zero, NNReal.coe_zero, zero_mul]
  have h_loc_11991 : (0 : ℝ) < ξ := hξ
  have lim : Tendsto (fun t : ℝ≥0 => t * ξ) atTop atTop := by
    rw [← NNReal.tendsto_coe_atTop]
    simpa using (NNReal.tendsto_coe_atTop.2 tendsto_id).atTop_mul_const h_loc_11991
  refine matrix_entry_eq_curve_limit ((((h.tendsto_curve_distance n).comp lim).const_mul (ξ : ℝ)).congr fun t => ?_)
  simp only [curve_distance, Function.comp, zero_mul, NNReal.coe_mul]
  rcases eq_or_lt_of_le t.coe_nonneg with e | e
  · simp [← e]
  · field_simp

end Had_100
end Ari_102

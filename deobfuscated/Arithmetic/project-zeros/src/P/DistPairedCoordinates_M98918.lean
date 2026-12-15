module

public import P.ExistsSeqLiftWithAlgebraicExtension_M03765

@[expose] public section

open Filter Topology Set
open scoped NNReal
noncomputable section
namespace Ari_102
namespace Had_100
variable {X : Type*} [MetricSpace X] {γ γ' : ℝ≥0 → X} {c c' : ℝ}

def curve_distance (γ : ℝ≥0 → X) (n : X) (t : ℝ≥0) : ℝ :=
  (dist (γ 0) (γ t) ^ 2 - dist n (γ t) ^ 2) / (2 * t)

theorem matrix_entry_eq_curve_limit {n : X} {b : ℝ} (h : Tendsto (curve_distance γ n) atTop (𝓝 b)) : modular_matrix_entry γ n = b :=
  h.limUnder_eq

theorem matrix_entry_isometry {Y : Type*} [MetricSpace Y] {g : X → Y} (hg : Isometry g)
    (γ : ℝ≥0 → X) (n : X) :
    modular_matrix_entry (fun t => g (γ t)) (g n) = modular_matrix_entry γ n := by
  simp only [modular_matrix_entry, hg.dist_eq]

theorem tendsto_const_div_twice_at_top (a : ℝ) :
    Tendsto (fun t : ℝ≥0 => a / (2 * (t : ℝ))) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((NNReal.tendsto_coe_atTop.2 tendsto_id).const_mul_atTop two_pos)

theorem two_point_test_value_zero (γ : ℝ≥0 → X) : modular_matrix_entry γ (γ 0) = 0 := by
  apply matrix_entry_eq_curve_limit
  have e : curve_distance γ (γ 0) = fun _ => 0 := by funext t; simp [curve_distance]
  rw [e]
  exact tendsto_const_nhds

theorem constant_curve_growth (p : X) : curve_growth_condition_1 (fun _ => p) 0 := by
  intro s t; simp

theorem constant_matrix_entry_zero (p n : X) : modular_matrix_entry (fun _ => p) n = 0 := by
  apply matrix_entry_eq_curve_limit
  convert tendsto_const_div_twice_at_top (-(dist n p ^ 2)) using 1
  funext t; simp [curve_distance, neg_div]

theorem curve_growth_condition_1.dist_paired_coordinates (h : curve_growth_condition_1 γ c) (t : ℝ≥0) : dist (γ 0) (γ t) = c * t := by
  simp [h 0 t]

private theorem curve_growth_condition_1.curve_growth_nonneg (h : curve_growth_condition_1 γ c) : 0 ≤ c := by
  have h1 := h.dist_paired_coordinates 1
  rw [NNReal.coe_one, mul_one] at h1
  rw [← h1]; exact dist_nonneg

variable [Had_100 X]

theorem curve_growth_condition_1.iterate_subset_eq_scaled_coordinates (h : curve_growth_condition_1 γ c) {s t : ℝ≥0} (hst : s ≤ t) (ht : 0 < t) :
    γ s = exists_iterate_stable_prime_subset (γ 0) (γ t) (s / t) := by
  have ht' : (0:ℝ) < t := ht
  have hst' : (s:ℝ) ≤ t := hst
  have hs' : (0:ℝ) ≤ s := s.2
  have hd : dist (γ s) (γ t) = c * (t - s) := by
    rw [h s t, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst')]
  apply eq_segment_point_of_dist_le ⟨div_nonneg hs' ht'.le, (div_le_one ht').2 hst'⟩
  · rw [h.dist_paired_coordinates, h.dist_paired_coordinates]; apply le_of_eq; field_simp
  · rw [hd, h.dist_paired_coordinates]; apply le_of_eq; field_simp

theorem curve_growth_condition_1.antitone_curve_distance_penalty (h : curve_growth_condition_1 γ c) (n : X) :
    AntitoneOn (fun t : ℝ≥0 => curve_distance γ n t + dist n (γ 0) ^ 2 / (2 * t)) (Ioi 0) := by
  intro s hs t ht hst
  have hs' : (0:ℝ) < s := hs
  have ht' : (0:ℝ) < t := ht
  have hst' : (s:ℝ) ≤ t := hst
  have uniform_point_valuation_bound := dist_sq_geodesic_le (γ 0) (γ t) n (t := (s:ℝ) / t)
    ⟨div_nonneg hs'.le ht'.le, (div_le_one ht').2 hst'⟩
  rw [← h.iterate_subset_eq_scaled_coordinates hst ht, h.dist_paired_coordinates] at uniform_point_valuation_bound
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = (s:ℝ) / t := ⟨_, rfl⟩
  rw [← hτ] at uniform_point_valuation_bound
  have h_loc_12128 : (s:ℝ) = τ * t := by rw [hτ, div_mul_cancel₀ _ ht'.ne']
  simp only [curve_distance, h.dist_paired_coordinates]
  rw [← add_div, ← add_div, div_le_div_iff₀ (by positivity) (by positivity), h_loc_12128]
  nlinarith [mul_le_mul_of_nonneg_left uniform_point_valuation_bound ht'.le]

omit [Had_100 X] in
theorem curve_growth_condition_1.curve_distance_lower_bound (h : curve_growth_condition_1 γ c) (n : X) {t : ℝ≥0} (ht : 0 < t) :
    -(c * dist n (γ 0)) ≤ curve_distance γ n t + dist n (γ 0) ^ 2 / (2 * t) := by
  have ht' : (0:ℝ) < t := ht
  have hc := h.curve_growth_nonneg
  have h_loc_16003 : dist n (γ t) ≤ dist n (γ 0) + c * t :=
    (dist_triangle _ _ _).trans_eq (by rw [h.dist_paired_coordinates])
  have h0 : 0 ≤ dist n (γ t) := dist_nonneg
  simp only [curve_distance, h.dist_paired_coordinates]
  rw [← add_div, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul h_loc_16003 h_loc_16003 h0 (by positivity)]

theorem curve_growth_condition_1.curve_distance_limit_and_bound (h : curve_growth_condition_1 γ c) (n : X) :
    Tendsto (curve_distance γ n) atTop (𝓝 (modular_matrix_entry γ n)) ∧
    ∀ t, 0 < t → modular_matrix_entry γ n ≤ curve_distance γ n t + dist n (γ 0) ^ 2 / (2 * t) := by
  have : Nonempty (Ioi (0:ℝ≥0)) := ⟨⟨1, one_pos⟩⟩
  have hbdd : BddBelow (range fun t : Ioi (0:ℝ≥0) =>
      curve_distance γ n t + dist n (γ 0) ^ 2 / (2 * (t : ℝ≥0))) :=
    ⟨-(c * dist n (γ 0)), by rintro _ ⟨t, rfl⟩; exact h.curve_distance_lower_bound n t.2⟩
  obtain ⟨L, hL⟩ : ∃ L, L = ⨅ t : Ioi (0:ℝ≥0), curve_distance γ n t + dist n (γ 0) ^ 2 / (2 * (t : ℝ≥0)) :=
    ⟨_, rfl⟩
  have hle : ∀ t : ℝ≥0, 0 < t → L ≤ curve_distance γ n t + dist n (γ 0) ^ 2 / (2 * t) := fun t ht =>
    hL ▸ ciInf_le hbdd ⟨t, ht⟩
  have hF : Tendsto (fun t : ℝ≥0 => curve_distance γ n t + dist n (γ 0) ^ 2 / (2 * t)) atTop (𝓝 L) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · filter_upwards [eventually_gt_atTop 0] with t ht using ha.trans_le (hle t ht)
    · rw [hL] at hb
      obtain ⟨t₀, ht₀⟩ := exists_lt_of_ciInf_lt hb
      have h0 : (0:ℝ≥0) < t₀ := t₀.2
      filter_upwards [eventually_ge_atTop (t₀ : ℝ≥0)] with t ht
      exact (h.antitone_curve_distance_penalty n h0 (show (0:ℝ≥0) < t from h0.trans_le ht) ht).trans_lt ht₀
  have hQ : Tendsto (curve_distance γ n) atTop (𝓝 L) := by
    have := hF.sub (tendsto_const_div_twice_at_top (dist n (γ 0) ^ 2))
    rw [sub_zero] at this
    exact this.congr fun t => add_sub_cancel_right _ _
  rw [matrix_entry_eq_curve_limit hQ]
  exact ⟨hQ, hle⟩

theorem curve_growth_condition_1.tendsto_curve_distance (h : curve_growth_condition_1 γ c) (n : X) : Tendsto (curve_distance γ n) atTop (𝓝 (modular_matrix_entry γ n)) :=
  (h.curve_distance_limit_and_bound n).1

theorem curve_growth_condition_1.dist_sq_endpoint_le (h : curve_growth_condition_1 γ c) (n : X) :
    dist n (γ 1) ^ 2 ≤ dist n (γ 0) ^ 2 + c ^ 2 - 2 * modular_matrix_entry γ n := by
  have := (h.curve_distance_limit_and_bound n).2 1 one_pos
  simp only [curve_distance, h.dist_paired_coordinates, NNReal.coe_one, mul_one] at this
  linarith

theorem curve_growth_condition_1.curve_entry_difference_lipschitz (h : curve_growth_condition_1 γ c) (h' : curve_growth_condition_1 γ' c') {D : ℝ}
    (hD : ∀ t, dist (γ t) (γ' t) ≤ D * t) (n n' : X) :
    (modular_matrix_entry γ n - modular_matrix_entry γ' n) - (modular_matrix_entry γ n' - modular_matrix_entry γ' n') ≤ D * dist n n' := by
  refine le_of_tendsto (((h.tendsto_curve_distance n).sub (h'.tendsto_curve_distance n)).sub
    ((h.tendsto_curve_distance n').sub (h'.tendsto_curve_distance n'))) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht' : (0:ℝ) < t := ht
  have hq := exists_hermitian_quadratic_potential n n' (γ t) (γ' t)
  have hm := mul_le_mul_of_nonneg_left (hD t)
    (mul_nonneg zero_le_two (dist_nonneg (x := n) (y := n')))
  have e : ∀ a b d e : ℝ, a / (2 * t) - b / (2 * t) - (d / (2 * t) - e / (2 * t)) =
      (a - b - (d - e)) / (2 * t) := by intros; ring
  simp only [curve_distance]
  rw [e, div_le_iff₀ (by positivity)]
  nlinarith

theorem curve_growth_condition_1.matrix_entry_difference_lipschitz (h : curve_growth_condition_1 γ c) (h' : curve_growth_condition_1 γ' c') {D : ℝ}
    (hD : ∀ t, dist (γ t) (γ' t) ≤ D * t) (n n' : X) :
    |(modular_matrix_entry γ n - modular_matrix_entry γ' n) - (modular_matrix_entry γ n' - modular_matrix_entry γ' n')| ≤ D * dist n n' := by
  refine abs_sub_le_iff.2 ⟨h.curve_entry_difference_lipschitz h' hD n n', ?_⟩
  rw [dist_comm]; exact h.curve_entry_difference_lipschitz h' hD n' n

theorem curve_growth_condition_1.modular_entry_lipschitz_1 (h : curve_growth_condition_1 γ c) (n n' : X) : |modular_matrix_entry γ n - modular_matrix_entry γ n'| ≤ c * dist n n' := by
  have := h.matrix_entry_difference_lipschitz (constant_curve_growth (γ 0)) (D := c)
    (fun t => (dist_comm _ _).trans_le (h.dist_paired_coordinates t).le) n n'
  simpa [constant_matrix_entry_zero] using this

theorem curve_growth_condition_1.continuous_modular_matrix_entry (h : curve_growth_condition_1 γ c) : Continuous (modular_matrix_entry γ) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨c, h.curve_growth_nonneg⟩) fun n n' => by
    rw [Real.dist_eq]; exact h.modular_entry_lipschitz_1 n n').continuous

theorem curve_growth_condition_1.matrix_entry_reparametrize (h : curve_growth_condition_1 γ c) (ξ : ℝ≥0) (n : X) :
    modular_matrix_entry (fun t => γ (t * ξ)) n = ξ * modular_matrix_entry γ n := by
  rcases eq_zero_or_pos ξ with hξ | hξ
  · subst hξ; simp [constant_matrix_entry_zero]
  · apply matrix_entry_eq_curve_limit
    have h_loc_11991 : (0:ℝ) < ξ := hξ
    refine (((h.tendsto_curve_distance n).comp (tendsto_id.atTop_mul_const hξ)).const_mul (ξ:ℝ)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have ht' : (0:ℝ) < t := ht
    simp only [Function.comp, id, curve_distance, zero_mul, NNReal.coe_mul]
    field_simp

end Had_100
end Ari_102

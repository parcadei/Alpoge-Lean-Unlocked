module

public import P.ClosedFlatFamily_M82827
import P.LinearFunctionalPolarForm_M01877
import P.DistLeOfApproximatesLinear_M41432

@[expose] public section

open Finset Filter Topology

namespace Ari_102

namespace Flat
open FiniteConfigurations FiniteConfigurations.FiniteIntegration_1 transcendental_curve_parameter_spec.finite_norm_estimate Real
variable {V : Type} [Fintype V] [Nonempty V]

omit [Nonempty V] in
private theorem half_support_integral_eq_range_1 (y : V → double_block_equiv) : half_support_integral y = witt_lift_binary_variable_weight (Set.range y) := by
  simp only [half_support_integral, witt_lift_binary_variable_weight, support_range_eq_sup]

private theorem theta_neg_range_eq_shift_pi (y : V → double_block_equiv) (θ : ℝ) :
    ultrametric_theta_torsion_criterion (Set.range fun v => -y v) θ = ultrametric_theta_torsion_criterion (Set.range y) (θ + π) := by
  have h : ∀ v, block_angle_weight θ (-y v) = block_angle_weight (θ + π) (y v) := fun v => by
    rw [angle_weight_add_pi, ← zero_sub, block_angle_weight_sub, block_angle_weight_zero, zero_sub]
  exact le_antisymm (range_bound_le fun v => h v ▸ le_range_theta_bound y v _)
    (range_bound_le fun v => h v ▸ le_range_theta_bound (fun v => -y v) v θ)

theorem half_support_integral_neg (y : V → double_block_equiv) : half_support_integral (fun v => -y v) = half_support_integral y := by
  have h := twice_support_integral_eq_sum (is_bounded_range_block y) π
  have hc := continuous_range_criterion y
  rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)] at h
  rw [half_support_integral_eq_range_1, half_support_integral_eq_range_1, witt_lift_binary_variable_weight]
  simp only [theta_neg_range_eq_shift_pi]
  rw [intervalIntegral.integral_comp_add_right (ultrametric_theta_torsion_criterion (Set.range y)), zero_add,
    show 2 * π + π = π + π + π by ring, ← h]
  ring

private noncomputable def wronskian_bounds_of_group_data (y : V → double_block_equiv) (δ : ℝ) (q : V × Bool × Bool) : double_block_equiv :=
  y q.1 + !₂[if q.2.1 then δ else -δ, if q.2.2 then δ else -δ]

omit [Nonempty V] in
private theorem thickened_support_criterion (y : V → double_block_equiv) {δ : ℝ} (hδ : 0 ≤ δ) (v : V) (θ : ℝ) :
    block_angle_weight θ (y v) + δ ≤ ultrametric_theta_torsion_criterion (Set.range (wronskian_bounds_of_group_data y δ)) θ := by
  refine le_trans ?_ (le_range_theta_bound (wronskian_bounds_of_group_data y δ) (v, decide (0 ≤ cos θ), decide (0 ≤ sin θ)) θ)
  have habs : ∀ x : ℝ, (if decide (0 ≤ x) then δ else -δ) * x = δ * |x| := fun x => by
    by_cases hx : 0 ≤ x
    · simp [hx, abs_of_nonneg hx]
    · simp [hx, abs_of_neg (not_le.1 hx)]
  have bounded_field_representation_one : 1 ≤ |cos θ| + |sin θ| := by
    have h1 : cos θ ^ 2 ≤ |cos θ| := by
      rw [← sq_abs, sq]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one θ)
    have h2 : sin θ ^ 2 ≤ |sin θ| := by
      rw [← sq_abs, sq]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one θ)
    linarith [cos_sq_add_sin_sq θ]
  rw [wronskian_bounds_of_group_data, block_angle_weight_add, angle_weight_pair, habs, habs]
  linarith [mul_le_mul_of_nonneg_left bounded_field_representation_one hδ]

private theorem thickened_width_integral_le (y : V → double_block_equiv) {δ : ℝ} (hδ : 0 ≤ δ) :
    witt_lift_binary_variable_weight (Set.range (wronskian_bounds_of_group_data y δ)) ≤ witt_lift_binary_variable_weight (Set.range y) + π * (2 * δ) := by
  have hle : ∀ (b : Bool) (x : ℝ), |x| ≤ 1 → (if b then δ else -δ) * x ≤ δ := fun b x hx => by
    have h1 := mul_le_mul_of_nonneg_left (abs_le.1 hx).1 hδ
    have h2 := mul_le_mul_of_nonneg_left (abs_le.1 hx).2 hδ
    split_ifs <;> linarith
  refine support_integral_le_add_pi_mul (is_bounded_range_block _) (is_bounded_range_block y) 0 _ fun θ => range_bound_le fun q => ?_
  rw [wronskian_bounds_of_group_data, block_angle_weight_add, angle_weight_pair, block_angle_weight_zero]
  linarith [le_range_theta_bound y q.1 θ, hle q.2.1 _ (abs_cos_le_one θ), hle q.2.2 _ (abs_sin_le_one θ)]

theorem exists_short_closed_polygon (y : V → double_block_equiv) {ε : ℝ} (hε : 0 < ε) : ∃ (n : ℕ) (v : ℕ → double_block_equiv),
    Set.range y ⊆ convexHull ℝ (v '' Set.Iic n) ∧
    ∑ i ∈ range n, dist (v i) (v (i + 1)) + dist (v n) (v 0) ≤ 2 * (half_support_integral y + ε) := by
  have hδ : 0 < ε / (2 * π) := div_pos hε two_pi_pos
  obtain ⟨n, p, hclosed, h_loc_8305, h_loc_19040⟩ := exists_angle_approximation (wronskian_bounds_of_group_data y (ε / (2 * π))) hδ
  refine ⟨n, p, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    refine mem_convex_hull_of_angle_domination ((Set.finite_Iic n).image p) fun θ => ?_
    obtain ⟨i, hi, h⟩ := h_loc_19040 θ
    exact ⟨p i, ⟨i, hi, rfl⟩, by linarith [thickened_support_criterion y hδ.le v θ]⟩
  · have h1 := edge_norm_sum_le_twice_width (is_bounded_range_block _) h_loc_8305
    have h2 := thickened_width_integral_le y hδ.le
    rw [show π * (2 * (ε / (2 * π))) = ε by field_simp] at h2
    simp only [dist_comm (p _) (p (_ + 1)), dist_eq_norm (p (_ + 1))]
    rw [hclosed, dist_self, half_support_integral_eq_range_1]
    linarith

private theorem width_eq_twice_midpoint_weight (y : V → double_block_equiv) (θ : ℝ) : ∃ q : V × V,
    ultrametric_theta_torsion_criterion (Set.range y) θ + ultrametric_theta_torsion_criterion (Set.range y) (θ + π) = 2 * block_angle_weight θ (midpoint ℝ (y q.1) (-y q.2)) := by
  obtain ⟨P, hP, -⟩ := exists_translate_dist_sq y
  obtain ⟨u, hu⟩ := (hP θ).1
  obtain ⟨v, wed_100⟩ := (hP (θ + π)).1
  refine ⟨(u, v), ?_⟩
  rw [(hP θ).maximizing_selection_attains, (hP (θ + π)).maximizing_selection_attains, ← hu, ← wed_100, angle_weight_add_pi, midpoint_eq_smul_add, block_angle_weight_smul,
    ← sub_eq_add_neg (y u), block_angle_weight_sub, invOf_eq_inv]
  ring

omit [Fintype V] [Nonempty V] in
private theorem half_edge_sum_weight_le {n : ℕ} (e : Fin n → double_block_equiv) (b : Fin n → Bool) (θ : ℝ) :
    4 * block_angle_weight θ (-(∑ i, (1 / 4 : ℝ) • e i) + ∑ i, (if b i then (1 / 2 : ℝ) • e i else 0)) ≤
      ∑ i, |block_angle_weight θ (e i)| := by
  have hsum : ∀ f : Fin n → double_block_equiv, block_angle_weight θ (∑ i, f i) = ∑ i, block_angle_weight θ (f i) := fun f =>
    map_sum (⟨⟨block_angle_weight θ, block_angle_weight_zero θ⟩, block_angle_weight_add θ⟩ : double_block_equiv →+ ℝ) f univ
  rw [neg_add_eq_sub, block_angle_weight_sub, hsum, hsum, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  split_ifs
  · rw [block_angle_weight_smul, block_angle_weight_smul]
    linarith [le_abs_self (block_angle_weight θ (e i))]
  · rw [block_angle_weight_smul, block_angle_weight_zero]
    linarith [neg_le_abs (block_angle_weight θ (e i))]

theorem exists_symmetric_hull_approximation (y : V → double_block_equiv) {ε : ℝ} (hε : 0 < ε) : ∃ (n : ℕ) (c : double_block_equiv) (s : Fin n → double_block_equiv),
    (∀ b : Fin n → Bool, c + ∑ i, (if b i then s i else 0) ∈
      convexHull ℝ (Set.range fun p : V × V => midpoint ℝ (y p.1) (-y p.2))) ∧ half_support_integral y - ε ≤ ∑ i, ‖s i‖ := by
  obtain ⟨n, p, hclosed, h_loc_8305, h_loc_19040⟩ := exists_angle_approximation y (div_pos hε pi_pos)
  let e : ℕ → double_block_equiv := fun i => p (i + 1) - p i
  refine ⟨n, -(∑ i : Fin n, (1 / 4 : ℝ) • e i), fun i => (1 / 2 : ℝ) • e i, fun b => ?_, ?_⟩
  · refine mem_convex_hull_of_angle_domination (Set.finite_range _) fun θ => ?_
    obtain ⟨q, hq⟩ := width_eq_twice_midpoint_weight y θ
    have h1 := half_edge_sum_weight_le (fun i : Fin n => e i) b θ
    rw [Fin.sum_univ_eq_sum_range (fun i => |block_angle_weight θ (e i)|)] at h1
    exact ⟨_, ⟨q, rfl⟩, by linarith [h_loc_8305 θ]⟩
  · have hlen := twice_width_le_edge_sum_add_error (is_bounded_range_block y) (n := n) (e := e) (δ := 4 * (ε / π)) fun φ => by
      obtain ⟨i, hi, h1⟩ := h_loc_19040 φ
      obtain ⟨j, hj, h2⟩ := h_loc_19040 (φ + π)
      have h3 := twice_abs_sub_le_cyclic_variation (fun i => block_angle_weight φ (p i)) (congrArg _ hclosed) hi hj
      rw [angle_weight_add_pi] at h2
      simp only [e, block_angle_weight_sub]
      linarith [le_abs_self (block_angle_weight φ (p i) - block_angle_weight φ (p j))]
    rw [show π * (4 * (ε / π)) / 2 = 2 * ε by field_simp; ring] at hlen
    simp only [norm_smul, Real.norm_eq_abs, abs_one_div, abs_two, ← mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun i => ‖e i‖), half_support_integral_eq_range_1]
    linarith

end Flat

end Ari_102

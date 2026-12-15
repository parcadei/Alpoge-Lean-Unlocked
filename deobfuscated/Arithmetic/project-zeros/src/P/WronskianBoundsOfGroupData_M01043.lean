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
  simp [half_support_integral, witt_lift_binary_variable_weight, support_range_eq_sup]

theorem half_support_integral_neg (y : V → double_block_equiv) : half_support_integral (fun v => -y v) = half_support_integral y := by
  have h θ : ultrametric_theta_torsion_criterion (Set.range fun v => -y v) θ = ultrametric_theta_torsion_criterion (Set.range y) (θ + π) := by
    simp [support_range_eq_sup, cos_add_pi, sin_add_pi]
  rw [half_support_integral_eq_range_1, half_support_integral_eq_range_1, witt_lift_binary_variable_weight, witt_lift_binary_variable_weight]
  simp_rw [h]
  rw [intervalIntegral.integral_comp_add_right (ultrametric_theta_torsion_criterion (Set.range y)), zero_add, add_comm (2 * π),
    (theta_torsion_periodic _).intervalIntegral_add_eq π 0, zero_add]

private noncomputable def wronskian_bounds_of_group_data (y : V → double_block_equiv) (δ : ℝ) (q : V × Bool × Bool) : double_block_equiv :=
  y q.1 + !₂[if q.2.1 then δ else -δ, if q.2.2 then δ else -δ]

omit [Nonempty V] in
private theorem thickened_support_criterion (y : V → double_block_equiv) {δ : ℝ} (hδ : 0 ≤ δ) (v : V) (θ : ℝ) :
    block_angle_weight θ (y v) + δ ≤ ultrametric_theta_torsion_criterion (Set.range (wronskian_bounds_of_group_data y δ)) θ := by
  have key (x : ℝ) : (if decide (0 ≤ x) then δ else -δ) * x = δ * |x| := by
    by_cases h : 0 ≤ x
    · simp [h, abs_of_nonneg h]
    · simp [h, abs_of_neg (not_le.mp h)]
  have h1 : 1 ≤ |cos θ| + |sin θ| := by
    nlinarith [sq_abs (cos θ), sq_abs (sin θ), sin_sq_add_cos_sq θ, abs_nonneg (cos θ),
      abs_nonneg (sin θ)]
  have := le_range_theta_bound (wronskian_bounds_of_group_data y δ) (v, decide (0 ≤ cos θ), decide (0 ≤ sin θ)) θ
  simp only [wronskian_bounds_of_group_data, block_angle_weight_add, angle_weight_pair, key] at this
  nlinarith

private theorem thickened_width_integral_le (y : V → double_block_equiv) {δ : ℝ} (hδ : 0 ≤ δ) :
    witt_lift_binary_variable_weight (Set.range (wronskian_bounds_of_group_data y δ)) ≤ witt_lift_binary_variable_weight (Set.range y) + π * (2 * δ) := by
  refine support_integral_le_add_pi_mul (is_bounded_range_block _) (is_bounded_range_block y) 0 (2 * δ) fun θ => ?_
  have hb (b : Bool) (x : ℝ) (hx : |x| ≤ 1) : (if b then δ else -δ) * x ≤ δ := by
    cases b <;> simp <;> nlinarith [(abs_le.mp hx).1, (abs_le.mp hx).2]
  refine range_bound_le fun q => ?_
  simp only [wronskian_bounds_of_group_data, block_angle_weight_add, angle_weight_pair, block_angle_weight_zero]
  linarith [le_range_theta_bound y q.1 θ, hb q.2.1 _ (abs_cos_le_one θ), hb q.2.2 _ (abs_sin_le_one θ)]

theorem exists_short_closed_polygon (y : V → double_block_equiv) {ε : ℝ} (hε : 0 < ε) : ∃ (n : ℕ) (v : ℕ → double_block_equiv),
    Set.range y ⊆ convexHull ℝ (v '' Set.Iic n) ∧
    ∑ i ∈ range n, dist (v i) (v (i + 1)) + dist (v n) (v 0) ≤ 2 * (half_support_integral y + ε) := by
  have hδ : 0 ≤ ε / (2 * π) := by positivity
  obtain ⟨n, p, hpn, h_loc_8305, h_loc_19040⟩ :=
    exists_angle_approximation (wronskian_bounds_of_group_data y (ε / (2 * π))) (by positivity : 0 < ε / (2 * π))
  refine ⟨n, p, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    refine mem_convex_hull_of_angle_domination ((Set.finite_Iic n).image p) fun θ => ?_
    obtain ⟨i, hi, h⟩ := h_loc_19040 θ
    exact ⟨p i, ⟨i, hi, rfl⟩, by linarith [thickened_support_criterion y hδ v θ]⟩
  · have hs : ∑ i ∈ range n, dist (p i) (p (i + 1)) = ∑ i ∈ range n, ‖p (i + 1) - p i‖ :=
      sum_congr rfl fun i _ => by rw [dist_comm, dist_eq_norm]
    have e : π * (2 * (ε / (2 * π))) = ε := by field_simp
    rw [hpn, dist_self, add_zero, half_support_integral_eq_range_1, hs]
    linarith [thickened_width_integral_le y hδ, edge_norm_sum_le_twice_width (is_bounded_range_block _) h_loc_8305]

private theorem width_eq_twice_midpoint_weight (y : V → double_block_equiv) (θ : ℝ) : ∃ q : V × V,
    ultrametric_theta_torsion_criterion (Set.range y) θ + ultrametric_theta_torsion_criterion (Set.range y) (θ + π) =
      2 * block_angle_weight θ (midpoint ℝ (y q.1) (-y q.2)) := by
  obtain ⟨P, hP, -⟩ := exists_translate_dist_sq y
  obtain ⟨⟨u, hu⟩, -⟩ := hP θ
  obtain ⟨⟨w, hw⟩, -⟩ := hP (θ + π)
  refine ⟨(u, w), ?_⟩
  rw [(hP θ).maximizing_selection_attains, (hP (θ + π)).maximizing_selection_attains, ← hu, ← hw, angle_weight_add_pi]
  simp [block_angle_weight, midpoint_eq_smul_add]
  ring

omit [Fintype V] [Nonempty V] in
private theorem half_edge_sum_weight_le {n : ℕ} (e : Fin n → double_block_equiv) (b : Fin n → Bool) (θ : ℝ) :
    4 * block_angle_weight θ (-(∑ i, (1 / 4 : ℝ) • e i) + ∑ i, (if b i then (1 / 2 : ℝ) • e i else 0)) ≤
      ∑ i, |block_angle_weight θ (e i)| := by
  let L : double_block_equiv →+ ℝ := AddMonoidHom.mk' (block_angle_weight θ) (block_angle_weight_add θ)
  have hL (p : double_block_equiv) : block_angle_weight θ p = L p := rfl
  have h (i : Fin n) : 4 * block_angle_weight θ (if b i then (1 / 2 : ℝ) • e i else 0) -
      4 * block_angle_weight θ ((1 / 4 : ℝ) • e i) ≤ |block_angle_weight θ (e i)| := by
    split_ifs <;> simp only [block_angle_weight_smul, block_angle_weight_zero] <;>
      linarith [le_abs_self (block_angle_weight θ (e i)), neg_le_abs (block_angle_weight θ (e i))]
  refine le_trans (le_of_eq ?_) (sum_le_sum fun i _ => h i)
  simp only [hL, map_add, map_neg, map_sum]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
  ring

theorem exists_symmetric_hull_approximation (y : V → double_block_equiv) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (c : double_block_equiv) (s : Fin n → double_block_equiv),
    (∀ b : Fin n → Bool, c + ∑ i, (if b i then s i else 0) ∈
      convexHull ℝ (Set.range fun p : V × V => midpoint ℝ (y p.1) (-y p.2))) ∧
      half_support_integral y - ε ≤ ∑ i, ‖s i‖ := by
  obtain ⟨n, p, hpn, h_loc_8305, h_loc_19040⟩ := exists_angle_approximation y (by positivity : 0 < ε / π)
  set e : Fin n → double_block_equiv := fun i => p (i + 1) - p i
  have hsum (f : double_block_equiv → ℝ) : ∑ i, f (e i) = ∑ i ∈ range n, f (p (i + 1) - p i) :=
    Fin.sum_univ_eq_sum_range (fun i => f (p (i + 1) - p i)) n
  refine ⟨n, -(∑ i, (1 / 4 : ℝ) • e i), fun i => (1 / 2 : ℝ) • e i, fun b => ?_, ?_⟩
  · refine mem_convex_hull_of_angle_domination (Set.finite_range _) fun θ => ?_
    obtain ⟨q, hq⟩ := width_eq_twice_midpoint_weight y θ
    refine ⟨_, ⟨q, rfl⟩, ?_⟩
    have := half_edge_sum_weight_le e b θ
    rw [hsum fun x => |block_angle_weight θ x|] at this
    linarith [h_loc_8305 θ]
  · have hw (φ : ℝ) : 2 * (ultrametric_theta_torsion_criterion (Set.range y) φ + ultrametric_theta_torsion_criterion (Set.range y) (φ + π)) ≤
        ∑ i ∈ range n, |block_angle_weight φ (p (i + 1) - p i)| + 4 * (ε / π) := by
      obtain ⟨i, hi, h1⟩ := h_loc_19040 φ
      obtain ⟨j, hj, h2⟩ := h_loc_19040 (φ + π)
      have := twice_abs_sub_le_cyclic_variation (fun k => block_angle_weight φ (p k)) (congrArg (block_angle_weight φ) hpn) hi hj
      simp only [← block_angle_weight_sub, angle_weight_add_pi] at this h2
      linarith [le_abs_self (block_angle_weight φ (p i - p j)), block_angle_weight_sub φ (p i) (p j)]
    have e2 : π * (4 * (ε / π)) / 2 = 2 * ε := by field_simp; ring
    simp only [norm_smul, ← mul_sum, hsum (‖·‖), half_support_integral_eq_range_1]
    norm_num
    linarith [twice_width_le_edge_sum_add_error (is_bounded_range_block y) hw]

end Flat

end Ari_102

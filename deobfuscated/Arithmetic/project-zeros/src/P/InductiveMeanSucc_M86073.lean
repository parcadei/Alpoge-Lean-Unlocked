module

public import P.ProjMem_M64211

@[expose] public section

noncomputable section
namespace Ari_102
namespace Had_100
variable {X : Type*} [MetricSpace X] [Had_100 X]

theorem reciprocal_in_unit_interval (n : ℕ) : (1 / (n + 2) : ℝ) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by positivity, div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)⟩

theorem inductive_mean_succ (x : ℕ → X) (n : ℕ) :
    inductive_mean x (n + 1) = exists_iterate_stable_prime_subset (inductive_mean x n) (x (n + 1)) (1 / (n + 2)) := rfl

theorem inductive_mean_congr {x y : ℕ → X} (n : ℕ) (h : ∀ i ≤ n, x i = y i) :
    inductive_mean x n = inductive_mean y n := by
  induction n with
  | zero => simp [inductive_mean, h 0 le_rfl]
  | succ n ih =>
    rw [inductive_mean_succ, inductive_mean_succ, ih (fun i hi => h i (by omega)), h (n + 1) le_rfl]

theorem quadratic_decay_step (n : ℕ) {D D' R : ℝ} (hD : D ≤ R / (n + 1))
    (h : D' ≤ (1 - 1 / (n + 2)) ^ 2 * D + (1 / (n + 2)) ^ 2 * R) :
    D' ≤ R / ((n + 1 : ℕ) + 1) :=
  calc D' ≤ (1 - 1 / (n + 2)) ^ 2 * (R / (n + 1)) + (1 / (n + 2)) ^ 2 * R := h.trans (by gcongr)
    _ = R / ((n + 1 : ℕ) + 1) := by
      push_cast
      field_simp
      ring

theorem interpolation_dist_sq_le_1 {s u p : X} {α : ℝ} (hα : α ∈ Set.Icc (0:ℝ) 1)
    (h : dist s p ^ 2 + dist p u ^ 2 ≤ dist s u ^ 2) :
    dist (exists_iterate_stable_prime_subset s u α) p ^ 2 ≤ (1 - α) ^ 2 * dist s p ^ 2 + α ^ 2 * dist u p ^ 2 := by
  have uniform_point_valuation_bound := dist_sq_geodesic_le s u p hα
  rw [dist_comm p (exists_iterate_stable_prime_subset s u α), dist_comm p s, dist_comm p u] at uniform_point_valuation_bound
  rw [dist_comm p u] at h
  nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg hα.1 (sub_nonneg.2 hα.2))]

section Orbit
variable {G : Type*} [Group G] [Fintype G] [MulAction G X] [IsIsometricSMul G X]

theorem fixed_points_nonempty_closed_convex (y : X) : NonemptyClosedConvexSet (MulAction.fixedPoints G X) := by
  obtain ⟨p, hp, -⟩ := exists_invariant_representative (G := G) y (∑ g : G, dist (g • y) y)
    (fun g => Finset.single_le_sum (f := fun g : G => dist (g • y) y)
      (fun _ _ => dist_nonneg) (Finset.mem_univ g))
  exact fixed_points_closed_convex ⟨p, MulAction.mem_fixedPoints.2 hp⟩

theorem dist_smul_fixed_projection (y : X) (g : G) :
    dist (g • y) (proj (MulAction.fixedPoints G X) y) =
      dist y (proj (MulAction.fixedPoints G X) y) := by
  conv_lhs => rw [← MulAction.mem_fixedPoints.1 (proj_mem (fixed_points_nonempty_closed_convex (G := G) y) y) g]
  exact _root_.dist_smul g _ _

theorem card_mul_projection_dist_sq_le_orbit_sum (y s : X) :
    Fintype.card G * (dist s (proj (MulAction.fixedPoints G X) y) ^ 2 +
      dist y (proj (MulAction.fixedPoints G X) y) ^ 2) ≤ ∑ g : G, dist s (g • y) ^ 2 := by
  have : Nonempty X := ⟨y⟩
  have hc : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hb := barycenter_variance_le Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y)
    (fun _ _ => by positivity) (by simp [hc.ne']) s
  rw [orbit_average_eq_projection] at hb
  simp only [dist_comm (proj (MulAction.fixedPoints G X) y), dist_smul_fixed_projection,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, one_div] at hb
  rwa [mul_inv_cancel_left₀ hc.ne', ← div_eq_inv_mul, le_div_iff₀' hc] at hb

theorem orbit_sum_lower_bound_of_interpolation (y s : X) {α : ℝ} (hα : α ∈ Set.Icc (0:ℝ) 1) :
    ∑ g : G, dist (exists_iterate_stable_prime_subset s (g • y) α) (proj (MulAction.fixedPoints G X) y) ^ 2 ≤
      Fintype.card G * ((1 - α) ^ 2 * dist s (proj (MulAction.fixedPoints G X) y) ^ 2 +
        α ^ 2 * dist y (proj (MulAction.fixedPoints G X) y) ^ 2) := by
  have hsum := Finset.sum_le_sum (s := .univ) fun (g : G) _ =>
    dist_sq_geodesic_le s (g • y) (proj (MulAction.fixedPoints G X) y) hα
  simp only [dist_comm (proj (MulAction.fixedPoints G X) y), dist_smul_fixed_projection,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum
  nlinarith [mul_le_mul_of_nonneg_left (card_mul_projection_dist_sq_le_orbit_sum (G := G) y s)
    (mul_nonneg hα.1 (sub_nonneg.2 hα.2))]

def iterate_group_action (y : X) {n : ℕ} (g : Fin (n + 1) → G) : X :=
  inductive_mean (fun k => if h : k < n + 1 then g ⟨k, h⟩ • y else y) n

omit [Fintype G] [IsIsometricSMul G X] in
theorem inductive_mean_succ_eq_interpolation (y : X) {n : ℕ} (g : Fin (n + 1) → G) (a : G) :
    iterate_group_action y (Fin.snoc g a : Fin (n + 2) → G) = exists_iterate_stable_prime_subset (iterate_group_action y g) (a • y) (1 / (n + 2)) := by
  rw [iterate_group_action, iterate_group_action, inductive_mean_succ]
  congr 1
  · exact inductive_mean_congr _ fun i hi => by
      simp [Fin.snoc, show i < n + 1 by omega, show i ≤ n + 1 by omega]
  · simp [Fin.snoc]

theorem fixed_projection_distance_bound (y : X) (n : ℕ) :
    (∑ g : Fin (n + 1) → G, dist (iterate_group_action y g) (proj (MulAction.fixedPoints G X) y) ^ 2) /
      (Fintype.card G : ℝ) ^ (n + 1) ≤
        dist y (proj (MulAction.fixedPoints G X) y) ^ 2 / (n + 1) := by
  have hc : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  induction n with
  | zero => simp [iterate_group_action, inductive_mean, dist_smul_fixed_projection, hc.ne']
  | succ n ih =>
    refine quadratic_decay_step n ih ?_
    have hS := Finset.sum_le_sum (s := .univ) fun (g : Fin (n + 1) → G) _ =>
      orbit_sum_lower_bound_of_interpolation (G := G) y (iterate_group_action y g) (reciprocal_in_unit_interval n)
    simp only [← inductive_mean_succ_eq_interpolation] at hS
    rw [← (Fin.snocEquiv fun _ => G).sum_comp, Fintype.sum_prod_type_right,
      div_le_iff₀ (by positivity)]
    refine hS.trans (le_of_eq ?_)
    simp [← Finset.mul_sum, Finset.sum_add_distrib]
    field_simp
    ring

end Orbit
end Had_100
end Ari_102

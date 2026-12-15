module

public import P.ProjMem_M64211

@[expose] public section

noncomputable section
namespace Ari_102
namespace Had_100
variable {X : Type*} [MetricSpace X] [Had_100 X]

theorem reciprocal_in_unit_interval (n : ℕ) : (1 / (n + 2) : ℝ) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])⟩

theorem inductive_mean_succ (x : ℕ → X) (n : ℕ) :
    inductive_mean x (n + 1) = exists_iterate_stable_prime_subset (inductive_mean x n) (x (n + 1)) (1 / (n + 2)) := rfl

theorem inductive_mean_congr {x y : ℕ → X} (n : ℕ) (h : ∀ i ≤ n, x i = y i) : inductive_mean x n = inductive_mean y n := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih => rw [inductive_mean_succ, inductive_mean_succ, ih fun i hi => h i (hi.trans n.le_succ), h _ le_rfl]

theorem quadratic_decay_step (n : ℕ) {D D' R : ℝ} (hD : D ≤ R / (n + 1))
    (h : D' ≤ (1 - 1 / (n + 2)) ^ 2 * D + (1 / (n + 2)) ^ 2 * R) : D' ≤ R / ((n + 1 : ℕ) + 1) := by
  refine h.trans ((add_le_add_left (mul_le_mul_of_nonneg_left hD (sq_nonneg _)) _).trans_eq ?_)
  push_cast
  field_simp
  ring

theorem interpolation_dist_sq_le_1 {s u p : X} {α : ℝ} (hα : α ∈ Set.Icc (0:ℝ) 1)
    (h : dist s p ^ 2 + dist p u ^ 2 ≤ dist s u ^ 2) :
    dist (exists_iterate_stable_prime_subset s u α) p ^ 2 ≤ (1 - α) ^ 2 * dist s p ^ 2 + α ^ 2 * dist u p ^ 2 := by
  have cn := dist_sq_geodesic_le s u p hα
  have drop := mul_le_mul_of_nonneg_left h (mul_nonneg hα.1 (sub_nonneg.2 hα.2))
  rw [dist_comm p, dist_comm p s, dist_comm p u] at cn
  rw [dist_comm p u] at drop
  linarith

section Orbit
variable {G : Type*} [Group G] [Fintype G] [MulAction G X] [IsIsometricSMul G X]

theorem fixed_points_nonempty_closed_convex (y : X) : NonemptyClosedConvexSet (MulAction.fixedPoints G X) := by
  obtain ⟨p, hp, -⟩ := exists_invariant_representative (G := G) y (∑ g : G, dist (g • y) y) fun g =>
    Finset.single_le_sum (f := fun g : G => dist (g • y) y) (fun _ _ => dist_nonneg) (Finset.mem_univ g)
  exact fixed_points_closed_convex ⟨p, hp⟩

theorem dist_smul_fixed_projection (y : X) (g : G) :
    dist (g • y) (proj (MulAction.fixedPoints G X) y) = dist y (proj (MulAction.fixedPoints G X) y) := by
  conv_lhs => rw [← proj_mem (fixed_points_nonempty_closed_convex (G := G) y) y g, dist_smul]

theorem card_mul_projection_dist_sq_le_orbit_sum (y s : X) :
    Fintype.card G * (dist s (proj (MulAction.fixedPoints G X) y) ^ 2 +
      dist y (proj (MulAction.fixedPoints G X) y) ^ 2) ≤ ∑ g : G, dist s (g • y) ^ 2 := by
  have : Nonempty X := ⟨y⟩
  have card : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have var := barycenter_variance_le Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y)
    (fun _ _ => by positivity) (by simp [card.ne']) s
  simp only [orbit_average_eq_projection, dist_comm (proj _ y), dist_smul_fixed_projection, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at var
  rw [← mul_assoc, one_div_mul_cancel card.ne', one_mul, one_div, ← div_eq_inv_mul, le_div_iff₀ card] at var
  linarith

theorem orbit_sum_lower_bound_of_interpolation (y s : X) {α : ℝ} (hα : α ∈ Set.Icc (0:ℝ) 1) :
    ∑ g : G, dist (exists_iterate_stable_prime_subset s (g • y) α) (proj (MulAction.fixedPoints G X) y) ^ 2 ≤
      Fintype.card G * ((1 - α) ^ 2 * dist s (proj (MulAction.fixedPoints G X) y) ^ 2 +
        α ^ 2 * dist y (proj (MulAction.fixedPoints G X) y) ^ 2) := by
  set p := proj (MulAction.fixedPoints G X) y with hp
  have cn (g : G) : dist (exists_iterate_stable_prime_subset s (g • y) α) p ^ 2 ≤
      (1 - α) * dist s p ^ 2 + α * dist y p ^ 2 - α * (1 - α) * dist s (g • y) ^ 2 := by
    have := dist_sq_geodesic_le s (g • y) p hα
    rwa [dist_comm p, dist_comm p s, dist_comm p (g • y), dist_smul_fixed_projection] at this
  have total := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => cn g
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at total
  have drop := mul_le_mul_of_nonneg_left (card_mul_projection_dist_sq_le_orbit_sum (G := G) y s) (mul_nonneg hα.1 (sub_nonneg.2 hα.2))
  rw [← hp] at drop
  linarith

def iterate_group_action (y : X) {n : ℕ} (g : Fin (n + 1) → G) : X :=
  inductive_mean (fun k => if h : k < n + 1 then g ⟨k, h⟩ • y else y) n

omit [Fintype G] [IsIsometricSMul G X] in
theorem inductive_mean_succ_eq_interpolation (y : X) {n : ℕ} (g : Fin (n + 1) → G) (a : G) :
    iterate_group_action y (Fin.snoc g a : Fin (n + 2) → G) = exists_iterate_stable_prime_subset (iterate_group_action y g) (a • y) (1 / (n + 2)) := by
  rw [iterate_group_action, inductive_mean_succ, dite_eq_left (Nat.lt_succ_self _)]
  congr 1
  · refine inductive_mean_congr n fun i hi => ?_
    have lt : i < n + 1 := Nat.lt_succ_of_le hi
    rw [dite_eq_left lt, dite_eq_left (lt.trans (Nat.lt_succ_self _))]
    exact congrArg (· • y) (Fin.snoc_castSucc (α := fun _ => G) a g ⟨i, lt⟩)
  · exact congrArg (· • y) (Fin.snoc_last (α := fun _ => G) a g)

theorem fixed_projection_distance_bound (y : X) (n : ℕ) :
    (∑ g : Fin (n + 1) → G, dist (iterate_group_action y g) (proj (MulAction.fixedPoints G X) y) ^ 2) /
      (Fintype.card G : ℝ) ^ (n + 1) ≤ dist y (proj (MulAction.fixedPoints G X) y) ^ 2 / (n + 1) := by
  have card : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  induction n with
  | zero =>
    have first (g : Fin 1 → G) : iterate_group_action y g = g 0 • y := rfl
    simp [first, dist_smul_fixed_projection, card.ne']
  | succ n ih =>
    refine quadratic_decay_step n ih ?_
    rw [← (Fin.snocEquiv fun _ => G).sum_comp, Fintype.sum_prod_type_right, div_le_iff₀ (by positivity)]
    have step (g : Fin (n + 1) → G) :=
      orbit_sum_lower_bound_of_interpolation (G := G) y (iterate_group_action y g) (reciprocal_in_unit_interval n)
    simp only [← inductive_mean_succ_eq_interpolation] at step
    refine (Finset.sum_le_sum fun g _ => step g).trans_eq ?_
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    field_simp
    ring

end Orbit
end Had_100
end Ari_102

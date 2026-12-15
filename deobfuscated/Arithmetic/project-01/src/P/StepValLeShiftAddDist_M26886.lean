module

public import P.SmulStepBounds_M47387
public import P.RepresentsUltralimitScalarAction_M58294

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace Ari_102
namespace Mri_100
open MetricCone Con_101
variable {L : Type*} [CompleteValuedLattice L]

theorem step_val_le_shift_add_dist (x y : Mri_100 L) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    val (x.step a) ≤ val (y.step (a - r)) + dist x y ^ 2 / r ^ 2 := by
  have h : rel (x.step a) (y.step (a - r)) ≤ dist x y ^ 2 / r ^ 2 :=
    (le_div_iff₀' (by positivity)).2 (rel_map_le_of_subgroup_bound x y a hr)
  have := val_mono (inf_le_right : x.step a ⊓ y.step (a - r) ≤ _)
  rw [rel] at h
  linarith

theorem step_val_limit_comparison {L' : Type*} [CompleteValuedLattice L'] {α : Type*} {l : Filter α} [l.NeBot] {x : α → Mri_100 L}
    {y : α → Mri_100 L'} {x₀ : Mri_100 L} {y₀ : Mri_100 L'} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, val ((x n).step a) ≤ val ((y n).step a)) (a : ℝ) : val (x₀.step a) ≤ val (y₀.step a) := by
  refine ge_of_tendsto (tendsto_step_val_left y₀ a) (eventually_nhdsWithin_of_forall fun b (hb : b < a) => ?_)
  have hr : 0 < (a - b) / 2 := by linarith
  set r := (a - b) / 2 with hrd
  have lim : Tendsto (fun n => val (y₀.step b) + dist (y n) y₀ ^ 2 / r ^ 2 + dist x₀ (x n) ^ 2 / r ^ 2) l
      (𝓝 (val (y₀.step b) + dist y₀ y₀ ^ 2 / r ^ 2 + dist x₀ x₀ ^ 2 / r ^ 2)) :=
    ((((hy.dist tendsto_const_nhds).pow 2).div_const _).const_add _).add
      (((tendsto_const_nhds.dist hx).pow 2).div_const _)
  simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero] at lim
  refine ge_of_tendsto' lim fun n => ?_
  have h₁ := step_val_le_shift_add_dist x₀ (x n) a hr
  have h₂ := step_val_le_shift_add_dist (y n) y₀ (a - r) hr
  rw [show a - r - r = b by rw [hrd]; ring] at h₂
  linarith [h n (a - r)]

theorem step_val_limit_equality {L' : Type*} [CompleteValuedLattice L'] {α : Type*} {l : Filter α} [l.NeBot] {x : α → Mri_100 L}
    {y : α → Mri_100 L'} {x₀ : Mri_100 L} {y₀ : Mri_100 L'} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, val ((x n).step a) = val ((y n).step a)) : x₀.exists_computable_theta_level = y₀.exists_computable_theta_level :=
  mee_100 _ fun a => by
    rw [measure_ici_eq_step]
    exact le_antisymm (step_val_limit_comparison hy hx (fun n b => (h n b).ge) a)
      (step_val_limit_comparison hx hy (fun n b => (h n b).le) a)

theorem filtration_smul_mono (t : ℝ≥0) {x y : Mri_100 L} (h : x ≤ y) : t • x ≤ t • y := fun a => by
  rw [smul_eq_left_mul_matrix, smul_eq_left_mul_matrix, unitriangular_reduction_step, unitriangular_reduction_step]
  split_ifs
  exacts [le_rfl, h _]

theorem prime_weight_mono (A : ℝ≥0) {x y : Mri_100 L} (h : x ≤ y) : x.prime_weight_bound_of_uniform_estimate A ≤ y.prime_weight_bound_of_uniform_estimate A := fun a => by
  rw [truncated_filtration_step, truncated_filtration_step]
  split_ifs
  exacts [le_rfl, h _, le_rfl]

theorem smul_filtration_shift {t : ℝ≥0} (ht : t ≠ 0) (x : Mri_100 L) (c : ℝ) :
    t • x.represents_ultralimit_scalar_action c = (t • x).represents_ultralimit_scalar_action (t * c) := by
  refine Mri_100.ext (funext fun a => ?_)
  rw [smul_step_bounds ht, shift_step, shift_step, smul_step_bounds ht, sub_div,
    mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 ht)]

theorem tendsto_filtration_shift {α : Type*} {l : Filter α} {x : α → Mri_100 L} {c : α → ℝ} {x₀ : Mri_100 L} {c₀ : ℝ}
    (hx : Tendsto x l (𝓝 x₀)) (hc : Tendsto c l (𝓝 c₀)) :
    Tendsto (fun n => (x n).represents_ultralimit_scalar_action (c n)) l (𝓝 (x₀.represents_ultralimit_scalar_action c₀)) := by
  have bound : ∀ n, dist ((x n).represents_ultralimit_scalar_action (c n)) (x₀.represents_ultralimit_scalar_action c₀) ≤ dist (x n) x₀ + |c n - c₀| * √(paired_integrals_eq_diagonal L) :=
    fun n => (dist_triangle _ (x₀.represents_ultralimit_scalar_action (c n)) _).trans (add_le_add (dist_scalar_action_1 _ _ _).le
      (dist_le_of_mutual_shift (abs_nonneg _) (fun a => x₀.anti (by linarith [le_abs_self (c n - c₀)]))
        fun a => x₀.anti (by linarith [neg_abs_le (c n - c₀)])))
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) bound ?_)
  simpa using (tendsto_iff_dist_tendsto_zero.1 hx).add ((hc.sub_const c₀).abs.mul_const √(paired_integrals_eq_diagonal L))

end Mri_100
end Ari_102

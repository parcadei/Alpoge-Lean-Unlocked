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
  have h := (le_div_iff₀' (by positivity)).2 (rel_map_le_of_subgroup_bound x y a hr)
  have := val_mono (inf_le_right : x.step a ⊓ y.step (a - r) ≤ _)
  unfold rel at h
  linarith

private theorem eventually_dist_sq_div_lt {α X : Type*} [PseudoMetricSpace X] {l : Filter α}
    {x : α → X} {x₀ : X} (hx : Tendsto x l (𝓝 x₀)) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, dist (x n) x₀ ^ 2 / r ^ 2 < ε :=
  (((tendsto_iff_dist_tendsto_zero.1 hx).pow 2).div_const _).eventually_lt_const (by simpa)

theorem step_val_limit_comparison {L' : Type*} [CompleteValuedLattice L'] {α : Type*} {l : Filter α} [l.NeBot]
    {x : α → Mri_100 L}
    {y : α → Mri_100 L'} {x₀ : Mri_100 L} {y₀ : Mri_100 L'} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, val ((x n).step a) ≤ val ((y n).step a)) (a : ℝ) :
    val (x₀.step a) ≤ val (y₀.step a) := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨b, hb, hbv⟩ := exists_left_step_valuation_lt y₀ a (ε := ε / 3) (by positivity)
  obtain ⟨r, hr, rfl⟩ : ∃ r > 0, b = a - r - r := ⟨(a - b) / 2, by linarith, by ring⟩
  obtain ⟨n, hn1, hn2⟩ := ((eventually_dist_sq_div_lt hx r (ε := ε / 3) (by positivity)).and
    (eventually_dist_sq_div_lt hy r (ε := ε / 3) (by positivity))).exists
  have e1 := step_val_le_shift_add_dist x₀ (x n) a hr
  rw [dist_comm] at e1
  linarith [h n (a - r), step_val_le_shift_add_dist (y n) y₀ (a - r) hr]

private local instance h_arg_6083 (x : Mri_100 L) : IsFiniteMeasure (theta_add_two_smul x x) :=
  (torsion_lattice_criterion x x).choose_spec.1

private local instance h_arg_7577 (x : Mri_100 L) : IsFiniteMeasure x.exists_computable_theta_level := by
  unfold exists_computable_theta_level
  infer_instance

private theorem measure_ici_eq_step_value (x : Mri_100 L) (a : ℝ) : x.exists_computable_theta_level.real (Set.Ici a) = val (x.step a) := by
  have h1 : (theta_add_two_smul x x).real (Set.Ici a ×ˢ Set.Ici a) = val (x.step a ⊓ x.step a) :=
    (torsion_lattice_criterion x x).choose_spec.2 a a
  rw [exists_computable_theta_level, map_measureReal_apply measurable_fst measurableSet_Ici, ← Set.prod_univ,
    ← Set.Ici_union_Iio (a := a), Set.prod_union, measureReal_union
      (Set.disjoint_prod.2 (.inr (Set.Ici_disjoint_Iio le_rfl))) (measurableSet_Ici.prod
      measurableSet_Iio), h1, measure_upper_lower_rectangle, rel, add_sub_cancel]

theorem step_val_limit_equality {L' : Type*} [CompleteValuedLattice L'] {α : Type*} {l : Filter α} [l.NeBot]
    {x : α → Mri_100 L}
    {y : α → Mri_100 L'} {x₀ : Mri_100 L} {y₀ : Mri_100 L'} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, val ((x n).step a) = val ((y n).step a)) : x₀.exists_computable_theta_level = y₀.exists_computable_theta_level := by
  refine Measure.ext_of_Ici _ _ fun a => ?_
  rw [← ofReal_measureReal, ← ofReal_measureReal, measure_ici_eq_step_value, measure_ici_eq_step_value,
    le_antisymm (step_val_limit_comparison hx hy (fun n b => (h n b).le) a)
      (step_val_limit_comparison hy hx (fun n b => (h n b).ge) a)]

theorem filtration_smul_mono (t : ℝ≥0) {x y : Mri_100 L} (h : x ≤ y) : t • x ≤ t • y := by
  intro a
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · simpa only [smul_step_bounds ht] using h _

theorem prime_weight_mono (A : ℝ≥0) {x y : Mri_100 L} (h : x ≤ y) : x.prime_weight_bound_of_uniform_estimate A ≤ y.prime_weight_bound_of_uniform_estimate A := by
  intro a
  rw [truncated_filtration_step, truncated_filtration_step]
  split_ifs <;> simp [h a]

theorem smul_filtration_shift {t : ℝ≥0} (ht : t ≠ 0) (x : Mri_100 L) (c : ℝ) :
    t • x.represents_ultralimit_scalar_action c = (t • x).represents_ultralimit_scalar_action (t * c) := by
  refine Mri_100.ext (funext fun a => ?_)
  simp [smul_step_bounds ht, sub_div, ht]

private theorem scalar_action_lipschitz (x : Mri_100 L) (c d : ℝ) :
    dist (x.represents_ultralimit_scalar_action c) (x.represents_ultralimit_scalar_action d) ≤ |c - d| * √(paired_integrals_eq_diagonal L) := by
  apply dist_le_of_mutual_shift (abs_nonneg _) <;> intro a <;> simp only [shift_step] <;>
    exact x.anti (by linarith [le_abs_self (c - d), neg_abs_le (c - d)])

theorem tendsto_filtration_shift {α : Type*} {l : Filter α} {x : α → Mri_100 L} {c : α → ℝ} {x₀ : Mri_100 L}
    {c₀ : ℝ}
    (hx : Tendsto x l (𝓝 x₀)) (hc : Tendsto c l (𝓝 c₀)) :
    Tendsto (fun n => (x n).represents_ultralimit_scalar_action (c n)) l (𝓝 (x₀.represents_ultralimit_scalar_action c₀)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hx ⊢
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_triangle _ (x₀.represents_ultralimit_scalar_action (c n)) _).trans
    (add_le_add (dist_scalar_action_1 (x n) x₀ (c n)).le (scalar_action_lipschitz x₀ (c n) c₀))) ?_
  simpa [Real.dist_eq] using hx.add ((tendsto_iff_dist_tendsto_zero.1 hc).mul_const (√(paired_integrals_eq_diagonal L)))

end Mri_100
end Ari_102

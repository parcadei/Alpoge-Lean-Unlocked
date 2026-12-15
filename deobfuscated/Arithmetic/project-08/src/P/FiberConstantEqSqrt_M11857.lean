module

public import P.PolynomialExpressionBoundMapOfMonomial_M76271
public import P.TendstoNormalizedDepthWeight_M17947

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem h_arg_9408.step_constant_on_left {L : Type*} [CompleteValuedLattice L] {x : Mri_100 L} (hx : (Set.range x.step).Finite) (a : ℝ) :
    ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, x.step s = x.step a := by
  have fin : ((val '' Set.range x.step) \ {val (x.step a)}).Finite := (hx.image _).sdiff
  obtain ⟨l, hl, mab_100⟩ := (nhdsLT_basis a).eventually_iff.1
    ((x.tendsto_step_val_left a).eventually (fin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl))
  refine ⟨a - l, sub_pos.2 hl, fun s hs => ?_⟩
  rcases hs.2.eq_or_lt with rfl | lt
  · rfl
  have e : val (x.step s) = val (x.step a) := by
    by_contra ne
    exact mab_100 ⟨by simpa using hs.1, lt⟩ ⟨Set.mem_image_of_mem _ (Set.mem_range_self s), ne⟩
  exact (Con_101.eq_of_le_of_val_ge (x.anti lt.le) e.le).symm

private theorem le_sqrt_of_quadratic_bound {a b C : ℝ} (h : ∀ δ > 0, a ≤ b + C * δ) : a ≤ b := by
  have lim : Tendsto (fun δ : ℝ => b + C * δ) (𝓝[>] 0) (𝓝 (b + C * 0)) :=
    ((tendsto_id.const_mul C).const_add b).mono_left nhdsWithin_le_nhds
  rw [mul_zero, add_zero] at lim
  exact ge_of_tendsto lim (eventually_mem_nhdsWithin.mono h)

namespace FixedPairDecomposition

def decomposition_of_finite_step_range (y : M.F) (hy : (Set.range y.step).Finite) : FixedPairDecomposition M where
  step a := SaturatedSiegelFamilyData.const (y.step a)
  fin := (hy.image SaturatedSiegelFamilyData.const).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩)
  deg _ := (SaturatedSiegelFamilyData.const_condition_and_bound _).1
  anti _ _ h _ := submodule_family_sum_mono fun _ => y.anti h
  left a := (h_arg_9408.step_constant_on_left hy a).imp fun _ h => ⟨h.1, fun s hs => congrArg _ (h.2 s hs)⟩
  low := (Mri_100.finite_left_step_of_finite_range hy).low.imp fun _ => congrArg _
  high := (Mri_100.finite_left_step_of_finite_range hy).high.imp fun _ => congrArg _

theorem constant_fiber_apply (y : M.F) (hy) (p : K × K) : (decomposition_of_finite_step_range y hy).exi_113 p = y :=
  Mri_100.ext (funext fun _ => SaturatedSiegelFamilyData.const_fiber _ p)

theorem constant_residue_data (y : M.F) (hy) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ) :
    (decomposition_of_finite_step_range y hy).exists_glued_residue_data g hg q = coordinate_filtration fun _ => y :=
  Mri_100.ext (funext fun _ => SaturatedSiegelFamilyData.glue_const _ hg q)

variable (c : FixedPairDecomposition M)

theorem fib_105 {p : K × K} (hp : p ≠ 0) : isi_100 (c.exi_113 p) = √(c.integral_constant_2 c) := by
  rw [← one_mul (c.integral_constant_2 c), (fiber_model_monotone hp).scaled_self_pairing_eq_norm_sq (x := c.exi_113 p) fun _ => rfl, Real.sqrt_sq (matrix_norm_nonneg _)]

theorem abs_difference_le_norm_mul_dist (z z' : M.F) (s : OnePoint K) :
    matrix_family_bilinear_form z (c.exi_113 (field_range_le_of_ratios_generate s)) - matrix_family_bilinear_form z' (c.exi_113 (field_range_le_of_ratios_generate s)) ≤ √(c.integral_constant_2 c) * dist z z' := by
  rw [matrix_family_pairing_comm z, matrix_family_pairing_comm z', ← c.fib_105 (one_point_factor_ne_zero s)]
  exact pairing_sub_le_dist_mul_norm _ z z'

variable [Infinite K]

theorem tendsto_pairing_one_point (y : M.F) (hy) : Tendsto (fun s : OnePoint K => matrix_family_bilinear_form y (c.exi_113 (field_range_le_of_ratios_generate s))) cofinite
    (𝓝 ((decomposition_of_finite_step_range y hy).integral_constant_2 c)) := by
  simpa only [constant_fiber_apply] using (decomposition_of_finite_step_range y hy).tendsto_pairing_cofinite c

theorem fiber_pairing_bound (z : M.F) :
    ∃ r, Tendsto (fun s : OnePoint K => matrix_family_bilinear_form z (c.exi_113 (field_range_le_of_ratios_generate s))) cofinite (𝓝 r) := by
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨map_neBot, fun ε hε => ?_⟩)
  obtain ⟨y, hy, -, mab_100⟩ := z.exists_finite_step_approximation_1 (ε := ε / 4 / (√(c.integral_constant_2 c) + 1)) (by positivity)
  rw [lt_div_iff₀ (by positivity)] at mab_100
  refine ⟨Metric.ball ((decomposition_of_finite_step_range y hy).integral_constant_2 c) (ε / 2), ?_, fun u hu v wed_100 =>
    (dist_triangle_right u v _).trans_lt ((add_lt_add hu wed_100).trans_eq (add_halves ε))⟩
  rw [mem_map]
  filter_upwards [Metric.tendsto_nhds.1 (c.tendsto_pairing_one_point y hy) (ε / 4) (by positivity)] with s hs
  have h₁ := c.abs_difference_le_norm_mul_dist z y s
  have h₂ := c.abs_difference_le_norm_mul_dist y z s
  rw [dist_comm] at h₂
  rw [Real.dist_eq, abs_lt] at hs
  rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [dist_nonneg (x := z) (y := y)]

theorem mul_le_residue_pairing {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {r : ℝ}
    (hr : Tendsto (fun s : OnePoint K => matrix_family_bilinear_form z (c.exi_113 (field_range_le_of_ratios_generate s))) cofinite (𝓝 r)) (q : ℕ) :
    q * r ≤ matrix_family_bilinear_form (c.exists_glued_residue_data g hg q) (coordinate_filtration fun _ => z) := by
  refine le_sqrt_of_quadratic_bound (C := q * √(c.integral_constant_2 c) + isi_100 (c.exists_glued_residue_data g hg q) * √q) fun δ hδ => ?_
  obtain ⟨y, hy, -, mab_100⟩ := z.exists_finite_step_approximation_1 hδ
  have h₁ : r - (decomposition_of_finite_step_range y hy).integral_constant_2 c ≤ √(c.integral_constant_2 c) * δ :=
    le_of_tendsto' (hr.sub (c.tendsto_pairing_one_point y hy)) fun s =>
      (c.abs_difference_le_norm_mul_dist z y s).trans (mul_le_mul_of_nonneg_left mab_100.le (Real.sqrt_nonneg _))
  have h₂ := (glued_model_monotone hg q).scaled_pairing_le_bilinear_form (c := decomposition_of_finite_step_range y hy) (c' := c) (x := (decomposition_of_finite_step_range y hy).exists_glued_residue_data g hg q)
    (y := c.exists_glued_residue_data g hg q) (fun _ => rfl) fun _ => rfl
  rw [constant_residue_data, matrix_family_pairing_comm] at h₂
  have sum : dist (coordinate_filtration fun _ : Fin q => y) (coordinate_filtration fun _ => z) ≤ √q * δ := by
    rw [← Real.sqrt_sq dist_nonneg, coordinate_dist_sq_eq_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      Real.sqrt_mul q.cast_nonneg, Real.sqrt_sq dist_nonneg, dist_comm]
    exact mul_le_mul_of_nonneg_left mab_100.le (Real.sqrt_nonneg _)
  have h₃ := (pairing_sub_le_dist_mul_norm (c.exists_glued_residue_data g hg q) _ _).trans (mul_le_mul_of_nonneg_left sum (matrix_norm_nonneg _))
  have h₄ := mul_le_mul_of_nonneg_left h₁ (q.cast_nonneg (α := ℝ))
  linarith

end FixedPairDecomposition
end weighted_atlas_transform
end Ari_102

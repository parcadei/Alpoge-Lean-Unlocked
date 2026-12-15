module

public import P.TruncApply_M98531
public import P.StepPairingEqIntegral_M95519
public import P.NormKroneckerEqMul_M07387
public import P.ExistsUniformWeightPowerBound_M00188

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K}

private theorem integral_shifted_tail_formula {f f' : ℝ → ℝ} (hf : Integrable f) (R : ℝ) (low : ∀ a ≤ R, f' a = f a)
    (high : ∀ a > R, f' a = f (a - 1)) : ∫ a, f' a = (∫ a, f a) + ∫ a in (R - 1)..R, f a := by
  have e : f' = fun a => (Set.Iic R).indicator f a + (Set.Ioi (R - 1)).indicator f (a - 1) := funext fun a => by
    rcases le_or_gt a R with h | h
    · rw [Set.indicator_of_mem (Set.mem_Iic.2 h), Set.indicator_of_notMem (by simpa using h), low a h, add_zero]
    · rw [Set.indicator_of_notMem (by simpa using h), Set.indicator_of_mem (by simpa using h), high a h, zero_add]
  rw [e, integral_add (hf.indicator measurableSet_Iic) ((hf.indicator measurableSet_Ioi).comp_sub_right 1),
    integral_sub_right_eq_self ((Set.Ioi (R - 1)).indicator f) 1, integral_indicator measurableSet_Iic,
    integral_indicator measurableSet_Ioi,
    ← intervalIntegral.integral_Iic_add_Ioi (b := R - 1) hf.integrableOn hf.integrableOn,
    ← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn]
  ring

private theorem eventually_affine_ratio_tends_to_slope {c : ℕ → ℝ} {N : ℕ} {m : ℝ} (h : ∀ q ≥ N, c (q + 1) = c q + m) :
    Tendsto (fun q : ℕ => c q / q) atTop (𝓝 m) := by
  have lin : ∀ q ≥ N, c q = c N - N * m + q * m := fun q hq => by
    induction q, hq using Nat.le_induction with
    | base => ring
    | succ q hq ih => rw [h q hq, ih]; push_cast; ring
  have lim := (tendsto_const_div_atTop_nhds_zero_nat (c N - N * m)).add_const m
  rw [zero_add] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with q hq h0
  have : (q : ℝ) ≠ 0 := by positivity
  rw [lin q hq]
  field_simp

private theorem uniform_approximation_implies_convergence {c : ℕ → ℝ}
    (h : ∀ ε > 0, ∃ (c' : ℕ → ℝ) (m : ℝ), Tendsto c' atTop (𝓝 m) ∧ ∀ q, |c q - c' q| ≤ ε) :
    ∃ m, Tendsto c atTop (𝓝 m) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨c', m, lim, mab_100⟩ := h (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 lim.cauchySeq (ε / 3) (by positivity)
  refine ⟨N, fun q hq => ?_⟩
  have h₁ := abs_le.1 (mab_100 q)
  have h₂ := abs_le.1 (mab_100 N)
  have h₃ := abs_lt.1 (hN q hq)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]

section
variable {J : Type} [Fintype J]
theorem coordinate_dist_sq_eq_sum (x y : J → M.F) : dist (coordinate_filtration x) (coordinate_filtration y) ^ 2 = ∑ j, dist (x j) (y j) ^ 2 := by
  simp only [dist_sq_eq_symm_integral, ← pairing_self_eq_norm_sq, coordinate_pairing_eq_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

theorem product_filtration_formula (S : J → M.Sub Unit) : Mri_100.algebraic_independent_of_adjoin_eq_top (deriv_eq_sum_of_weighted_sum S) = coordinate_filtration fun j => Mri_100.algebraic_independent_of_adjoin_eq_top (S j) := by
  ext1
  funext a
  change _ = deriv_eq_sum_of_weighted_sum fun j => (Mri_100.algebraic_independent_of_adjoin_eq_top (S j)).step a
  simp only [Mri_100.single_step_apply]
  split_ifs
  exacts [product_top_eq_top.symm, rfl, submodule_sum_bot.symm]
end

theorem step_eq_sum_shifted_steps (z : M.F) (q : ℕ) (a : ℝ) : (subspace_complexity_filtration z q).step a = deriv_eq_sum_of_weighted_sum fun i : Fin q => z.step (a - (i : ℕ)) := rfl

theorem dist_filtration_eq_sqrt_mul_1 (z z' : M.F) (q : ℕ) : dist (subspace_complexity_filtration z q) (subspace_complexity_filtration z' q) = √q * dist z z' := by
  rw [← Real.sqrt_sq dist_nonneg, subspace_complexity_filtration, subspace_complexity_filtration, coordinate_dist_sq_eq_sum]
  simp [Mri_100.dist_scalar_action_1]

theorem bounded_of_integral_filtration {z : M.F} {R : ℕ} (h : is_bounded_integral_filtration z R) : z.BoundedFiltration R where
  low a ha := top_le_iff.1 (h.2.1 ▸ z.anti ha)
  high a ha := by
    rw [h.1 a, ← le_bot_iff, ← h.2.2]
    refine z.anti ?_
    have : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
    exact_mod_cast this

namespace SaturatedSiegelFamilyData
variable (𝔟 : SaturatedSiegelFamilyData M) {g : Matrix (Fin 2) (Fin 2) K}

def matrix_weight (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (q : ℕ) : ℝ :=
  matrix_family_bilinear_form (subspace_complexity_filtration z q) (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.exists_glued_residue_data g q)) - matrix_family_bilinear_form (subspace_complexity_filtration (0 : M.F) q) (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.exists_glued_residue_data g q))

def matrix_scale_weight (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (z : M.F) (a : ℝ) : ℝ := 𝔟.matrix_sequence_measure g q fun i => z.step (a - i)

theorem integrable_scale_weight_sub (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (z z' : M.F) :
    Integrable fun a => 𝔟.matrix_scale_weight g q z a - 𝔟.matrix_scale_weight g q z' a := by
  have := (Mri_100.integrable_meet_step_sub (𝔟.exists_glued_residue_data g q) (subspace_complexity_filtration z q)).sub
    (Mri_100.integrable_meet_step_sub (𝔟.exists_glued_residue_data g q) (subspace_complexity_filtration z' q))
  exact this.congr (.of_forall fun a => sub_sub_sub_cancel_right _ _ _)

theorem matrix_weight_sub (g : Matrix (Fin 2) (Fin 2) K) (z z' : M.F) (q : ℕ) :
    𝔟.matrix_weight g z q - 𝔟.matrix_weight g z' q = ∫ a, (𝔟.matrix_scale_weight g q z a - 𝔟.matrix_scale_weight g q z' a) := by
  rw [matrix_weight, matrix_weight, sub_sub_sub_cancel_right, matrix_family_pairing_comm, matrix_family_pairing_comm (subspace_complexity_filtration z' q), Mri_100.step_pairing_eq_integral,
    Mri_100.step_pairing_eq_integral, ← integral_sub (Mri_100.integrable_meet_step_sub _ _) (Mri_100.integrable_meet_step_sub _ _)]
  exact integral_congr_ae (.of_forall fun a => sub_sub_sub_cancel_right _ _ _)

theorem matrix_weight_zero (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : 𝔟.matrix_weight g 0 q = 0 := sub_self _

theorem glued_residue_error (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (q : ℕ) :
    𝔟.matrix_weight g z q = ∫ a, (𝔟.matrix_scale_weight g q z a - 𝔟.matrix_scale_weight g q 0 a) := by
  rw [← matrix_weight_sub, matrix_weight_zero, sub_zero]

variable (hg : g.det ≠ 0)
include hg

theorem matrix_weight_add_nat {z : M.F} {R : ℝ} (hz : z.BoundedFiltration R) {q : ℕ} {a : ℝ} (h : a ≤ q - R) (n : ℕ) :
    𝔟.matrix_scale_weight g (q + n) z a = 𝔟.matrix_scale_weight g q z a + n * 𝔟.exi_111 :=
  𝔟.sequence_measure_add_of_eventually_top hg (fun i hi => hz.low _ (by linarith [(Nat.cast_le (α := ℝ)).2 hi])) n

theorem scale_weight_succ {z : M.F} {R : ℝ} (hz : z.BoundedFiltration R) (q : ℕ) {a : ℝ} (h : R < a) :
    𝔟.matrix_scale_weight g (q + 1) z a = 𝔟.matrix_scale_weight g q z (a - 1) := by
  rw [matrix_scale_weight, 𝔟.matrix_measure_shift hg (hz.high _ (by simpa using h)), matrix_scale_weight]
  simp only [Nat.cast_succ, sub_sub, add_comm]

theorem zero_scale_weight_eq_rank_multiple {R : ℕ} {a : ℝ} (h : a ∈ Set.Ioc (R - 1 : ℝ) R) : 𝔟.matrix_scale_weight g (2 * R) 0 a = R * 𝔟.exi_111 := by
  have bot : ∀ i < R, (0 : M.F).step (a - i) = ⊥ := fun i hi => by
    have : (i : ℝ) + 1 ≤ R := by exact_mod_cast hi
    exact Mri_100.const_step_eq_bot_of_lt (by linarith [h.1])
  have top := 𝔟.sequence_measure_add_of_eventually_top hg (q := 0) (X := fun i => (0 : M.F).step (a - (i + R : ℕ)))
    (fun i _ => Mri_100.const_step_eq_top (by push_cast; linarith [h.2, i.cast_nonneg (α := ℝ)])) R
  rw [matrix_sequence_measure_zero, zero_add, zero_add] at top
  rw [two_mul, matrix_scale_weight, 𝔟.sequence_measure_shift hg R bot, top]

theorem centered_scale_weight_formula {z : M.F} {R : ℕ} (hz : z.BoundedFiltration R) {q : ℕ} (hq : 2 * R ≤ q) : 𝔟.matrix_weight g z (q + 1) =
    𝔟.matrix_weight g z q + ∫ a in (R - 1 : ℝ)..R, (𝔟.matrix_scale_weight g (2 * R) z a - R * 𝔟.exi_111) := by
  have h0 : (0 : M.F).BoundedFiltration R := Mri_100.bounded_filtration_zero.mono R.cast_nonneg
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [glued_residue_error, glued_residue_error, integral_shifted_tail_formula (𝔟.integrable_scale_weight_sub g (2 * R + n) z 0) R]
  · congr 1
    refine intervalIntegral.integral_congr_ae (.of_forall fun a ha => ?_)
    rw [Set.uIoc_of_le (by linarith)] at ha
    have le : a ≤ (2 * R : ℕ) - R := by push_cast; linarith [ha.2]
    rw [𝔟.matrix_weight_add_nat hg hz le, 𝔟.matrix_weight_add_nat hg h0 le, 𝔟.zero_scale_weight_eq_rank_multiple hg ha]
    ring
  · intro a ha
    have le : a ≤ (2 * R + n : ℕ) - R := by push_cast; linarith [n.cast_nonneg (α := ℝ)]
    rw [𝔟.matrix_weight_add_nat hg hz le, 𝔟.matrix_weight_add_nat hg h0 le]
    ring
  · intro a ha
    rw [𝔟.scale_weight_succ hg hz _ ha, 𝔟.scale_weight_succ hg h0 _ ha]

theorem normalized_matrix_weight_lipschitz (z z' : M.F) (q : ℕ) :
    |𝔟.matrix_weight g z q / q - 𝔟.matrix_weight g z' q / q| ≤ √𝔟.exi_111 * dist z z' := by
  rcases q.eq_zero_or_pos with rfl | hq
  · simp only [Nat.cast_zero, div_zero, sub_zero, abs_zero]
    positivity
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h := pairing_sub_profile_bound (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.exists_glued_residue_data g q)) (subspace_complexity_filtration z q) (subspace_complexity_filtration z' q)
  rw [← Real.sqrt_sq (matrix_norm_nonneg _), Mri_100.sq_eq_val, Fin_101.val_eq_ratio_multiplier, 𝔟.rank_glued_eq_mul hg, dist_filtration_eq_sqrt_mul_1,
    Real.sqrt_mul hq'.le, mul_mul_mul_comm, Real.mul_self_sqrt hq'.le] at h
  rw [← sub_div, abs_div, abs_of_pos hq', div_le_iff₀' hq', matrix_weight, matrix_weight, sub_sub_sub_cancel_right, matrix_family_pairing_comm,
    matrix_family_pairing_comm (subspace_complexity_filtration z' q)]
  exact h

theorem scale_weight_centered_bound {z : M.F} {R : ℕ} (hz : z.BoundedFiltration R) : Tendsto (fun q : ℕ => 𝔟.matrix_weight g z q / q)
    atTop (𝓝 (∫ a in (R - 1 : ℝ)..R, (𝔟.matrix_scale_weight g (2 * R) z a - R * 𝔟.exi_111))) :=
  eventually_affine_ratio_tends_to_slope fun _ hq => 𝔟.centered_scale_weight_formula hg hz hq

theorem tendsto_normalized_depth_weight (z : M.F) : Tendsto (fun q : ℕ => 𝔟.matrix_weight g z q / q) atTop (𝓝 (𝔟.estimate_of_single_depth_weight g z)) := by
  refine tendsto_nhds_limUnder (uniform_approximation_implies_convergence fun ε hε => ?_)
  have lim := (Mri_100.tendsto_dist_approx_zero z).const_mul √𝔟.exi_111
  rw [mul_zero] at lim
  obtain ⟨n, hn⟩ := (lim.eventually_lt_const hε).exists
  exact ⟨_, _, 𝔟.scale_weight_centered_bound hg (R := n) (Mri_100.bounded_filtration_truncate z n),
    fun q => (𝔟.normalized_matrix_weight_lipschitz hg _ _ q).trans hn.le⟩

theorem matrix_scale_weight_bound {z : M.F} {R : ℕ} (hz : z.BoundedFiltration R) :
    𝔟.estimate_of_single_depth_weight g z = ∫ a in (R - 1 : ℝ)..R, (𝔟.matrix_scale_weight g (2 * R) z a - R * 𝔟.exi_111) :=
  tendsto_nhds_unique (𝔟.tendsto_normalized_depth_weight hg z) (𝔟.scale_weight_centered_bound hg hz)

theorem abs_weight_sub_le_dist (z z' : M.F) : |𝔟.estimate_of_single_depth_weight g z - 𝔟.estimate_of_single_depth_weight g z'| ≤ √𝔟.exi_111 * dist z z' :=
  le_of_tendsto' ((𝔟.tendsto_normalized_depth_weight hg z).sub (𝔟.tendsto_normalized_depth_weight hg z')).abs (𝔟.normalized_matrix_weight_lipschitz hg z z')

end SaturatedSiegelFamilyData
end weighted_atlas_transform
end Ari_102

module

public import P.ExistsUniformTraceBound_M39365
public import P.WeightedIrreducibilityBounds_M30832
public import P.SubmoduleLeOfPrimeScale_M81604
import P.InterpolantZero_M45267
import P.ExistsUniformWeightPowerBound_M00188

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101
open MetricCone Ari_102.PrimeLocalAnalysis Ari_102.weighted_atlas_transform
variable {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)} {N : Sig_100 M} {y : M.F}

def level_point_action (N : Sig_100 M) (y : M.F) (s : OnePoint (padic_matrix_set_transform p)) : M.F := finite_point_modification p (projective_residue_finset p) (theta_triple_profile N.up y N.exi_145) s

variable (measure_singleton_zero : ∀ a, N.up.exists_computable_theta_level {a} = 0) (fix : level_point_action N y (1 : padic_matrix_set_transform p) = y)
include measure_singleton_zero fix

theorem submodule_le_of_prime_scale (j i : ℕ) :
    MatrixNormScaling (N.fif_100 fun a => integer_indexed_coefficients (padic_matrix_set_transform p) (-1) (-1) i (dis_103 p j a)) y y (i / (p : ℝ) ^ j) := fun β => by
  obtain ⟨G, -, fn, ge, lt⟩ := N.exi_147 (Fact.out : p.Prime).ne_zero j
  have compl := fun a => Fin_101.is_compl_step_neg N.adj_100 (measure_singleton_zero a)
  have lt_one_of_mul_lt_1 : ∀ l : ℤ, G.weight_lt_of_boundary_bound l = N.exi_145.step (-(l / (p : ℝ) ^ j)) := fun l => by
    refine Fin_101.eq_of_le_of_rank_ge ((lt l).trans_le (iSup₂_le fun b hb => N.exi_145.anti (le_of_lt hb))) ?_
    linarith [Fin_101.add_of_is_compl (compl (l / (p : ℝ) ^ j)), Fin_101.add_of_is_compl (ge l ▸ G.is_compl_step_of_mass_zero l)]
  let S : MatrixSubmodules_1.LocalMatrixApproximation M := ⟨N.up, N.exi_145, y, G, 1 / p ^ j, compl, fun l => by rw [ge, mul_one_div],
    fun l => by rw [lt_one_of_mul_lt_1, mul_one_div]⟩
  have fixed : ∀ e, S.FunctionFieldFrameBounds (1, 1) ((p : ℝ≥0) ^ e) := fun e T => by
    have h := PolynomialCongruences.modified_theta_profile_dist_bound T.x₀ T.x₁ T.x' ((p : ℝ≥0) ^ e • N.up) ((p : ℝ≥0) ^ e • y) ((p : ℝ≥0) ^ e • N.exi_145)
      (1 : padic_matrix_set_transform p)
    rwa [PolynomialCongruences.modified_theta_profile_eq_affine_value, PolynomialCongruences.theta_profile_prime_power_scaling, one_pow, show finite_point_modification p _ _ _ = y from fix] at h
  rw [← fn, ← mul_one_div]
  exact S.submodule_le_of_prime_scale p rfl measure_singleton_zero (v := (1, 1)) (by simp) fixed i β

private theorem torsion_action_estimate (D : ℕ) {t : (padic_matrix_set_transform p)ˣ} (ht : t ≠ 1) :
    SquareCornerBounds ((p : ℝ≥0) ^ D • level_point_action N y ((t : padic_matrix_set_transform p) ^ p ^ D : padic_matrix_set_transform p)) (unit_action_hom (N.tor p D t)⁻¹ • (p : ℝ≥0) ^ D • y) 2 := by
  have hp := (Fact.out : p.Prime).ne_zero
  obtain ⟨G, -, fn, ge, lt⟩ := N.exi_147 hp D
  have hΛ : (p : ℝ≥0) ^ D ≠ 0 := by positivity
  have pos : (0 : ℝ) < p ^ D := by positivity
  have step : ∀ (z : M.F) a, ((p : ℝ≥0) ^ D • z).step a = z.step (a / p ^ D) := fun z a => by
    rw [Mri_100.smul_step_bounds hΛ, NNReal.coe_pow, NNReal.coe_natCast]
  have anti : ∀ (z : M.F) {a a' : ℝ}, a ≤ a' → z.step (a' / p ^ D) ≤ z.step (a / p ^ D) := fun z _ _ h =>
    z.anti (div_le_div_of_nonneg_right h pos.le)
  have ceil : ∀ a : ℝ, (⌈a - 1⌉ : ℝ) ≤ a := fun a => by
    linarith [Int.ceil_lt_add_one (a - 1)]
  set b : M.F := ((p : ℝ≥0) ^ D • y).modular_transition 1 0 one_pos
  have h_loc_6235 : ∀ a, b.step a = y.step (⌈a⌉ / p ^ D) := fun a => by simp [b, step]
  have low : ∀ n, MatrixSubmodules_1.compatible_subobject_action (fun l : ℤ => b.step l) n (G.fif_100 (integer_indexed_coefficients (padic_matrix_set_transform p) (-1) (-1) n)) := fun n l => by
    simp only [h_loc_6235, Int.ceil_intCast, fn]
    rw [Int.cast_sub, Int.cast_natCast, sub_div]
    exact submodule_le_of_prime_scale measure_singleton_zero fix D n _
  have fib : finite_point_modification p (projective_residue_finset p) (theta_triple_profile (PolynomialCongruences.arithmetic_function_family_of_intertwining G) b (PolynomialCongruences.polynomial_model_element G)) (t : padic_matrix_set_transform p) = exists_generic_factorization (N.tor p D t)⁻¹ b :=
    PolynomialCongruences.finite_modification_of_step_bounds G (fun a => by rw [h_loc_6235, h_loc_6235, Int.ceil_intCast]) low t.ne_zero
      (fun h => ht (Units.ext h)) (by rw [← map_inv, N.tor_fst, fn, Units.val_inv_eq_inv_val])
  rw [level_point_action, ← PolynomialCongruences.theta_profile_prime_power_scaling]
  refine ⟨fun a => ?_, fun a => ?_⟩
  · refine (PolynomialCongruences.projective_residue_modification (a' := PolynomialCongruences.arithmetic_function_family_of_intertwining G) (b' := b) (c' := PolynomialCongruences.polynomial_model_element G) (α := 1) (β := 1) (γ := 0)
      (fun r => ?_) (fun r => ?_) (fun r => ?_) _ a).trans ?_
    · rw [step, PolynomialCongruences.transport_step_eq_ceil, ge]
      exact anti _ (ceil r)
    · rw [step, h_loc_6235]
      exact anti _ (ceil r)
    · rw [step, PolynomialCongruences.model_step_eq_reflected_ceil, lt, sub_zero]
      refine le_iSup₂_of_le (r / p ^ D) ?_ le_rfl
      rw [← neg_div, gt_iff_lt, div_lt_div_iff_of_pos_right pos]
      push_cast
      linarith [Int.ceil_lt_add_one r]
    · rw [fib, step_transform, scalar_action_transforms_filtration_steps, h_loc_6235, step]
      exact int_102.Sub.transform_submodule_mono _ (anti _ (le_trans (by linarith) (Int.le_ceil _)))
  · refine le_trans ?_ ((PolynomialCongruences.projective_residue_modification (a := PolynomialCongruences.arithmetic_function_family_of_intertwining G) (b := b) (c := PolynomialCongruences.polynomial_model_element G) (α := 0) (β := 0) (γ := 1)
      (fun r => ?_) (fun r => ?_) (fun r => ?_) _ (a - 1)).trans (Mri_100.anti _ (by linarith)))
    · rw [fib, step_transform, scalar_action_transforms_filtration_steps, h_loc_6235, step]
      exact int_102.Sub.transform_submodule_mono _ (anti _ (ceil a))
    · rw [step, PolynomialCongruences.transport_step_eq_ceil, ge, sub_zero]
      exact anti _ (Int.le_ceil r)
    · rw [step, h_loc_6235, sub_zero]
      exact anti _ (Int.le_ceil r)
    · rw [step, PolynomialCongruences.model_step_eq_reflected_ceil, lt]
      refine iSup₂_le fun c hc => N.exi_145.anti (le_trans ?_ (le_of_lt hc))
      rw [← neg_div, div_le_div_iff_of_pos_right pos]
      push_cast
      linarith [Int.le_ceil r]

theorem torus_translate_measure_bound (D : ℕ) (t : (padic_matrix_set_transform p)ˣ) :
    SquareCornerBounds (level_point_action N y ((t : padic_matrix_set_transform p) ^ p ^ D : padic_matrix_set_transform p)) (unit_action_hom (N.tor p D t)⁻¹ • y) (3 / (p : ℝ) ^ D) := by
  have hp := (Fact.out : p.Prime).pos
  rcases eq_or_ne t 1 with rfl | ht
  · rw [map_one, inv_one, map_one, one_smul, Units.val_one, one_pow, fix]
    exact SquareCornerBounds.exists_root_reflection_matrix y (by positivity)
  have hΛ : (p : ℝ≥0) ^ D ≠ 0 := by positivity
  have pos : (0 : ℝ) < p ^ D := by positivity
  have up : ∀ a : ℝ, a * p ^ D / ((p : ℝ≥0) ^ D : ℝ≥0) = a := fun a => by push_cast; field_simp
  have down : ∀ a : ℝ, a - 3 / (p : ℝ) ^ D ≤ (a * p ^ D - 2) / ((p : ℝ≥0) ^ D : ℝ≥0) := fun a => by
    rw [sub_div, up]
    push_cast
    gcongr
    norm_num
  obtain ⟨h₁, h₂⟩ := torsion_action_estimate measure_singleton_zero fix D ht
  refine ⟨fun a => ?_, fun a => ?_⟩
  · have := h₁ (a * p ^ D)
    rw [scalar_action_transforms_filtration_steps, Mri_100.smul_step_bounds hΛ, Mri_100.smul_step_bounds hΛ, up] at this
    exact this.trans (int_102.Sub.transform_submodule_mono _ (y.anti (down a)))
  · have := h₂ (a * p ^ D)
    rw [scalar_action_transforms_filtration_steps, Mri_100.smul_step_bounds hΛ, Mri_100.smul_step_bounds hΛ, up] at this
    exact this.trans (Mri_100.anti _ (down a))

end Ari_102.Pri_101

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
    MatrixNormScaling (N.fif_100 fun a => integer_indexed_coefficients (padic_matrix_set_transform p) (-1) (-1) i (dis_103 p j a)) y y (i / (p : ℝ) ^ j) := by
  obtain ⟨G, -, pairing_neg_left, has_independent_restrictions, hlt⟩ := N.exi_147 (Fact.out : p.Prime).ne_zero j
  let S : MatrixSubmodules_1.LocalMatrixApproximation M := ⟨N.up, N.exi_145, y, G, 1 / (p : ℝ) ^ j,
    fun a => Fin_101.is_compl_step_neg N.adj_100 (measure_singleton_zero a), fun i => by rw [has_independent_restrictions i, mul_one_div], fun i => by
      rw [hlt i, mul_one_div]
      have c : IsCompl (N.up.step (i / (p : ℝ) ^ j)) (⨆ b > -(i / (p : ℝ) ^ j), N.exi_145.step b) :=
        N.adj_100.is_compl_step_of_compatible _
      refine Fin_101.eq_of_le_of_rank_ge (iSup₂_le fun b hb => N.exi_145.anti hb.le) ?_
      linarith [Fin_101.add_of_is_compl c,
        Fin_101.add_of_is_compl (Fin_101.is_compl_step_neg N.adj_100 (measure_singleton_zero (i / (p : ℝ) ^ j)))]⟩
  rw [level_point_action] at fix
  intro β
  have h : (y.step β).transform_submodule (G.fif_100 (integer_indexed_coefficients (padic_matrix_set_transform p) (-1) (-1) i)) ≤
      y.step (β - i * (1 / (p : ℝ) ^ j)) :=
    S.submodule_le_of_prime_scale p rfl measure_singleton_zero (v := (1, 1)) (by simp) (fun e T => by
      have := PolynomialCongruences.modified_theta_profile_dist_bound T.x₀ T.x₁ T.x' ((p : ℝ≥0) ^ e • N.up) ((p : ℝ≥0) ^ e • y)
        ((p : ℝ≥0) ^ e • N.exi_145) (1 : padic_matrix_set_transform p)
      rwa [PolynomialCongruences.theta_profile_prime_power_scaling, one_pow, fix, PolynomialCongruences.modified_theta_profile_eq_affine_value T] at this) i β
  rwa [pairing_neg_left, mul_one_div] at h
private theorem torsion_action_estimate (D : ℕ) {t : (padic_matrix_set_transform p)ˣ} (ht : t ≠ 1) :
    SquareCornerBounds ((p : ℝ≥0) ^ D • level_point_action N y ((t : padic_matrix_set_transform p) ^ p ^ D : padic_matrix_set_transform p))
      (unit_action_hom (N.tor p D t)⁻¹ • (p : ℝ≥0) ^ D • y) 2 := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h_loc_11639 : (p : ℝ≥0) ^ D ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp)
  have h_loc_12227 : (((p : ℝ≥0) ^ D : ℝ≥0) : ℝ) = (p : ℝ) ^ D := by push_cast; rfl
  obtain ⟨G, -, pairing_neg_left, has_independent_restrictions, hlt⟩ := N.exi_147 hp D
  obtain ⟨b, hb⟩ : ∃ b : M.F, ∀ a, b.step a = ((p : ℝ≥0) ^ D • y).step ⌈a⌉ :=
    ⟨((p : ℝ≥0) ^ D • y).modular_transition 1 0 one_pos, fun a => by simp⟩
  have fib := PolynomialCongruences.finite_modification_of_step_bounds G (b := b) (fun a => by rw [hb, hb, Int.ceil_intCast])
    (fun n l => by
      simp only [pairing_neg_left, hb, Int.ceil_intCast, Mri_100.smul_step_bounds h_loc_11639, h_loc_12227]
      exact (submodule_le_of_prime_scale measure_singleton_zero fix D n _).trans_eq (congrArg _ (by push_cast; ring)))
    t.ne_zero (mt Units.val_eq_one.1 ht) (u := (N.tor p D t)⁻¹)
    (by rw [← map_inv, Sig_100.tor_fst, pairing_neg_left]; simp)
  rw [level_point_action, ← PolynomialCongruences.theta_profile_prime_power_scaling]
  refine ⟨fun r => ?_, fun r => ?_⟩ <;> rw [scalar_action_transforms_filtration_steps]
  · refine (PolynomialCongruences.projective_residue_modification (a' := PolynomialCongruences.arithmetic_function_family_of_intertwining G) (b' := b) (c' := PolynomialCongruences.polynomial_model_element G)
      (α := 1) (β := 1) (γ := 0) (fun r => ?_) (fun r => ?_) (fun r => ?_) _ r).trans ?_
    · rw [Mri_100.smul_step_bounds h_loc_11639, PolynomialCongruences.transport_step_eq_ceil, has_independent_restrictions, h_loc_12227]
      exact N.up.anti (by gcongr; linarith [Int.ceil_lt_add_one (r - 1)])
    · rw [hb]
      exact Mri_100.anti _ (by linarith [Int.ceil_lt_add_one (r - 1)])
    · rw [Mri_100.smul_step_bounds h_loc_11639, PolynomialCongruences.model_step_eq_reflected_ceil, hlt, sub_zero, h_loc_12227]
      exact le_iSup₂_of_le (r / (p : ℝ) ^ D)
        (by rw [← neg_div]; gcongr; push_cast; linarith [Int.ceil_lt_add_one r]) le_rfl
    · rw [fib, step_transform, hb]
      exact int_102.Sub.transform_submodule_mono _ (Mri_100.anti _ (by linarith [Int.le_ceil (r - (1 + 1 + 0))]))
  · refine le_trans ?_ ((PolynomialCongruences.projective_residue_modification (a := PolynomialCongruences.arithmetic_function_family_of_intertwining G) (b := b)
      (c := PolynomialCongruences.polynomial_model_element G) (α := 0) (β := 0) (γ := 1) (fun r => ?_) (fun r => ?_) (fun r => ?_)
      _ (r - 1)).trans (Mri_100.anti _ (by linarith)))
    · rw [fib, step_transform, hb]
      exact int_102.Sub.transform_submodule_mono _ (Mri_100.anti _ (by linarith [Int.ceil_lt_add_one (r - 1)]))
    · rw [Mri_100.smul_step_bounds h_loc_11639, PolynomialCongruences.transport_step_eq_ceil, has_independent_restrictions, h_loc_12227, sub_zero]
      exact N.up.anti (by gcongr; exact Int.le_ceil r)
    · rw [hb, sub_zero]
      exact Mri_100.anti _ (Int.le_ceil r)
    · rw [Mri_100.smul_step_bounds h_loc_11639, PolynomialCongruences.model_step_eq_reflected_ceil, hlt, h_loc_12227]
      exact iSup₂_le fun c hc => N.exi_145.anti
        (le_trans (by rw [← neg_div]; gcongr; push_cast; linarith [Int.le_ceil r]) hc.le)
theorem torus_translate_measure_bound (D : ℕ) (t : (padic_matrix_set_transform p)ˣ) :
    SquareCornerBounds (level_point_action N y ((t : padic_matrix_set_transform p) ^ p ^ D : padic_matrix_set_transform p)) (unit_action_hom (N.tor p D t)⁻¹ • y) (3 / (p : ℝ) ^ D) := by
  have hp : (p : ℝ) ^ D ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rcases eq_or_ne t 1 with rfl | ht
  · simp only [Units.val_one, one_pow, map_one, inv_one, one_smul, fix]
    exact SquareCornerBounds.exists_root_reflection_matrix y (by positivity)
  have h_loc_11639 : (p : ℝ≥0) ^ D ≠ 0 := by exact_mod_cast hp
  have h := torsion_action_estimate measure_singleton_zero fix D ht
  refine SquareCornerBounds.mono (c := 2 / (p : ℝ) ^ D) ⟨fun a => ?_, fun a => ?_⟩ (by gcongr; norm_num)
  on_goal 1 => have := h.1 (a * p ^ D)
  on_goal 2 => have := h.2 (a * p ^ D)
  all_goals simpa only [scalar_action_transforms_filtration_steps, Mri_100.smul_step_bounds h_loc_11639, NNReal.coe_pow, NNReal.coe_natCast, sub_div,
    mul_div_cancel_right₀ _ hp] using this
end Ari_102.Pri_101

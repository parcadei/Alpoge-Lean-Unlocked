import P.AdmissibleHeightParameters_M54509
import P.SmulStepBounds_M47387
import P.ValMono_M81603
import P.ContinuousAtMatrixScale_M47454
import P.IsAlgebraicOfMemAdjoin_M49428

open MeasureTheory
open scoped NNReal

noncomputable section

namespace w_arith.E.ArithmeticHypotheses
open Ari_102

private theorem gaussian_step_scale {L : Type*} [CompleteValuedLattice L] {y : Mri_100 L} {d t : ℝ} (pos : 0 < t)
    (law : y.exists_computable_theta_level = ProbabilityTheory.gaussianReal 0 (d ^ 2).toNNReal) (c : ℝ) :
    val (y.step (c * t)) = matrix_scale_bound (d / t) c := by
  have scale := ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) d
  rw [mul_zero, mul_one, ← Real.toNNReal_of_nonneg (sq_nonneg d)] at scale
  rw [← Mri_100.measure_ici_eq_step, law, ← scale, map_measureReal_apply (by fun_prop) measurableSet_Ici,
      matrix_scale_bound]
  congr 1
  ext a
  simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, div_mul_eq_mul_div, le_div_iff₀ pos]

open Ari_102.Con_101

theorem residue_transform_weighted : weighted_residue_transform := by
  intro L _ y v _ law c
  have hsq : ((Real.sqrt (v : ℝ)) ^ 2).toNNReal = v := by
    rw [Real.sq_sqrt (NNReal.coe_nonneg v), Real.toNNReal_coe]
  have h := gaussian_step_scale (y := y) (d := Real.sqrt v) (t := 1) one_pos
    (by rw [hsq]; exact law) c
  rwa [mul_one, div_one] at h

theorem prime_norm_bezout : controlled_product_condition := by
  intro hT hV L _ x w v e r b wed_100 hr law hd
  have intermediate_field_valuation_condition_holds_3 : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast wed_100)
  have com_102 := hV L w v wed_100 law
  have e1 : Real.sqrt (2 * Real.pi * v) = Real.sqrt v * Real.sqrt (2 * Real.pi) := by
    rw [mul_comm (2 * Real.pi), Real.sqrt_mul (NNReal.coe_nonneg v)]
  have field_tower_derivation_property_of_uniformity : ∀ a : ℝ, rel (w.step (a - r)) (w.step a) ≤ r / Real.sqrt (2 * Real.pi * v) := by
    intro a
    have le : w.step a ≤ w.step (a - r) := w.anti (by linarith)
    rw [rel, inf_eq_right.2 le, com_102, com_102, e1]
    have h := hT (Real.sqrt v) (a - r) a intermediate_field_valuation_condition_holds_3
    rw [show a - r - a = -r by ring, abs_neg, abs_of_pos hr] at h
    exact (le_abs_self _).trans h
  have trace_chebyshev_inequality : ∀ (p q : Mri_100 L) (a : ℝ), dist p q ≤ e → rel (p.step a) (q.step (a - r)) ≤
      (e / r) ^ 2 := by
    intro p q a h
    have c := Mri_100.rel_map_le_of_subgroup_bound p q a hr
    have h0 : 0 ≤ dist p q := dist_nonneg
    have h2 : dist p q ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ h0 h 2
    rw [div_pow, le_div_iff₀ (by positivity)]
    linarith
  have h1 : rel (x.step b) (w.step b) ≤ (e / r) ^ 2 + r / Real.sqrt (2 * Real.pi * v) :=
    (rel_triangle_1 _ (w.step (b - r)) _).trans (add_le_add (trace_chebyshev_inequality x w b hd) (field_tower_derivation_property_of_uniformity b))
  have h2 : rel (w.step b) (x.step b) ≤ (e / r) ^ 2 + r / Real.sqrt (2 * Real.pi * v) := by
    have t := rel_triangle_1 (w.step b) (w.step (b + r)) (x.step b)
    have c2 := trace_chebyshev_inequality w x (b + r) (by rwa [dist_comm])
    have g2 := field_tower_derivation_property_of_uniformity (b + r)
    rw [add_sub_cancel_right] at c2 g2
    linarith
  rw [derivation_correction_formula, mul_div_assoc]
  linarith

end w_arith.E.ArithmeticHypotheses

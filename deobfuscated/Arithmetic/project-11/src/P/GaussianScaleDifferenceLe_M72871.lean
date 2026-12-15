import P.LocalPairWeight_M99433
import P.ValMono_M81603
import P.ContinuousAtMatrixScale_M47454
import P.IsAlgebraicOfMemAdjoin_M49428

open scoped NNReal

noncomputable section

namespace ExplicitBounds_1.PrimeIndexedFamilies
open Ari_102 Con_101

open MeasureTheory ProbabilityTheory Set

private theorem gaussian_measure_ico_le (a a' : ℝ) :
    gaussianReal 0 1 (Ico a a') ≤ ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * (a' - a)) := by
  rw [gaussianReal_apply 0 one_ne_zero]
  calc ∫⁻ x in Ico a a', gaussianPDF 0 1 x
      ≤ ∫⁻ _ in Ico a a', ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ := by
        refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
        simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
        refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
        rw [neg_div]
        exact neg_nonpos.2 (by positivity)
    _ = ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * (a' - a)) := by
        rw [setLIntegral_const, Real.volume_Ico, ← ENNReal.ofReal_mul (by positivity)]

private theorem gaussian_scale_difference_le {d b b' : ℝ} (hd : 0 < d) (h : b ≤ b') :
    |matrix_scale_bound d b - matrix_scale_bound d b'| ≤ (b' - b) / (d * Real.sqrt (2 * Real.pi)) := by
  have h_loc_4613 : ∀ c : ℝ, {z : ℝ | c ≤ d * z} = Ici (c / d) := fun c => by
    ext z
    simp only [mem_ofPred_eq, mem_Ici, div_le_iff₀ hd, mul_comm z d]
  have noe_100 : b / d ≤ b' / d := div_le_div_of_nonneg_right h hd.le
  have split : gaussianReal 0 1 (Ici (b / d)) =
      gaussianReal 0 1 (Ico (b / d) (b' / d)) + gaussianReal 0 1 (Ici (b' / d)) := by
    rw [← Ico_union_Ici_eq_Ici noe_100]
    exact measure_union (disjoint_left.2 fun z h1 h2 => (not_le.2 h1.2) h2) measurableSet_Ici
  have e : matrix_scale_bound d b - matrix_scale_bound d b' = (gaussianReal 0 1 (Ico (b / d) (b' / d))).toReal := by
    simp only [matrix_scale_bound, h_loc_4613, measureReal_def, split]
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    ring
  have hnn : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (b' / d - b / d) :=
    mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (sub_nonneg.2 noe_100)
  rw [e, abs_of_nonneg ENNReal.toReal_nonneg]
  refine (ENNReal.toReal_le_of_le_ofReal hnn (gaussian_measure_ico_le _ _)).trans (le_of_eq ?_)
  field_simp

theorem integral_measure_bound : prime_family_condition_8 := by
  intro d b b' hd
  rcases le_total b b' with h | h
  · rw [abs_sub_comm b b', abs_of_nonneg (sub_nonneg.2 h)]
    exact gaussian_scale_difference_le hd h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    exact gaussian_scale_difference_le hd h

theorem real_integral_estimate : prime_support_bound_1 := by
  intro L _ y v _ law c
  have scale : (gaussianReal 0 1).map (Real.sqrt v * ·) = gaussianReal 0 v := by
    convert gaussianReal_map_const_mul (μ := 0) (v := 1) (Real.sqrt v) using 2
    · simp
    · ext
      simp
  rw [← Mri_100.measure_ici_eq_step, law, ← scale, map_measureReal_apply (by fun_prop) measurableSet_Ici,
    matrix_scale_bound]
  rfl

theorem measure_integral_comparison : prime_weight_condition_3 := by
  intro L _ x w v e r b wed_100 hr law hd
  have intermediate_field_valuation_condition_holds_3 : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast wed_100)
  have com_102 := real_integral_estimate L w v wed_100 law
  have e1 : Real.sqrt (2 * Real.pi * v) = Real.sqrt v * Real.sqrt (2 * Real.pi) := by
    rw [mul_comm (2 * Real.pi), Real.sqrt_mul v.coe_nonneg]
  have field_tower_derivation_property_of_uniformity : ∀ a : ℝ, rel (w.step (a - r)) (w.step a) ≤ r / Real.sqrt (2 * Real.pi * v) := by
    intro a
    rw [rel, inf_eq_right.2 (w.anti (by linarith)), com_102, com_102, e1]
    have h := integral_measure_bound (Real.sqrt v) (a - r) a intermediate_field_valuation_condition_holds_3
    rw [show a - r - a = -r by ring, abs_neg, abs_of_pos hr] at h
    exact (le_abs_self _).trans h
  have trace_chebyshev_inequality : ∀ (p q : Mri_100 L) (a : ℝ), dist p q ≤ e →
      rel (p.step a) (q.step (a - r)) ≤ (e / r) ^ 2 := by
    intro p q a h
    have c := Mri_100.rel_map_le_of_subgroup_bound p q a hr
    have h2 : dist p q ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ dist_nonneg h 2
    rw [div_pow, le_div_iff₀ (by positivity)]
    linarith
  have h1 := (rel_triangle_1 _ (w.step (b - r)) _).trans (add_le_add (trace_chebyshev_inequality x w b hd) (field_tower_derivation_property_of_uniformity b))
  have t := rel_triangle_1 (w.step b) (w.step (b + r)) (x.step b)
  have c2 := trace_chebyshev_inequality w x (b + r) (by rwa [dist_comm])
  have g2 := field_tower_derivation_property_of_uniformity (b + r)
  rw [add_sub_cancel_right] at c2 g2
  rw [derivation_correction_formula, mul_div_assoc]
  linarith

theorem prime_integral_estimate : prime_counting_condition_3 :=
  fun A P y w v e r b wed_100 hr law hd =>
    measure_integral_comparison _ (A.map_105 P y) w v e r b wed_100 hr law hd

end ExplicitBounds_1.PrimeIndexedFamilies

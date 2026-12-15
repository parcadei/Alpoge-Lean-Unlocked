import P.AdmissibleHeightParameters_M54509

open MeasureTheory ProbabilityTheory Set

noncomputable section

namespace w_arith.E.ArithmeticHypotheses

private theorem gaussian_measure_ico_le (a a' : ℝ) :
    gaussianReal 0 1 (Ico a a') ≤ ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * (a' - a)) := by
  rw [gaussianReal_apply 0 one_ne_zero]
  calc ∫⁻ x in Ico a a', gaussianPDF 0 1 x
      ≤ ∫⁻ _ in Ico a a', ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ := by
        refine lintegral_mono fun x => ?_
        simp only [gaussianPDF]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
        refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
        rw [neg_div]
        exact neg_nonpos.2 (by positivity)
    _ = ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * (a' - a)) := by
        rw [setLIntegral_const, Real.volume_Ico, ← ENNReal.ofReal_mul (by positivity)]

private theorem gaussian_scale_difference_le (d b b' : ℝ) (hd : 0 < d) (h : b ≤ b') :
    |Ari_102.matrix_scale_bound d b - Ari_102.matrix_scale_bound d b'| ≤ (b' - b) / (d * Real.sqrt (2 * Real.pi)) := by
  have h_loc_4613 : ∀ c : ℝ, {z : ℝ | c ≤ d * z} = Ici (c / d) := fun c => by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_Ici, div_le_iff₀ hd, mul_comm z d]
  have noe_100 : b / d ≤ b' / d := div_le_div_of_nonneg_right h hd.le
  have split : gaussianReal 0 1 (Ici (b / d)) =
      gaussianReal 0 1 (Ico (b / d) (b' / d)) + gaussianReal 0 1 (Ici (b' / d)) := by
    rw [← Set.Ico_union_Ici_eq_Ici noe_100]
    exact measure_union (Set.disjoint_left.2 fun z h1 h2 => (not_le.2 h1.2) h2) measurableSet_Ici
  have e : Ari_102.matrix_scale_bound d b - Ari_102.matrix_scale_bound d b' =
      (gaussianReal 0 1 (Ico (b / d) (b' / d))).toReal := by
    simp only [Ari_102.matrix_scale_bound, h_loc_4613, measureReal_def, split]
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    ring
  have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hnn : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (b' / d - b / d) :=
    mul_nonneg (inv_nonneg.2 hs.le) (sub_nonneg.2 noe_100)
  rw [e, abs_of_nonneg ENNReal.toReal_nonneg]
  refine (ENNReal.toReal_le_of_le_ofReal hnn (gaussian_measure_ico_le _ _)).trans (le_of_eq ?_)
  field_simp

theorem proof_of_number_field_prime_condition : number_field_prime_condition := by
  intro d b b' hd
  rcases le_total b b' with h | h
  · rw [abs_sub_comm b b', abs_of_nonneg (sub_nonneg.2 h)]
    exact gaussian_scale_difference_le d b b' hd h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    exact gaussian_scale_difference_le d b' b hd h

end w_arith.E.ArithmeticHypotheses

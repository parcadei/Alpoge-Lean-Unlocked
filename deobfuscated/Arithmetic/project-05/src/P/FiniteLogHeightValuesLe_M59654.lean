module
public import P.BinaryMapMatrixReduction_M87487

@[expose] public section

noncomputable section

namespace w_arith.uniform_boundedness_of_preperiodic_points

open NumberField Height Module

namespace finite_bounded_sizes

variable {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι]

theorem exists_normalized_laurent_coordinates (v : ι → F) :
    ∃ w : ι → F, logHeight w = logHeight v ∧ ∀ q, logHeight₁ (w q) ≤ logHeight v := by
  by_cases wed_100 : v = 0
  · subst wed_100
    refine ⟨0, rfl, fun q => ?_⟩
    simp [logHeight_zero]
  · obtain ⟨p, hp⟩ := Function.ne_iff.mp wed_100
    refine ⟨(v p)⁻¹ • v, logHeight_smul_eq_logHeight v (inv_ne_zero hp), fun q => ?_⟩
    have hcomp : ![v q, v p] = v ∘ ![q, p] := by
      funext i
      fin_cases i <;> rfl
    calc logHeight₁ (((v p)⁻¹ • v) q) = logHeight₁ (v q / v p) := by
          simp [div_eq_inv_mul]
      _ = logHeight ![v q, v p] := logHeight₁_div_eq_logHeight _ _
      _ ≤ logHeight v := hcomp ▸ logHeight_comp_le _ v

theorem finite_log_height_values_le (B : ℝ) : {s : ℝ | s ≤ B ∧ ∃ v : ι → F, logHeight v = s}.Finite := by
  refine ((Set.Finite.pi' (t := fun _ : ι => {t : F | logHeight₁ t ≤ B})
    fun _ => finite_setOfPred_logHeight₁_le F B).image logHeight).subset ?_
  rintro s ⟨hs, v, rfl⟩
  obtain ⟨w, hw, hwq⟩ := exists_normalized_laurent_coordinates v
  exact ⟨w, fun q => (hwq q).trans hs, hw⟩

end finite_bounded_sizes

theorem finite_bounded_sizes_holds : finite_bounded_sizes := by
  intro F _ _ δ X
  refine ((finite_bounded_sizes.finite_log_height_values_le (F := F) (ι := Fin 2 × Fin (δ + 1))
    (X - finrank ℚ F)).image (· + (finrank ℚ F : ℝ))).subset ?_
  rintro s ⟨hs, g, rfl⟩
  exact ⟨g.size - finrank ℚ F, ⟨by linarith, _, by unfold HomogeneousBinaryMap.size; ring⟩, by ring⟩

end w_arith.uniform_boundedness_of_preperiodic_points

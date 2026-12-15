module

public import P.CoordinateExtensionVectorEstimate_M66060

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.MatrixMeasure_9.MatrixUnits

theorem is_unit_scalar_step {R : Type*} [CommRing R] (r : ℕ) (s : R) : IsUnit (PrimeMeasureTheory.scalar_step_matrix r s) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular]
  · simp [PrimeMeasureTheory.scalar_step_matrix]
  · intro i l hli
    simp [PrimeMeasureTheory.scalar_step_matrix, Nat.choose_eq_zero_of_lt (show (l : ℕ) < i from hli)]

theorem map_scalar_step_matrix_1 {R : Type*} [CommRing R] (r : ℕ) (v : ℤ) :
    (PrimeMeasureTheory.scalar_step_matrix r v).map (Int.cast : ℤ → R) = PrimeMeasureTheory.scalar_step_matrix r (v : R) := by
  ext i l
  simp [PrimeMeasureTheory.scalar_step_matrix]

theorem power_series_lift_bijective_1 {R : Type*} [CommRing R] [Finite R] (r : ℕ) (s : R) :
    Function.Bijective (PrimeMeasureTheory.exists_unique_power_series_lift (r := r) s) := by
  have hs : Function.Surjective (PrimeMeasureTheory.scalar_step_matrix r s).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.2 (is_unit_scalar_step r s)
  exact ⟨Finite.injective_iff_surjective.2 hs, hs⟩

theorem abs_scalar_step_matrix_le (r : ℕ) {v : ℤ} (wed_100 : 1 ≤ v ∧ v ≤ 3) (i l : Fin (r + 1)) :
    |PrimeMeasureTheory.scalar_step_matrix r v i l| ≤ 4 ^ r := by
  simp only [PrimeMeasureTheory.scalar_step_matrix]
  rw [abs_mul, abs_pow, Nat.abs_cast, abs_of_pos (by omega : (0 : ℤ) < v)]
  have hl : (l : ℕ) ≤ r := Nat.lt_succ_iff.1 l.2
  by_cases intermediate_valuation_condition_holds_2 : (i : ℕ) ≤ l
  · have hsum : (((l : ℕ).choose i : ℕ) : ℤ) * 3 ^ ((l : ℕ) - i) ≤ 4 ^ (l : ℕ) := by
      have h := add_pow (1 : ℤ) 3 (l : ℕ)
      norm_num at h
      rw [h]
      have := Finset.single_le_sum (f := fun m => 3 ^ ((l : ℕ) - m) * (((l : ℕ).choose m : ℕ) : ℤ))
        (s := Finset.range ((l : ℕ) + 1)) (fun m _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le intermediate_valuation_condition_holds_2))
      simpa [mul_comm] using this
    calc (((l : ℕ).choose i : ℕ) : ℤ) * v ^ ((l : ℕ) - i) ≤ (((l : ℕ).choose i : ℕ) : ℤ) * 3 ^ ((l : ℕ) - i) := by
          gcongr
          all_goals omega
      _ ≤ 4 ^ (l : ℕ) := hsum
      _ ≤ 4 ^ r := pow_le_pow_right₀ (by norm_num) hl
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem abs_scalar_step_matrix_le_1 (r : ℕ) {v : ℤ} (wed_100 : 1 ≤ v ∧ v ≤ 3) (i : Fin (r + 1)) :
    ∑ l, ((|PrimeMeasureTheory.scalar_step_matrix r v i l| : ℤ) : ℝ) ≤ (r + 1) * 4 ^ r := by
  calc ∑ l, ((|PrimeMeasureTheory.scalar_step_matrix r v i l| : ℤ) : ℝ) ≤ ∑ _l : Fin (r + 1), (4 : ℝ) ^ r :=
        Finset.sum_le_sum fun l _ => by exact_mod_cast abs_scalar_step_matrix_le r wed_100 i l
    _ = (r + 1) * 4 ^ r := by simp

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.MatrixMeasure_9.MatrixUnits

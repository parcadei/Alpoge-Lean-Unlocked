module
public import P.SumNatAbsCoeffAddLe_M98327
import P.RationalHeightEqLogMax_M47648

@[expose] public section

noncomputable section
namespace Corollaries_1.Integral
open NumberField Height Module Polynomial AbcStatement_1 w_arith.V.EffectiveForm_1 Corollaries_1.DifferentialMatrixModel Corollaries_1.Curves_1

private lemma log_height_int_cast_le {a : ℤ} {H : ℝ} (hH : 1 ≤ H) (ha : |(a : ℝ)| ≤ H) :
    logHeight₁ (a : ℚ) ≤ Real.log H := by
  rw [Rat.logHeight₁_eq_log_max, Rat.num_intCast, Rat.den_intCast]
  refine Real.log_le_log (by positivity) ?_
  push_cast
  rw [Nat.cast_natAbs, Int.cast_abs]
  exact max_le ha hH

theorem sum_log_height_coordinates_le {n H : ℕ} {φ : ℤ[X]} {m x y : ℤ} (hn : 1 ≤ n) (hH : 1 ≤ H)
    (hφ : ∀ i, |φ.coeff i| ≤ H) (hm : m ≠ 0) (hy : y ≠ 0) :
    ∑ j, logHeight₁ (coefficient_vector n φ m j) + ∑ l, logHeight₁ (rational_coordinate_tuple x y l) ≤
      ((n : ℝ) + 1) * Real.log H + Real.log |(m : ℝ)| + Real.log n +
        4 * Real.log (2 * max |(x : ℝ)| |(y : ℝ)|) := by
  have hy1 : (1 : ℝ) ≤ |(y : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hy
  have h_loc_19113 : |(x : ℝ)| ≤ max |(x : ℝ)| |(y : ℝ)| := le_max_left _ _
  have h_mem_436 : |(y : ℝ)| ≤ max |(x : ℝ)| |(y : ℝ)| := le_max_right _ _
  have hM1 : 1 ≤ max |(x : ℝ)| |(y : ℝ)| := hy1.trans h_mem_436
  have h_ne_209 : (1 : ℝ) ≤ 2 * max |(x : ℝ)| |(y : ℝ)| := by linarith
  have hx' := abs_le.mp h_loc_19113
  have hy' := abs_le.mp h_mem_436
  have h_le_4668 : ∑ j, logHeight₁ (coefficient_vector n φ m j) ≤
      ((n : ℝ) + 1) * Real.log H + Real.log |(m : ℝ)| + Real.log n := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    have hc : ∑ i : Fin (n + 1), logHeight₁ (coefficient_vector n φ m (Sum.inl i)) ≤
        ∑ _i : Fin (n + 1), Real.log H := by
      refine Finset.sum_le_sum fun i _ => ?_
      refine log_height_int_cast_le (by exact_mod_cast hH) ?_
      rw [← Int.cast_abs]; exact_mod_cast hφ i
    have hmm : logHeight₁ (coefficient_vector n φ m (Sum.inr 0)) ≤ Real.log |(m : ℝ)| :=
      log_height_int_cast_le (by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm) le_rfl
    have hnn : logHeight₁ (coefficient_vector n φ m (Sum.inr 1)) ≤ Real.log n := by
      have h := log_height_int_cast_le (a := (n : ℤ)) (H := (n : ℝ)) (by exact_mod_cast hn)
        (by rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)])
      simpa [coefficient_vector] using h
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hc
    push_cast at hc
    linarith
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∑ l, logHeight₁ (rational_coordinate_tuple x y l) ≤ 4 * Real.log (2 * max |(x : ℝ)| |(y : ℝ)|) := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_three, Fintype.sum_unique]
    have h0 : logHeight₁ (rational_coordinate_tuple x y (Sum.inl default)) ≤
        Real.log (2 * max |(x : ℝ)| |(y : ℝ)|) :=
      log_height_int_cast_le h_ne_209 (by linarith)
    have h1 : logHeight₁ (rational_coordinate_tuple x y (Sum.inr 0)) ≤ Real.log (2 * max |(x : ℝ)| |(y : ℝ)|) :=
      log_height_int_cast_le h_ne_209 (by linarith)
    have h2 : logHeight₁ (rational_coordinate_tuple x y (Sum.inr 1)) ≤ Real.log (2 * max |(x : ℝ)| |(y : ℝ)|) := by
      have h := log_height_int_cast_le (a := x + 1) h_ne_209
        (by push_cast; exact abs_le.mpr ⟨by linarith, by linarith⟩)
      simpa [rational_coordinate_tuple] using h
    have h3 : logHeight₁ (rational_coordinate_tuple x y (Sum.inr 2)) ≤ Real.log (2 * max |(x : ℝ)| |(y : ℝ)|) := by
      have h := log_height_int_cast_le (a := y + 1) h_ne_209
        (by push_cast; exact abs_le.mpr ⟨by linarith, by linarith⟩)
      simpa [rational_coordinate_tuple] using h
    linarith
  linarith

end Corollaries_1.Integral

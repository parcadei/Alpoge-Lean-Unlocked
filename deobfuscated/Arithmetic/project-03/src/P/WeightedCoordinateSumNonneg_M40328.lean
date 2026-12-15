module
public import P.PadicCoordinateEval_M99718

@[expose] public section

noncomputable section
namespace Corollaries_1.Integral
open NumberField Height Module Polynomial w_arith.V AbcStatement_1 Corollaries_1.Curves_1

variable {F : Type} [Field F] [NumberField F]

theorem weighted_coordinate_sum_nonneg (a b x : F) : 0 ≤ weighted_coordinate_sum a b x := by
  unfold weighted_coordinate_sum
  have : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  exact div_nonneg (logHeight_nonneg _) (by positivity)

theorem weighted_coordinate_sum_scale {u : F} (hu : u ≠ 0) (a b x : F) :
    weighted_coordinate_sum (u ^ 4 * a) (u ^ 6 * b) (u ^ 2 * x) = weighted_coordinate_sum a b x := by
  have h : ![(u ^ 2 * x) ^ 6, (u ^ 4 * a) ^ 3, (u ^ 6 * b) ^ 2] =
      u ^ 12 • ![x ^ 6, a ^ 3, b ^ 2] := by
    ext i; fin_cases i <;> simp <;> ring
  simp only [weighted_coordinate_sum, h, logHeight_smul_eq_logHeight _ (pow_ne_zero 12 hu)]

end Corollaries_1.Integral

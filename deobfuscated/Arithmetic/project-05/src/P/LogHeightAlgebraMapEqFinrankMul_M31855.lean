module
public import P.ProjectiveEndomorphismLowerBound_M77287
public import P.MulHeightAlgebraMapEqPowFinrank_M50812

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 NumberField Height Module

private theorem log_height_algebra_map_eq_finrank_mul_4 (K F : Type) [Field K] [NumberField K] [Field F]
    [NumberField F] [Algebra K F] (z : K) :
    logHeight₁ (algebraMap K F z) = finrank K F * logHeight₁ z := by
  have weierstrass_root_parameters : (fun i => algebraMap K F (![z, 1] i)) = ![algebraMap K F z, 1] := by
    funext i
    fin_cases i <;> simp
  rw [logHeight₁_eq_log_mulHeight₁, logHeight₁_eq_log_mulHeight₁, mulHeight₁_eq_mulHeight,
    mulHeight₁_eq_mulHeight, ← weierstrass_root_parameters, w_arith.Roth_1.Subspace_1.mul_height_algebra_map_eq_pow_finrank_1, Real.log_pow]

theorem number_field_log_height_estimate : number_field_prime_condition_14 := by
  intro K F _ _ _ _ _ z
  have _ : FiniteDimensional K F := Module.Finite.of_restrictScalars_finite ℚ K F
  have hk : (0 : ℝ) < finrank K F := Nat.cast_pos.mpr Module.finrank_pos
  rw [ht, ht, log_height_algebra_map_eq_finrank_mul_4, ← Module.finrank_mul_finrank ℚ K F]
  push_cast
  rw [mul_comm (finrank ℚ K : ℝ)]
  exact mul_div_mul_left _ _ hk.ne'

end Corollaries_1

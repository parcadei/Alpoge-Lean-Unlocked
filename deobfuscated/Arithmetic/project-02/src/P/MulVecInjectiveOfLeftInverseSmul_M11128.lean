import P.HilbertGrowthAndCardBound_M55593

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1
open Ari_102 NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets Matrix

namespace has_prime_above

theorem mul_vec_injective_of_left_inverse_smul {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] {g : Matrix κ ι ℤ}
    {s : Matrix ι κ ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * g = c • 1) : Function.Injective g.mulVec := fun x y h => by
  have := congrArg s.mulVec h
  simp only [mulVec_mulVec, hs, smul_mulVec, one_mulVec] at this
  exact smul_right_injective _ hc this

theorem inv_smul_cast_mul_eq_one {F : Type} [Field F] [CharZero F] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {g : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * g = c • 1) :
    ((c : F)⁻¹ • cast_int_matrix F s) * cast_int_matrix F g = 1 := by
  have hmul : cast_int_matrix F s * cast_int_matrix F g = (c : F) • 1 := by
    calc cast_int_matrix F s * cast_int_matrix F g = cast_int_matrix F (s * g) := (Matrix.map_mul (f := Int.castRingHom F)).symm
      _ = (c : F) • 1 := by
        rw [hs]
        ext i j
        simp only [cast_int_matrix, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> simp
  rw [Matrix.smul_mul, hmul, smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.2 hc), one_smul]

end has_prime_above

theorem has_prime_above_of_splitting (zero : degree_bot_and_top_eq_zero) : has_prime_above := by
  intro A ι κ _ _ _ g s c q S hS hc hs hq
  have h_loc_2541 := A.dg.prime_degree_bounds_map_cast_int_matrix g S hS (has_prime_above.mul_vec_injective_of_left_inverse_smul hc hs)
  have exh_100 := mul_le_mul_of_nonneg_left (has_hilbert_growth.log_linear_size_le hq) (Fin_101.subspace_measure_nonneg_1 S)
  rw [hilbert_growth_and_card_bound, int_102.Sub.map_bot_of_left_inverse (has_prime_above.inv_smul_cast_mul_eq_one hc hs), inf_bot_eq, (zero A).1]
  linarith

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1

module
public import P.IntegralCoordinateLiftRelation_M04957

@[expose] public section

noncomputable section
open scoped BigOperators
namespace com_125.Field.Quantitative_1.AdelicResidues
open Ari_102 PrimeLocalAnalysis com_125.Field

theorem coordinate_lift_add_decomposition {O : Type} [CommRing O] {D : Type} [Fintype D] {add_le_pow_add_succ v' q : ℕ} [NeZero add_le_pow_add_succ] [NeZero v']
    [NeZero q] (hq : q = add_le_pow_add_succ * v') (b : Module.Basis D ℤ O) (x : mem_of_coordinate_extension D q) :
    exists_uniform_adjoint_residual_bound b x = exists_uniform_adjoint_residual_bound b (reduce_coordinates add_le_pow_add_succ x) + (add_le_pow_add_succ : O) * exists_uniform_adjoint_residual_bound b (integral_coordinate_lift_1 add_le_pow_add_succ v' x) := by
  classical
  simp only [exists_uniform_adjoint_residual_bound, reduce_coordinates, integral_coordinate_lift_1, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hlt : (x c).val / add_le_pow_add_succ < v' := by
    have h1 : (x c).val < add_le_pow_add_succ * v' := lt_of_lt_of_eq (ZMod.val_lt (x c)) hq
    rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_neZero add_le_pow_add_succ)]
    exact lt_of_lt_of_eq h1 (mul_comm _ _)
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hn : (((x c).val : ℕ) : O) = (((x c).val % add_le_pow_add_succ : ℕ) : O) + (add_le_pow_add_succ : O) * (((x c).val / add_le_pow_add_succ : ℕ) : O) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]
  simp only [zsmul_eq_mul, Int.cast_natCast]
  rw [hn]
  ring

end com_125.Field.Quantitative_1.AdelicResidues

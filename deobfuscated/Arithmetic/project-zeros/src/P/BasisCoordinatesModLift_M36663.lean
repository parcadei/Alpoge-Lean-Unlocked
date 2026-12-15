module

public import P.UniformizationRowSum_M31066

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticOrbit.ArithmeticResidues_1
open Ari_102 Ari_102.PrimeLocalAnalysis com_125.Field

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

theorem repr_lift_apply (b : Module.Basis D ℤ O) {n : ℕ} (x : mem_of_coordinate_extension D n) (j : D) :
    b.repr (com_125.Field.exists_uniform_adjoint_residual_bound b x) j = ((x j).val : ℤ) := by
  unfold com_125.Field.exists_uniform_adjoint_residual_bound
  rw [map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp

theorem basis_coordinates_mod_lift_1 (b : Module.Basis D ℤ O) {n : ℕ} (a : ℕ) (x : mem_of_coordinate_extension D n) :
    basis_coordinates_mod b a (com_125.Field.exists_uniform_adjoint_residual_bound b x) = fun k => (((x k).val : ℕ) : ZMod a) := by
  funext k
  simp only [basis_coordinates_mod, repr_lift_apply]
  push_cast
  rfl

theorem basis_coordinate_size_le_1 (b : Module.Basis D ℤ O) {s : ℕ} [NeZero s] (x : mem_of_coordinate_extension D s) : basis_coordinate_size b (com_125.Field.exists_uniform_adjoint_residual_bound b x) ≤ s := by
  unfold basis_coordinate_size
  refine Finset.sup_le fun k _ => ?_
  rw [repr_lift_apply, Int.natAbs_natCast]
  exact (ZMod.val_lt (x k)).le

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticOrbit.ArithmeticResidues_1

end

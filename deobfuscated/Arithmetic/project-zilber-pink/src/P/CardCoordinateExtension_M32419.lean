module
public import P.BaseChangeCompatibility_M95510
public import P.ScaledEntropyErrorLeInvPow_M44968

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

namespace FlatUltrafilterModel
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

variable {q : ℕ} (β : L ≃ₐ[ℚ] L)

theorem coordinate_apply (x : mem_of_coordinate_extension w.D q) (j : w.D) : (w.is_transcendence_basis_sum_elim β).repr (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) x) j = ((x j).val : ℤ) := by
  rw [exists_uniform_adjoint_residual_bound, Module.Basis.repr_sum_self]

theorem conjugate_local {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : Loc X) : Loc (w.conjugate_integer_family β X) :=
  hX.comp (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β))

theorem card_coordinate_extension_1 [NeZero q] : Fintype.card (mem_of_coordinate_extension w.D q) = q ^ Fintype.card w.D := by
  rw [Fintype.card_fun, ZMod.card]

theorem adjoint_residual_coordinate_eq [NeZero q] : Function.Injective (fun x : mem_of_coordinate_extension w.D q => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) x) := by
  intro x y hxy
  funext j
  have h := w.coordinate_apply β x j
  rw [show exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) x = exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) y from hxy, w.coordinate_apply β y j] at h
  exact ZMod.val_injective _ (by exact_mod_cast h.symm)

theorem house_basis_sum_le [NeZero q] (x : mem_of_coordinate_extension w.D q) :
    NumberField.house ((exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) x : 𝓞 L) : L) ≤ w.extension_set_of_finset * Fintype.card w.D * q := by
  have hc : 0 ≤ w.extension_set_of_finset := by linarith [w.radial_contraction.hundred]
  have hj : ∀ j, (|(w.is_transcendence_basis_sum_elim β).repr (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) x) j| : ℝ) ≤ q := by
    intro j
    rw [w.coordinate_apply β x j, Int.cast_natCast, Nat.abs_cast]
    exact_mod_cast (ZMod.val_lt (x j)).le
  calc NumberField.house ((exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) x : 𝓞 L) : L)
      ≤ w.extension_set_of_finset * ∑ j, (|(w.is_transcendence_basis_sum_elim β).repr (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) x) j| : ℝ) := (w.radial_contraction.house β _).2
    _ ≤ w.extension_set_of_finset * ∑ _j : w.D, (q : ℝ) := by gcongr with j _; exact hj j
    _ = w.extension_set_of_finset * Fintype.card w.D * q := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem basis_coordinate_size_le_1 [NeZero q] (x : mem_of_coordinate_extension w.D q) : basis_coordinate_size (w.is_transcendence_basis_sum_elim β) (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) x) ≤ q := by
  refine Finset.sup_le fun j _ => ?_
  rw [w.coordinate_apply β x j, Int.natAbs_natCast]
  exact (ZMod.val_lt (x j)).le

end FlatUltrafilterModel

end com_125.Field.Quantitative_1

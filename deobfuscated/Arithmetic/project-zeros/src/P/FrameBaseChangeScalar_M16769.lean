module
public import P.ScalarSubobjectTransform_M21319

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace com_125.Field
open Ari_102

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed_1) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

omit [Fintype D] [Fintype κ] in
theorem frame_base_change_scalar [DecidableEq D] (q : ℤ) :
    derivation_frame_base_change ω ((q : O) • (1 : Matrix κ κ O)) = q • (1 : Matrix (κ × D) (κ × D) ℤ) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [derivation_frame_base_change, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
  by_cases hki : k = i
  · subst hki
    have h : (q : O) * ω c = q • ω c := (zsmul_eq_mul (ω c) q).symm
    simp only [ite_true, mul_one, h, map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_apply, true_and, smul_eq_mul]
    by_cases hca : c = a
    · subst hca; simp
    · simp [hca, Ne.symm hca]
  · simp [hki]

theorem scalar_transform_eq_valuation {P : Nat.Primes} (hT : T.matrix_measure_condition P) (S : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (q : ℤ)
    (hq : q ≠ 0) : scalar_subobject_transform T ω (q : O) S = T.exists_uniform_valuation_bound_of_is_algebraic (padicValInt P q) S := by
  classical
  unfold scalar_subobject_transform block_matrix_image
  rw [frame_base_change_scalar ω q]
  exact hT S hS q hq

theorem scalar_transform_one_1 (S : T.Sub (κ × D)) : scalar_subobject_transform T ω (1 : O) S = S := by
  classical
  unfold scalar_subobject_transform block_matrix_image
  have h := frame_base_change_scalar (κ := κ) ω 1
  rw [Int.cast_one, one_smul] at h
  rw [one_smul, h, one_smul]
  exact int_102.Sub.map_one_1 S

end com_125.Field

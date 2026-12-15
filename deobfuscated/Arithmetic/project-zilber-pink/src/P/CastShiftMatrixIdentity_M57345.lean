import P.UnimodularTupleDegreeLowerBound_M06702

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
open Ari_102 w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace standard_map_degree_bound
universe u

def coordinate_automorphism (e : ℕ) : Fin 1 ⊕ Fin e ≃ Fin (e + 1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (.inl 0) .inr
  left_inv x := by
    rcases x with i | i
    · simp [Fin.fin_one_eq_zero i]
    · simp
  right_inv k := by
    refine Fin.cases ?_ (fun i => ?_) k <;> simp

theorem cast_shift_matrix_identity (F : Type) [Field F] (e : ℕ) :
    reindexing_matrix F (coordinate_automorphism e) * cast_int_matrix F (inr_matrix (Fin 1) (Fin e)) = cast_int_matrix F (PolynomialMatrixMethods.total_degree_rename_mul_var_le e) := by
  ext k j
  simp [Matrix.mul_apply, reindexing_matrix, inr_matrix, weighted_atlas_transform.linear_form_mul_matrix, coordinate_automorphism]
  split_ifs <;> simp_all [Fin.ext_iff, eq_comm]

theorem inclusion_transpose_mul_self (F : Type) [Field F] (e : ℕ) :
    (cast_int_matrix F (inr_matrix (Fin 1) (Fin e))).transpose * cast_int_matrix F (inr_matrix (Fin 1) (Fin e)) = 1 := by
  ext i j
  simp [Matrix.mul_apply, inr_matrix, Matrix.one_apply, eq_comm]

theorem pullback_image_of_left_inverse {R : Type} [CommRing R] {M : int_102.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) (A : M.Sub ι) : (A.map t).exi_108 t = A := by
  rw [int_102.Sub.inf_comap_map_eq_sup]
  refine sup_eq_left.2 (le_trans ?_ bot_le)
  calc (⊥ : M.Sub κ).exi_108 t = (((⊥ : M.Sub κ).exi_108 t).map t).map s := by
        rw [int_102.Sub.ring_map_comp_compatible, h, int_102.Sub.map_one_1]
    _ ≤ (⊥ : M.Sub κ).map s := int_102.Sub.map_monomial_1 s ((int_102.Sub.map_comap_galois_connection t).l_u_le ⊥)
    _ = ⊥ := int_102.Sub.map_bot_1 s

theorem log_card_integral_bound (e : ℕ) : (Fintype.card (Fin 1 ⊕ Fin e) : ℝ) * Real.log 2 ≤ 2 * scaled_observable_preserves_invariant_tensors (2 * e + 1) := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, scaled_observable_preserves_invariant_tensors]
  push_cast
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have two : Real.log 2 ≤ Real.log (2 * (2 * e + 1)) := Real.log_le_log two_pos (by linarith)
  have pos : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  nlinarith

end standard_map_degree_bound

open standard_map_degree_bound in
theorem standard_map_degree_estimate : standard_map_degree_bound := by
  intro A e S hS
  have hY : A.B.toNormalizedMeasureAction.GeneratedSublattice (S.map (cast_int_matrix A.F (inr_matrix (Fin 1) (Fin e)))) := int_102.GeneratedSublattice.map _ hS
  have hX : S.map (cast_int_matrix A.F (PolynomialMatrixMethods.total_degree_rename_mul_var_le e)) =
      (S.map (cast_int_matrix A.F (inr_matrix (Fin 1) (Fin e)))).map (reindexing_matrix A.F (coordinate_automorphism e)) := by
    rw [int_102.Sub.ring_map_comp_compatible, cast_shift_matrix_identity]
  have cut := A.dg.cut _ hY
  rw [pullback_image_of_left_inverse (inclusion_transpose_mul_self A.F e)] at cut
  have left := A.dg.nonpos _ (int_102.GeneratedSublattice.map (cast_int_matrix A.F (left_projection_matrix (Fin 1) (Fin e))) hY)
  have tau : 0 ≤ A.B.local_component_lifting (left_projection_matrix (Fin 1) (Fin e)) (S.map (cast_int_matrix A.F (inr_matrix (Fin 1) (Fin e)))) :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg
  have card := log_card_integral_bound e
  rw [hX, A.dg.reindex _ _ hY]
  linarith

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions

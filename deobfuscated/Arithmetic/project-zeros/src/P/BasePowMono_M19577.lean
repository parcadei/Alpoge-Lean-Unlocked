module

public import P.Core_M38654

@[expose] public section

open scoped ENNReal
noncomputable section
namespace Ari_102
universe u

namespace int_102.Sub
variable {R : Type} [CommRing R] {M : int_102.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem base_pow_mono {U V : M.Sub Unit} (h : U ≤ V) : pow ι U ≤ pow ι V := span_insert_one_pow_mono h

theorem pow_sum_index (U : M.Sub Unit) : pow (ι ⊕ κ) U = (pow ι U).sum_index_submodule (pow κ U) := by
  ext
  simp [aeval_mem_submodule_pow, mem_sum_index_submodule_iff, Sum.forall]

theorem matrix_preimage_pow_of_left_inverse [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (U : M.Sub Unit) : (pow κ U).exi_108 t = pow ι U := by
  refine le_antisymm ?_ (map_le_iff_le_comap_2.mp (map_pow_le_pow_1 t U))
  rw [← comap_valuation_eq_one_iff_3 (pow ι U), ← h, ← matrix_pullback_comp]
  exact monotone_setoid_comap t (map_le_iff_le_comap_2.mp (map_pow_le_pow_1 s U))
end int_102.Sub

namespace RelativeSubmoduleMeasure
variable {R : Type} [CommRing R] (M : RelativeSubmoduleMeasure.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
open int_102 int_102.Sub

private theorem reindex_matrix_mul_symm [DecidableEq ι] (e : ι ≃ κ) : reindex_matrix R e * reindex_matrix R e.symm = 1 := by
  rw [row_selection_mul]
  ext i j
  simp [reindex_matrix, Matrix.one_apply, eq_comm]

theorem rel_pow_eq_of_reindex (e : ι ≃ κ) (U V : M.toint_102.Sub Unit) :
    M.rel (pow κ U) (pow κ V) = M.rel (pow ι U) (pow ι V) := by
  classical
  have h := e.symm_symm ▸ reindex_matrix_mul_symm (R := R) e.symm
  rw [← map_id_pow h U, ← map_id_pow h V]
  exact M.mapped_relation_eq_base (reindex_matrix_mul_symm e) _ _

private theorem rel_fin_pow (n : ℕ) (U V : M.toint_102.Sub Unit) :
    M.rel (pow (Fin n) U) (pow (Fin n) V) = n * M.rel U V := by
  induction n with
  | zero =>
    rw [M.ree_100 (le_iff_pointwise.mpr fun x _ => aeval_mem_submodule_pow.mpr fun i => i.elim0)]
    simp
  | succ n ih =>
    rw [M.rel_pow_eq_of_reindex finSumFinEquiv, pow_sum_index, pow_sum_index, M.relative_sum_index, ih,
      ← M.rel_pow_eq_of_reindex finOneEquiv, pow_unit_1, pow_unit_1]
    push_cast
    ring

theorem relative_measure_pow_1 (ι : Type) [Fintype ι] (U V : M.toint_102.Sub Unit) :
    M.rel (pow ι U) (pow ι V) = Fintype.card ι * M.rel U V := by
  rw [← M.rel_pow_eq_of_reindex (Fintype.equivFin ι), rel_fin_pow]

theorem rel_sup_left_of_le {A C : M.toint_102.Sub ι} (h : A ≤ C) (B : M.toint_102.Sub ι) :
    M.rel (A ⊔ B) C = M.rel B C := by
  rw [← M.rel_sup_right_1, sup_comm A, sup_assoc, sup_eq_right.mpr h, M.rel_sup_right_1]

theorem relative_measure_submodular (A B N : M.toint_102.Sub ι) :
    M.rel (A ⊔ B) N + M.rel (A ⊓ B) N ≤ M.rel A N + M.rel B N := by
  have hb : B ⊓ N ≤ B := inf_le_left
  have h₁ : M.rel (A ⊔ B) (B ⊓ N ⊔ A) = M.rel B (B ⊓ N ⊔ A) := by
    rw [← M.rel_sup_left B, sup_assoc, sup_eq_right.mpr (hb.trans le_sup_right)]
  calc M.rel (A ⊔ B) N + M.rel (A ⊓ B) N
      ≤ M.rel B (B ⊓ N ⊔ A) + M.rel A N + M.rel (B ⊓ (B ⊓ N ⊔ A)) (B ⊓ N) := by
        refine add_le_add ((M.rel_triangle_1 _ (B ⊓ N ⊔ A) N).trans_eq ?_)
          ((M.rel_monotone_left (le_inf inf_le_right (inf_le_left.trans le_sup_right)) N).trans_eq
            (M.rel_eq_of_inf_eq ?_))
        · rw [h₁, M.rel_sup_left_of_le inf_le_right]
        · rw [inf_assoc, inf_inf_distrib_left]
    _ = M.rel A N + M.rel B N := by
        rw [← M.rel_inf_right B N, ← M.rel_inf_right B (B ⊓ N ⊔ A),
          M.rel_add (le_inf hb (le_sup_left : B ⊓ N ≤ B ⊓ N ⊔ A)) inf_le_left]
        ac_rfl

theorem rel_map_add_kernel_le (t : Matrix κ ι R) (A : M.toint_102.Sub ι) {N : M.toint_102.Sub ι}
    {N' : M.toint_102.Sub κ} (h : N.map t ≤ N') :
    M.rel (A.map t) N' + M.rel (A ⊓ exi_108 t ⊥) N ≤ M.rel A N := by
  rw [← M.rel_inf_right A N, M.rel_eq_map_add_kernel t inf_le_left]
  exact add_le_add (M.rel_antitone_right_1 _ ((map_monomial_1 t inf_le_right).trans h))
    (M.rel_antitone_right_1 _ inf_le_right)
end RelativeSubmoduleMeasure

end Ari_102

module

public import P.Core_M38654

@[expose] public section

open scoped ENNReal
noncomputable section
namespace Ari_102
universe u

namespace int_102.Sub
variable {R : Type} [CommRing R] {M : int_102.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem base_pow_mono {U V : M.Sub Unit} (h : U ≤ V) : pow ι U ≤ pow ι V :=
  fun _ hx => aeval_mem_submodule_pow.2 fun i => h (aeval_mem_submodule_pow.1 hx i)

theorem pow_sum_index (U : M.Sub Unit) : pow (ι ⊕ κ) U = (pow ι U).sum_index_submodule (pow κ U) :=
  ext_apply_of_mem fun x => by simp only [aeval_mem_submodule_pow, mem_sum_index_submodule_iff, Sum.forall]

theorem matrix_preimage_pow_of_left_inverse [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) (U : M.Sub Unit) :
    (pow κ U).exi_108 t = pow ι U := by
  refine le_antisymm (fun x hx => ?_) (map_le_iff_le_comap_1.1 (map_pow_le_pow_1 t U))
  rw [← one_matrix_action (R := R) x, ← h, matrix_mul_action_eq_comp_apply]
  exact map_pow_le_pow_1 s U ⟨_, hx, rfl⟩
end int_102.Sub

namespace RelativeSubmoduleMeasure
variable {R : Type} [CommRing R] (M : RelativeSubmoduleMeasure.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
open int_102 int_102.Sub

theorem rel_pow_eq_of_reindex (e : ι ≃ κ) (U V : M.toint_102.Sub Unit) :
    M.rel (pow κ U) (pow κ V) = M.rel (pow ι U) (pow ι V) := by
  classical
  have h₁ : reindex_matrix R e.symm * (reindex_matrix R e.symm).transpose = 1 := reindex_mul_transpose e.symm.injective
  have h₂ : (reindex_matrix R e.symm).transpose * reindex_matrix R e.symm = 1 := (Matrix.mul_eq_one_comm_of_equiv e.symm).1 h₁
  rw [← map_id_pow h₁ U, ← map_id_pow h₁ V, M.mapped_relation_eq_base h₂]

theorem relative_measure_pow_1 (ι : Type) [Fintype ι] (U V : M.toint_102.Sub Unit) :
    M.rel (pow ι U) (pow ι V) = Fintype.card ι * M.rel U V := by
  refine Fintype.induction_empty_option
    (P := fun ι _ => M.rel (pow ι U) (pow ι V) = Fintype.card ι * M.rel U V) ?_ ?_ ?_ ι
  · intro α β _ e ih
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    rw [M.rel_pow_eq_of_reindex e, ih, Fintype.card_congr e]
  · rw [M.ree_100 (sub_eq_of_is_empty _ _).le]; simp
  · intro α _ ih
    rw [M.rel_pow_eq_of_reindex (Equiv.optionEquivSumPUnit.{0} α).symm, pow_sum_index, pow_sum_index, M.relative_sum_index, ih, pow_unit_1,
      pow_unit_1, Fintype.card_option, Nat.cast_succ, add_mul, one_mul]

theorem rel_sup_left_of_le {A C : M.toint_102.Sub ι} (h : A ≤ C) (B : M.toint_102.Sub ι) : M.rel (A ⊔ B) C = M.rel B C := by
  rw [← M.rel_sup_right_1, sup_right_comm, sup_eq_right.2 h, M.rel_sup_left]

theorem relative_measure_submodular (A B N : M.toint_102.Sub ι) :
    M.rel (A ⊔ B) N + M.rel (A ⊓ B) N ≤ M.rel A N + M.rel B N := by
  have h₁ : M.rel (A ⊔ B) N ≤ M.rel B (A ⊔ N) + M.rel A N := by
    have := M.rel_triangle_1 (A ⊔ B) (A ⊔ N) N
    rwa [M.rel_sup_left_of_le le_sup_left, M.rel_sup_right_1] at this
  have h₂ : M.rel B (A ⊔ N) + M.rel (A ⊓ B) N ≤ M.rel B N := by
    rw [← M.rel_inf_right B N, M.rel_add (le_sup_right : B ⊓ N ≤ A ⊓ B ⊔ B ⊓ N) (sup_le inf_le_right inf_le_left),
      M.rel_sup_right_1]
    exact add_le_add (M.rel_antitone_right_1 _ (sup_le_sup inf_le_left inf_le_right)) (M.rel_antitone_right_1 _ inf_le_right)
  calc _ ≤ M.rel B (A ⊔ N) + M.rel A N + M.rel (A ⊓ B) N := add_le_add h₁ le_rfl
    _ = M.rel A N + (M.rel B (A ⊔ N) + M.rel (A ⊓ B) N) := by ring
    _ ≤ _ := add_le_add le_rfl h₂

theorem rel_map_add_kernel_le (t : Matrix κ ι R) (A : M.toint_102.Sub ι) {N : M.toint_102.Sub ι} {N' : M.toint_102.Sub κ}
    (h : N.map t ≤ N') : M.rel (A.map t) N' + M.rel (A ⊓ exi_108 t ⊥) N ≤ M.rel A N := by
  rw [← M.rel_inf_right A N, M.rel_eq_map_add_kernel t (inf_le_left : A ⊓ N ≤ A)]
  exact add_le_add (M.rel_antitone_right_1 _ ((map_monomial_1 t inf_le_right).trans h)) (M.rel_antitone_right_1 _ inf_le_right)
end RelativeSubmoduleMeasure

end Ari_102

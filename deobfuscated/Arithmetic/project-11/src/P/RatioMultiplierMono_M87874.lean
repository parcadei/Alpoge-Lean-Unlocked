module

public import P.EtaleSolutionProductRatio_M96269
public import P.PowUnit_M60539

@[expose] public section

open scoped ENNReal
noncomputable section
namespace Ari_102
universe u

namespace RelativeSubmoduleMeasure
variable {R : Type} [CommRing R] (M : RelativeSubmoduleMeasure.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
open int_102 int_102.Sub

theorem rel_self (A : M.toint_102.Sub ι) : M.rel A A = 0 := M.ree_100 le_rfl
theorem rel_sup_right_1 (A B : M.toint_102.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  simpa only [Sub.map_one_1, comap_valuation_eq_one_iff_3] using M.rel_map 1 A B
theorem rel_sup_left (A B : M.toint_102.Sub ι) : M.rel (B ⊔ A) B = M.rel A B := by rw [sup_comm, rel_sup_right_1]
theorem rel_eq_of_inf_eq {A B B' : M.toint_102.Sub ι} (h : A ⊓ B = A ⊓ B') : M.rel A B = M.rel A B' := by
  rw [← M.rel_inf_right, h, M.rel_inf_right]
theorem rel_monotone_left {A A' : M.toint_102.Sub ι} (h : A ≤ A') (B : M.toint_102.Sub ι) : M.rel A B ≤ M.rel A' B := by
  simpa [M.ree_100 h] using M.rel_triangle_1 A A' B
theorem rel_antitone_right_1 (A : M.toint_102.Sub ι) {B B' : M.toint_102.Sub ι} (h : B ≤ B') : M.rel A B' ≤ M.rel A B := by
  simpa [M.ree_100 h] using M.rel_triangle_1 A B B'
theorem rel_map_eq_rel_preimage (t : Matrix κ ι R) (A : M.toint_102.Sub ι) (B : M.toint_102.Sub κ) :
    M.rel (A.map t) B = M.rel A (B.exi_108 t) := by rw [← M.rel_map, rel_sup_right_1]
theorem relation_map_eq_join_kernel (t : Matrix κ ι R) (A B : M.toint_102.Sub ι) :
    M.rel (A.map t) (B.map t) = M.rel A (B ⊔ exi_108 t ⊥) := by rw [rel_map_eq_rel_preimage, inf_comap_map_eq_sup]
theorem relative_measure_map (t : Matrix κ ι R) {A B : M.toint_102.Sub ι} (h : B ≤ A) :
    M.rel (A.map t) (B.map t) = M.rel A (B ⊔ A ⊓ exi_108 t ⊥) := by
  rw [relation_map_eq_join_kernel, ← M.rel_inf_right, inf_comm A, sup_inf_assoc_of_le _ h, inf_comm A]
theorem rel_eq_map_add_kernel (t : Matrix κ ι R) {A B : M.toint_102.Sub ι} (h : B ≤ A) :
    M.rel A B = M.rel (A.map t) (B.map t) + M.rel (A ⊓ exi_108 t ⊥) B := by
  rw [M.relative_measure_map t h, M.rel_add (le_sup_left : B ≤ B ⊔ A ⊓ exi_108 t ⊥) (sup_le h inf_le_left),
    rel_sup_left]
theorem rel_map_of_disjoint_kernel (t : Matrix κ ι R) {A B : M.toint_102.Sub ι} (h : (A ⊔ B) ⊓ exi_108 t ⊥ = ⊥) :
    M.rel (A.map t) (B.map t) = M.rel A B := by
  rw [← rel_sup_right_1, ← Sub.subspace_correspondence_map_sup, M.relative_measure_map t le_sup_right, h, sup_bot_eq, rel_sup_right_1]
theorem mapped_relation_eq_base [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (A B : M.toint_102.Sub ι) : M.rel (A.map t) (B.map t) = M.rel A B :=
  M.rel_map_of_disjoint_kernel t (by rw [map_bot_of_left_inverse h, inf_bot_eq])
theorem relative_sum_index (A B : M.toint_102.Sub ι) (A' B' : M.toint_102.Sub κ) :
    M.rel (A.sum_index_submodule A') (B.sum_index_submodule B') = M.rel A B + M.rel A' B' := by
  have hl : ∀ (X : M.toint_102.Sub ι) (X' : M.toint_102.Sub κ), (X.sum_index_submodule X').map (reindex_matrix R Sum.inl) = X := fun X X' =>
    ext_apply_of_mem fun y => by
      simp only [variable_pow_eq_sum_iff_map, mem_sum_index_submodule_iff, reindex_matrix_action]
      exact ⟨fun ⟨x, hx, e⟩ => e ▸ hx.1, fun hy => ⟨Sum.elim y 0, ⟨hy, X'.1.zero_mem⟩, rfl⟩⟩
  have hr : ∀ (X : M.toint_102.Sub ι) (X' : M.toint_102.Sub κ), (X.sum_index_submodule X').map (reindex_matrix R Sum.inr) = X' := fun X X' =>
    ext_apply_of_mem fun y => by
      simp only [variable_pow_eq_sum_iff_map, mem_sum_index_submodule_iff, reindex_matrix_action]
      exact ⟨fun ⟨x, hx, e⟩ => e ▸ hx.2, fun hy => ⟨Sum.elim 0 y, ⟨X.1.zero_mem, hy⟩, rfl⟩⟩
  have h₁ : M.rel (A.sum_index_submodule A') ((A ⊓ B).sum_index_submodule A') = M.rel A B := by
    rw [← hl A A', rel_map_eq_rel_preimage, hl]
    refine M.rel_eq_of_inf_eq (ext_apply_of_mem fun x => ?_)
    simp only [mem_inf_iff_1, mem_sum_index_submodule_iff, mem_matrix_preimage_iff, reindex_matrix_action]
    tauto
  have h₂ : M.rel ((A ⊓ B).sum_index_submodule A') ((A ⊓ B).sum_index_submodule (A' ⊓ B')) = M.rel A' B' := by
    rw [← hr (A ⊓ B) A', rel_map_eq_rel_preimage, hr]
    refine M.rel_eq_of_inf_eq (ext_apply_of_mem fun x => ?_)
    simp only [mem_inf_iff_1, mem_sum_index_submodule_iff, mem_matrix_preimage_iff, reindex_matrix_action]
    tauto
  rw [← M.rel_inf_right, sum_index_submodule_inf, M.rel_add (sum_index_submodule_mono le_rfl inf_le_left) (sum_index_submodule_mono inf_le_left le_rfl), h₁, h₂]
end RelativeSubmoduleMeasure

namespace Fin_101
variable {R : Type} [CommRing R] {M : Fin_101.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem subspace_measure_nonneg_1 (A : M.Sub ι) : 0 ≤ eta_100 A := ENNReal.toReal_nonneg
theorem ratio_multiplier_mono {A B : M.Sub ι} (h : A ≤ B) : eta_100 A ≤ eta_100 B := subspace_measure_strict_mono.monotone h
theorem eq_of_le_of_rank_ge {A B : M.Sub ι} (h : A ≤ B) (h' : eta_100 B ≤ eta_100 A) : A = B :=
  h.eq_or_lt.resolve_right fun hlt => (subspace_measure_strict_mono hlt).not_ge h'
theorem relative_rank_eq_sub {A B : M.Sub ι} (h : B ≤ A) : (M.rel A B).toReal = eta_100 A - eta_100 B := by
  rw [eta_100, M.rel_add (bot_le : ⊥ ≤ B) h, ENNReal.toReal_add (rel_ne_top_of_generic_fiberwise _ _) (rel_ne_top_of_generic_fiberwise _ _), eta_100,
    add_sub_cancel_right]
theorem relative_value_eq_sub_of_le {A B : M.Sub ι} (h : B ≤ A) : Con_101.is_term_conditional_prod A B = eta_100 A - eta_100 B := by
  rw [Con_101.is_term_conditional_prod, sup_eq_left.2 h, inf_eq_right.2 h, val_eq_ratio_multiplier, val_eq_ratio_multiplier]
theorem matrix_map_controlled_product (t : Matrix κ ι R) (A B : M.Sub ι) :
    Con_101.is_term_conditional_prod (A.map t : M.Sub κ) (B.map t) + Con_101.is_term_conditional_prod (A ⊓ int_102.Sub.exi_108 t ⊥) (B ⊓ int_102.Sub.exi_108 t ⊥) ≤
      Con_101.is_term_conditional_prod A B := by
  simp only [Con_101.is_term_conditional_prod, val_eq_ratio_multiplier]
  have h₁ := weight_eq_map_add_inf_ker t (A ⊔ B)
  have h₂ := weight_eq_map_add_inf_ker t (A ⊓ B)
  have h₃ := ratio_multiplier_mono (M := M) (int_102.Sub.map_inf_le_1 t A B)
  have h₄ : eta_100 (A ⊓ int_102.Sub.exi_108 t ⊥ ⊔ B ⊓ int_102.Sub.exi_108 t ⊥) ≤ eta_100 ((A ⊔ B) ⊓ int_102.Sub.exi_108 t ⊥) :=
    ratio_multiplier_mono (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right))
  rw [int_102.Sub.subspace_correspondence_map_sup] at h₁
  rw [← inf_inf_distrib_right]
  linarith
end Fin_101

end Ari_102

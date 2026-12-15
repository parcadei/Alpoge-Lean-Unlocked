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
  simpa using M.rel_map (1 : Matrix ι ι R) A B

theorem rel_sup_left (A B : M.toint_102.Sub ι) : M.rel (B ⊔ A) B = M.rel A B := by
  rw [sup_comm, rel_sup_right_1]

theorem rel_eq_of_inf_eq {A B B' : M.toint_102.Sub ι} (h : A ⊓ B = A ⊓ B') : M.rel A B = M.rel A B' := by
  rw [← M.rel_inf_right A B, h, M.rel_inf_right]

theorem rel_monotone_left {A A' : M.toint_102.Sub ι} (h : A ≤ A') (B : M.toint_102.Sub ι) :
    M.rel A B ≤ M.rel A' B := by
  rw [← rel_sup_right_1 M A, ← rel_sup_right_1 M A', M.rel_add le_sup_right (sup_le_sup_right h B)]
  exact le_add_self

theorem rel_antitone_right_1 (A : M.toint_102.Sub ι) {B B' : M.toint_102.Sub ι} (h : B ≤ B') :
    M.rel A B' ≤ M.rel A B := by
  rw [← M.rel_inf_right A B, ← M.rel_inf_right A B', M.rel_add (inf_le_inf_left A h) inf_le_left]
  exact le_self_add

theorem rel_map_eq_rel_preimage (t : Matrix κ ι R) (A : M.toint_102.Sub ι) (B : M.toint_102.Sub κ) :
    M.rel (A.map t) B = M.rel A (B.exi_108 t) := by
  rw [← M.rel_map, rel_sup_right_1]

theorem relation_map_eq_join_kernel (t : Matrix κ ι R) (A B : M.toint_102.Sub ι) :
    M.rel (A.map t) (B.map t) = M.rel A (B ⊔ exi_108 t ⊥) := by
  rw [rel_map_eq_rel_preimage, inf_comap_map_eq_sup]

theorem relative_measure_map (t : Matrix κ ι R) {A B : M.toint_102.Sub ι} (h : B ≤ A) :
    M.rel (A.map t) (B.map t) = M.rel A (B ⊔ A ⊓ exi_108 t ⊥) := by
  rw [relation_map_eq_join_kernel]
  apply rel_eq_of_inf_eq
  rw [sup_comm B (A ⊓ _), inf_sup_assoc_of_le _ h, inf_left_idem, sup_comm]

theorem rel_eq_map_add_kernel (t : Matrix κ ι R) {A B : M.toint_102.Sub ι} (h : B ≤ A) :
    M.rel A B = M.rel (A.map t) (B.map t) + M.rel (A ⊓ exi_108 t ⊥) B := by
  rw [relative_measure_map M t h, M.rel_add le_sup_left (sup_le h inf_le_left), rel_sup_left]

theorem rel_map_of_disjoint_kernel (t : Matrix κ ι R) {A B : M.toint_102.Sub ι}
    (h : (A ⊔ B) ⊓ exi_108 t ⊥ = ⊥) : M.rel (A.map t) (B.map t) = M.rel A B := by
  rw [relation_map_eq_join_kernel]
  apply rel_eq_of_inf_eq
  conv_lhs => rw [← inf_of_le_left (le_sup_left : A ≤ A ⊔ B), inf_assoc, sup_comm B,
    ← inf_sup_assoc_of_le _ (le_sup_right : B ≤ A ⊔ B), h, bot_sup_eq]

theorem mapped_relation_eq_base [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (A B : M.toint_102.Sub ι) : M.rel (A.map t) (B.map t) = M.rel A B := by
  rw [relation_map_eq_join_kernel, map_bot_of_left_inverse h, sup_bot_eq]

private theorem rel_sum_top_left (X : M.toint_102.Sub ι) (Y Z : M.toint_102.Sub κ) :
    M.rel (X.sum_index_submodule Y) ((⊤ : M.toint_102.Sub ι).sum_index_submodule Z) = M.rel Y Z := by
  rw [sum_index_submodule_eq_inf ⊤ Z, matrix_comap_top, top_inf_eq, ← rel_map_eq_rel_preimage]
  congr
  ext y
  simp only [mem_map_reindex_iff, mem_sum_index_submodule_iff]
  exact ⟨fun ⟨x, ⟨_, hx⟩, e⟩ => e ▸ hx, fun hy => ⟨Sum.elim 0 y, ⟨X.1.zero_mem, hy⟩, rfl⟩⟩

private theorem rel_sum_top_right (X W : M.toint_102.Sub ι) (Y : M.toint_102.Sub κ) :
    M.rel (X.sum_index_submodule Y) (W.sum_index_submodule (⊤ : M.toint_102.Sub κ)) = M.rel X W := by
  rw [sum_index_submodule_eq_inf W ⊤, matrix_comap_top, inf_top_eq, ← rel_map_eq_rel_preimage]
  congr
  ext y
  simp only [mem_map_reindex_iff, mem_sum_index_submodule_iff]
  exact ⟨fun ⟨x, ⟨hx, _⟩, e⟩ => e ▸ hx, fun hy => ⟨Sum.elim y 0, ⟨hy, Y.1.zero_mem⟩, rfl⟩⟩

theorem relative_sum_index (A B : M.toint_102.Sub ι) (A' B' : M.toint_102.Sub κ) :
    M.rel (A.sum_index_submodule A') (B.sum_index_submodule B') = M.rel A B + M.rel A' B' := by
  rw [← M.rel_inf_right (A.sum_index_submodule A'), sum_index_submodule_inf,
    M.rel_add (sum_index_submodule_mono le_rfl inf_le_left) (sum_index_submodule_mono inf_le_left le_rfl),
    ← rel_sum_top_right M A B A', ← rel_sum_top_left M (A ⊓ B) A' B',
    ← M.rel_inf_right _ (B.sum_index_submodule ⊤), ← M.rel_inf_right _ ((⊤ : M.toint_102.Sub ι).sum_index_submodule B')]
  simp only [sum_index_submodule_inf, inf_top_eq]
end RelativeSubmoduleMeasure

namespace Fin_101
variable {R : Type} [CommRing R] {M : Fin_101.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem subspace_measure_nonneg_1 (A : M.Sub ι) : 0 ≤ eta_100 A := ENNReal.toReal_nonneg

theorem ratio_multiplier_mono {A B : M.Sub ι} (h : A ≤ B) : eta_100 A ≤ eta_100 B := subspace_measure_strict_mono.monotone h

theorem eq_of_le_of_rank_ge {A B : M.Sub ι} (h : A ≤ B) (h' : eta_100 B ≤ eta_100 A) : A = B :=
  h.eq_of_not_lt fun hl => (subspace_measure_strict_mono hl).not_ge h'

theorem relative_rank_eq_sub {A B : M.Sub ι} (h : B ≤ A) : (M.rel A B).toReal = eta_100 A - eta_100 B := by
  unfold eta_100
  rw [M.rel_add bot_le h, ENNReal.toReal_add (rel_ne_top_of_generic_fiberwise A B) (rel_ne_top_of_generic_fiberwise B ⊥),
    add_sub_cancel_right]

theorem relative_value_eq_sub_of_le {A B : M.Sub ι} (h : B ≤ A) : Con_101.is_term_conditional_prod A B = eta_100 A - eta_100 B := by
  simp [Con_101.is_term_conditional_prod, h, val_eq_ratio_multiplier]

theorem matrix_map_controlled_product (t : Matrix κ ι R) (A B : M.Sub ι) :
    Con_101.is_term_conditional_prod (A.map t : M.Sub κ) (B.map t) +
      Con_101.is_term_conditional_prod (A ⊓ int_102.Sub.exi_108 t ⊥) (B ⊓ int_102.Sub.exi_108 t ⊥) ≤ Con_101.is_term_conditional_prod A B := by
  simp only [Con_101.is_term_conditional_prod, val_eq_ratio_multiplier, ← int_102.Sub.subspace_correspondence_map_sup, inf_inf_inf_comm, inf_idem]
  linarith [weight_eq_map_add_inf_ker t (A ⊔ B), weight_eq_map_add_inf_ker t (A ⊓ B), ratio_multiplier_mono (int_102.Sub.map_inf_le_1 t A B),
    ratio_multiplier_mono (M := M) (sup_le (inf_le_inf_right (int_102.Sub.exi_108 t ⊥) (le_sup_left (b := B)))
      (inf_le_inf_right _ (le_sup_right (a := A))))]
end Fin_101

end Ari_102

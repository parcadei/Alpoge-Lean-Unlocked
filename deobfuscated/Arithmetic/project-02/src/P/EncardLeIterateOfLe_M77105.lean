module
public import P.EnergyGapLePerturbedNormSq_M83181
public import P.LocalFactorCongruence_M33268

@[expose] public section

noncomputable section

open w_arith.V.EffectiveForm_1 Polynomial
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

section Sets
variable {G : ℕ → ℕ} (hG : Num_100 G) {i b : ℕ} {α β : Type*} {Z W : Set α}

private theorem encard_biunion_le_sum (s : Finset β) (U : β → Set α) :
    (⋃ l ∈ s, U l).encard ≤ ∑ l ∈ s, (U l).encard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.encard_union_le _ _).trans (add_le_add le_rfl ih)

include hG

theorem _root_.w_arith.V.EffectiveForm_1.Num_100.encard_le_iterate_of_le {j : ℕ} (int_109 : Z.encard ≤ (G^[i] b : ℕ)) (hij : i ≤ j) :
    Z.encard ≤ (G^[j] b : ℕ) :=
  int_109.trans (by exact_mod_cast hG.iterate_le_size_add_mul hij le_rfl)

theorem _root_.w_arith.V.EffectiveForm_1.Num_100.encard_union_le_iterate_succ (int_109 : Z.encard ≤ (G^[i] b : ℕ)) (hW : W.encard ≤ (G^[i] b : ℕ)) :
    (Z ∪ W).encard ≤ (G^[i + 1] b : ℕ) := by
  calc (Z ∪ W).encard ≤ Z.encard + W.encard := Set.encard_union_le Z W
    _ ≤ ((G^[i] b + G^[i] b : ℕ) : ℕ∞) := by push_cast; exact add_le_add int_109 hW
    _ ≤ (G^[i + 1] b : ℕ) := by exact_mod_cast hG.lev_100 le_rfl le_rfl

theorem _root_.w_arith.V.EffectiveForm_1.Num_100.encard_insert_le_iterate (a : α) (int_109 : Z.encard ≤ (G^[i] b : ℕ)) :
    (insert a Z).encard ≤ (G^[i + 1] b : ℕ) := by
  calc (insert a Z).encard ≤ Z.encard + 1 := Set.encard_insert_le Z a
    _ ≤ ((G^[i] b + 1 : ℕ) : ℕ∞) := by push_cast; exact add_le_add int_109 le_rfl
    _ ≤ (G^[i + 1] b : ℕ) := by exact_mod_cast hG.step_succ_le_step le_rfl

theorem _root_.w_arith.V.EffectiveForm_1.Num_100.encard_singleton_le_growth (a : α) : ({a} : Set α).encard ≤ (G^[i + 1] b : ℕ) := by
  rw [Set.encard_singleton]
  exact_mod_cast hG.one_le_log_norm_discr_sum

theorem _root_.w_arith.V.EffectiveForm_1.Num_100.encard_image_le_growth [Finite β] (hβ : Nat.card β ≤ G^[i] b) (u : β → α)
    (T : Set β) :
    (u '' T).encard ≤ (G^[i] b : ℕ) := by
  calc (u '' T).encard ≤ T.encard := Set.encard_image_le u T
    _ ≤ ENat.card β := Set.encard_le_card
    _ = (Nat.card β : ℕ∞) := ENat.card_eq_coe_natCard β
    _ ≤ (G^[i] b : ℕ) := by exact_mod_cast hG.up hβ le_rfl

theorem _root_.w_arith.V.EffectiveForm_1.Num_100.encard_range_le_iterate [Finite β] (hβ : Nat.card β ≤ G^[i] b) (u : β → α) :
    (Set.range u).encard ≤ (G^[i] b : ℕ) := by
  rw [← Set.image_univ]
  exact hG.encard_image_le_growth hβ u Set.univ

theorem _root_.w_arith.V.EffectiveForm_1.Num_100.encard_union_le_iterate [Finite β] (hβ : Nat.card β ≤ G^[i] b) {U : β → Set α}
    (hU : ∀ l, (U l).encard ≤ (G^[i] b : ℕ)) : (⋃ l, U l).encard ≤ (G^[i + 1] b : ℕ) := by
  have := Fintype.ofFinite β
  have hsub : (⋃ l, U l) ⊆ ⋃ l ∈ (Finset.univ : Finset β), U l := by simp
  calc (⋃ l, U l).encard ≤ ∑ l ∈ (Finset.univ : Finset β), (U l).encard :=
        (Set.encard_le_encard hsub).trans (encard_biunion_le_sum _ U)
    _ ≤ (Finset.univ : Finset β).card • ((G^[i] b : ℕ) : ℕ∞) :=
        Finset.sum_le_card_nsmul _ _ _ fun l _ => hU l
    _ = ((Nat.card β * G^[i] b : ℕ) : ℕ∞) := by
        rw [Finset.card_univ, Fintype.card_eq_nat_card, nsmul_eq_mul]; push_cast; rfl
    _ ≤ (G^[i + 1] b : ℕ) := by exact_mod_cast hG.mat_101 hβ le_rfl

theorem _root_.w_arith.V.EffectiveForm_1.Num_100.encard_bi_union_le_iterate [Finite β] (hβ : Nat.card β ≤ G^[i] b) (T : Set β)
    {U : β → Set α}
    (hU : ∀ l, (U l).encard ≤ (G^[i] b : ℕ)) : (⋃ l ∈ T, U l).encard ≤ (G^[i + 1] b : ℕ) :=
  (Set.encard_le_encard (Set.iUnion₂_subset fun l _ => Set.subset_iUnion U l)).trans (hG.encard_union_le_iterate hβ hU)

end Sets

variable {R : Type} [CommRing R] (ν : WeightedRingFiltration R) {G : ℕ → ℕ} (hG : Num_100 G) {i b : ℕ}
include hG

theorem WeightedRingFiltration.encard_complex_coeff_set_le {q : R[X]} (hq : ν.map_pow_and_aeval_of_map_mul_right.size q ≤ G^[i] b) :
    (complex_coeff_set q).encard ≤ (G^[i + 2] b : ℕ) := by
  have hd : q.natDegree + 1 ≤ G^[i + 1] b := hG.step_succ_le_step (ν.minpoly_nat_degree_le_of_size hG hq)
  have hsub : complex_coeff_set q ⊆ insert 0 (Set.range fun j : Fin (q.natDegree + 1) => q.coeff j) := by
    rintro _ ⟨k, rfl⟩
    by_cases hk : k ≤ q.natDegree
    · exact Set.mem_insert_of_mem _ ⟨⟨k, by omega⟩, rfl⟩
    · exact Set.mem_insert_iff.2 (Or.inl (coeff_eq_zero_of_natDegree_lt (not_le.1 hk)))
  exact (Set.encard_le_encard hsub).trans
    (hG.encard_insert_le_iterate 0 (hG.encard_range_le_iterate (hG.card_fin_le_iterate hd) _))

theorem WeightedRingFiltration.specialization_encard_le_iterate {q : R[X][Y]} (hq : ν.energy_gap_le_perturbed_norm_sq.size q ≤ G^[i] b) :
    (specialization_set q).encard ≤ (G^[i + 5] b : ℕ) := by
  have hd : q.natDegree + 2 ≤ G^[i + 3] b := by
    have h₁ := hG.step_succ_le_step (hG.step_succ_le_step (ν.map_pow_and_aeval_of_map_mul_right.minpoly_nat_degree_le_of_size hG hq))
    exact hG.up (by omega) (by omega)
  have hsub : specialization_set q ⊆ ⋃ j : Fin (q.natDegree + 2), complex_coeff_set (q.coeff j) := by
    rintro _ ⟨⟨k, j⟩, rfl⟩
    by_cases hj : j ≤ q.natDegree
    · exact Set.mem_iUnion.2 ⟨⟨j, by omega⟩, k, rfl⟩
    · refine Set.mem_iUnion.2 ⟨⟨q.natDegree + 1, by omega⟩, 0, ?_⟩
      simp only [coeff_eq_zero_of_natDegree_lt (not_le.1 hj),
        coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self q.natDegree), coeff_zero]
  have hU : ∀ j : Fin (q.natDegree + 2), (complex_coeff_set (q.coeff (j : ℕ))).encard ≤ (G^[i + 3] b : ℕ) :=
    fun j => ν.encard_complex_coeff_set_le hG (ν.map_pow_and_aeval_of_map_mul_right.exp_bound_of_scale_separation hG hq j)
  exact (Set.encard_le_encard hsub).trans
    (hG.encard_le_iterate_of_le (hG.encard_union_le_iterate (hG.card_fin_le_iterate hd) hU) (by omega))

end w_arith.scalar_extension_condition_1

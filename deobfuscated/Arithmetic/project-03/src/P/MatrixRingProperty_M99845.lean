module
public import P.AddLePowAddSucc_M85490

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open Matrix Finset

variable {R : Type} [CommRing R] {n s : ℕ}

theorem subset_index_embedding_strict_mono (I : Fin (n.choose s)) : StrictMono (subset_index_embedding n s I) := by
  unfold subset_index_embedding
  exact (Finset.orderEmbOfFin _ _).strictMono

theorem range_subset_index_embedding (I : Fin (n.choose s)) :
    Set.range (subset_index_embedding n s I) = (((subsets_equiv_fin_choose n s).symm I).1 : Set (Fin n)) := by
  unfold subset_index_embedding
  exact Finset.range_orderEmbOfFin _ _

theorem det_mul_eq_sum_choices (A : Matrix (Fin s) (Fin n) R) (B : Matrix (Fin n) (Fin s) R) :
    (A * B).det = ∑ r : Fin s → Fin n, (∏ i, A i (r i)) * (B.submatrix r id).det := by
  rw [← det_transpose, transpose_mul, det_apply']
  simp only [mul_apply, transpose_apply, prod_univ_sum, Fintype.piFinset_univ, mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← det_transpose, det_apply', mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [transpose_apply, submatrix_apply, id, prod_mul_distrib]
  ring

theorem det_submatrix_eq_zero_of_not_injective (B : Matrix (Fin n) (Fin s) R)
    {r : Fin s → Fin n} (h : ¬ Function.Injective r) : (B.submatrix r id).det = 0 := by
  simp only [Function.Injective, not_forall] at h
  obtain ⟨i, j, hij, eva_108⟩ := h
  exact det_zero_of_row_eq eva_108 (by funext k; simp [hij])

theorem sum_perm_mul_det_submatrix (A : Matrix (Fin s) (Fin n) R) (B : Matrix (Fin n) (Fin s) R)
    (f : Fin s → Fin n) :
    ∑ σ : Equiv.Perm (Fin s), (∏ i, A i (f (σ i))) * (B.submatrix (f ∘ σ) id).det =
      (A.submatrix id f).det * (B.submatrix f id).det := by
  have hs : ∀ σ : Equiv.Perm (Fin s), (B.submatrix (f ∘ σ) id).det =
      Equiv.Perm.sign σ * (B.submatrix f id).det := by
    intro σ
    rw [← det_permute σ (B.submatrix f id), submatrix_submatrix]
    rfl
  have hA : (A.submatrix id f).det =
      ∑ σ : Equiv.Perm (Fin s), ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, A i (f (σ i)) := by
    rw [← det_transpose, det_apply']
    rfl
  simp only [hs]
  rw [hA, sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  ring

theorem subset_embedding_perm_injective :
    Function.Injective (fun p : Fin (n.choose s) × Equiv.Perm (Fin s) => subset_index_embedding n s p.1 ∘ p.2) := by
  rintro ⟨I, σ⟩ ⟨J, τ⟩ h
  simp only at h
  have hr : Set.range (subset_index_embedding n s I) = Set.range (subset_index_embedding n s J) := by
    rw [← σ.surjective.range_comp (subset_index_embedding n s I), ← τ.surjective.range_comp (subset_index_embedding n s J), h]
  have hIJ : I = J := by
    apply (subsets_equiv_fin_choose n s).symm.injective
    rw [range_subset_index_embedding, range_subset_index_embedding] at hr
    exact Subtype.ext (by exact_mod_cast hr)
  subst hIJ
  have hst : σ = τ := by
    ext i
    have hi := congrFun h i
    simp only [Function.comp] at hi
    exact congrArg Fin.val ((subset_index_embedding_strict_mono I).injective hi)
  subst hst
  rfl

theorem exists_subset_embedding_perm {r : Fin s → Fin n} (hr : Function.Injective r) :
    ∃ p : Fin (n.choose s) × Equiv.Perm (Fin s), subset_index_embedding n s p.1 ∘ p.2 = r := by
  classical
  have hc : (Finset.univ.image r).card = s := by
    rw [card_image_of_injective _ hr, card_univ, Fintype.card_fin]
  obtain ⟨I, hI⟩ : ∃ I, (subsets_equiv_fin_choose n s).symm I = ⟨Finset.univ.image r, hc⟩ :=
    ⟨_, Equiv.symm_apply_apply _ _⟩
  have hmem : ∀ i, ∃ j, subset_index_embedding n s I j = r i := by
    intro i
    have hri : r i ∈ Set.range (subset_index_embedding n s I) := by
      rw [range_subset_index_embedding, hI]
      simp
    exact hri
  choose τ hτ using hmem
  have hτi : Function.Injective τ := by
    intro i j hij
    apply hr
    rw [← hτ i, ← hτ j, hij]
  exact ⟨(I, Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτi)), funext fun i => hτ i⟩

theorem det_mul_eq_sum_minors (A : Matrix (Fin s) (Fin n) R) (B : Matrix (Fin n) (Fin s) R) :
    (A * B).det = ∑ I : Fin (n.choose s),
      (A.submatrix id (subset_index_embedding n s I)).det * (B.submatrix (subset_index_embedding n s I) id).det := by
  rw [det_mul_eq_sum_choices]
  symm
  calc ∑ I : Fin (n.choose s),
        (A.submatrix id (subset_index_embedding n s I)).det * (B.submatrix (subset_index_embedding n s I) id).det
      = ∑ I : Fin (n.choose s), ∑ σ : Equiv.Perm (Fin s),
          (∏ i, A i ((subset_index_embedding n s I ∘ σ) i)) * (B.submatrix (subset_index_embedding n s I ∘ σ) id).det := by
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [← sum_perm_mul_det_submatrix A B (subset_index_embedding n s I)]
        rfl
    _ = ∑ p : Fin (n.choose s) × Equiv.Perm (Fin s),
          (∏ i, A i ((subset_index_embedding n s p.1 ∘ p.2) i)) * (B.submatrix (subset_index_embedding n s p.1 ∘ p.2) id).det := by
        rw [Fintype.sum_prod_type]
    _ = ∑ r : Fin s → Fin n, (∏ i, A i (r i)) * (B.submatrix r id).det := by
        refine Fintype.sum_of_injective _ subset_embedding_perm_injective _ _ (fun r hr => ?_) (fun p => rfl)
        by_cases hi : Function.Injective r
        · obtain ⟨p, hp⟩ := exists_subset_embedding_perm hi
          exact absurd ⟨p, hp⟩ hr
        · rw [det_submatrix_eq_zero_of_not_injective B hi, mul_zero]

theorem compound_matrix_mul (M N : Matrix (Fin n) (Fin n) R) :
    compound_matrix s (M * N) = compound_matrix s M * compound_matrix s N := by
  ext I J
  simp only [compound_matrix, mul_apply]
  rw [submatrix_mul M N _ id _ Function.bijective_id, det_mul_eq_sum_minors]
  simp only [submatrix_submatrix, Function.comp_id, Function.id_comp]

theorem compound_matrix_one : compound_matrix s (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  classical
  ext I J
  simp only [compound_matrix]
  by_cases h : I = J
  · subst h
    have h1 : (1 : Matrix (Fin n) (Fin n) R).submatrix (subset_index_embedding n s I) (subset_index_embedding n s I) = 1 := by
      ext a b
      simp [one_apply, (subset_index_embedding_strict_mono I).injective.eq_iff]
    rw [h1, det_one, one_apply_eq]
  · rw [one_apply_ne h]
    have hsub : ¬ Set.range (subset_index_embedding n s I) ⊆ Set.range (subset_index_embedding n s J) := by
      intro hs
      rw [range_subset_index_embedding, range_subset_index_embedding, Finset.coe_subset] at hs
      apply h
      apply (subsets_equiv_fin_choose n s).symm.injective
      exact Subtype.ext (Finset.eq_of_subset_of_card_le hs
        (((subsets_equiv_fin_choose n s).symm J).2.trans ((subsets_equiv_fin_choose n s).symm I).2.symm).le)
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Set.not_subset.mp hsub
    apply det_eq_zero_of_row_eq_zero a
    intro b
    simp only [submatrix_apply]
    exact one_apply_ne fun hab => ha ⟨b, hab.symm⟩

theorem plucker_coordinates_mul_vec (M : Matrix (Fin n) (Fin n) R) (u : Fin s → Fin n → R) :
    plucker_coordinates (fun b => M *ᵥ u b) = compound_matrix s M *ᵥ plucker_coordinates u := by
  funext I
  have key : plucker_coordinates (fun b => M *ᵥ u b) I =
      (M.submatrix (subset_index_embedding n s I) id * Matrix.of fun i b => u b i).det := by
    simp only [plucker_coordinates]
    congr 1
  rw [key, det_mul_eq_sum_minors]
  simp only [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp only [compound_matrix, plucker_coordinates, submatrix_submatrix, Function.comp_id, Function.id_comp]
  rfl

theorem matrix_ring_property : absolute_value_height_condition_7 := fun _ _ _ _ M N =>
  ⟨compound_matrix_mul M N, compound_matrix_one, fun u => plucker_coordinates_mul_vec M u⟩

end w_arith.Roth_1.Subspace_1

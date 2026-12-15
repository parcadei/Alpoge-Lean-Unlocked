import P.FinitePlaceMatrixBound_M47764

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Matrix
open scoped Classical

namespace finite_place_bordered_matrix_factorization

theorem rel_index_prod {G G' : Type*} [AddGroup G] [AddGroup G'] (H K : AddSubgroup G)
    (H' K' : AddSubgroup G') :
    (H.prod H').relIndex (K.prod K') = H.relIndex K * H'.relIndex K' := by
  let f : (K.prod K') →+ K × K' :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun p => ⟨⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩, rfl⟩
  have hc : (H.prod H').addSubgroupOf (K.prod K') =
      ((H.addSubgroupOf K).prod (H'.addSubgroupOf K')).comap f := by
    ext x
    simp [f, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_prod]
  rw [AddSubgroup.relIndex, AddSubgroup.relIndex, AddSubgroup.relIndex, hc,
    AddSubgroup.index_comap_of_surjective _ hf, AddSubgroup.index_prod]

def split_first_coord (F : Type) [Field F] (n : ℕ) : (Fin (n + 1) → F) ≃+ (Fin 1 → F) × (Fin n → F) where
  toFun a := (fun _ => a 0, Fin.tail a)
  invFun p := Fin.cons (p.1 0) p.2
  left_inv a := Fin.cons_self_tail a
  right_inv p := by
    ext i
    · simp [Subsingleton.elim i 0]
    · simp
  map_add' _ _ := rfl

variable {F : Type} [Field F] {n : ℕ}

theorem border_matrix_mul_vec_zero (d : F) (B : Matrix (Fin n) (Fin n) F) (a : Fin (n + 1) → F) :
    (border_matrix d B *ᵥ a) 0 = d * a 0 := by
  simp [border_matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem border_matrix_mul_vec_succ (d : F) (B : Matrix (Fin n) (Fin n) F) (a : Fin (n + 1) → F)
    (i : Fin n) : (border_matrix d B *ᵥ a) i.succ = (B *ᵥ Fin.tail a) i := by
  simp [border_matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.tail]

variable [NumberField F]

theorem finite_place_subgroup_succ (w : FinitePlace F) :
    finite_place_subgroup (n + 1) w = ((finite_place_subgroup 1 w).prod (finite_place_subgroup n w)).comap (split_first_coord F n) := by
  ext a
  rw [AddSubgroup.mem_comap, AddSubgroup.mem_prod]
  change (∀ k, w (a k) ≤ 1) ↔ (∀ _ : Fin 1, w (a 0) ≤ 1) ∧ ∀ k, w (Fin.tail a k) ≤ 1
  simp [Fin.forall_fin_succ, Fin.tail]

theorem local_matrix_lattice_border (w : FinitePlace F) (d : F)
    (B : Matrix (Fin n) (Fin n) F) :
    local_matrix_lattice w (border_matrix d B) =
      ((local_matrix_lattice w !![d]).prod (local_matrix_lattice w B)).comap (split_first_coord F n) := by
  ext a
  rw [AddSubgroup.mem_comap, AddSubgroup.mem_prod]
  change (∀ k, w ((border_matrix d B *ᵥ a) k) ≤ 1) ↔
    (∀ k, w ((!![d] *ᵥ fun _ : Fin 1 => a 0) k) ≤ 1) ∧ ∀ k, w ((B *ᵥ Fin.tail a) k) ≤ 1
  simp only [Fin.forall_fin_succ, border_matrix_mul_vec_zero, border_matrix_mul_vec_succ]
  simp [Matrix.mulVec, dotProduct]

end finite_place_bordered_matrix_factorization

theorem finite_place_index_block_diag : finite_place_bordered_matrix_factorization := by
  intro F _ _ n w d B
  unfold finite_place_matrix_bound
  change (finite_place_subgroup (n + 1) w).relIndex (local_matrix_lattice w (border_matrix d B)) =
    (finite_place_subgroup 1 w).relIndex (local_matrix_lattice w !![d]) * (finite_place_subgroup n w).relIndex (local_matrix_lattice w B)
  rw [finite_place_bordered_matrix_factorization.finite_place_subgroup_succ, finite_place_bordered_matrix_factorization.local_matrix_lattice_border,
    AddSubgroup.comap_equiv_eq_map_symm, AddSubgroup.comap_equiv_eq_map_symm,
    AddSubgroup.relIndex_map_map_of_injective _ _ (finite_place_bordered_matrix_factorization.split_first_coord F n).symm.injective,
    finite_place_bordered_matrix_factorization.rel_index_prod]

end w_arith.FixedDegree_1

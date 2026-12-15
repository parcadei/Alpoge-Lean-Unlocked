module

public import P.MemBotOfEmptyVariables_M47759

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102
universe u

open Classical in
def reindex_matrix (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) : Matrix κ ι R :=
  fun k i => if i = f k then 1 else 0
theorem map_reindex_matrix {R S : Type} [CommRing R] [CommRing S] {ι κ : Type} (φ : R →+* S) (f : κ → ι) :
    (reindex_matrix R f).map φ = reindex_matrix S f := modular_condition_map φ f
theorem row_selection_mul {R : Type} [CommRing R] {ι κ μ : Type} [Fintype ι] (f : κ → ι)
    (t : Matrix ι μ R) :
    reindex_matrix R f * t = t.submatrix f id := by
  classical
  ext k m
  simp [reindex_matrix, Matrix.mul_apply]
theorem reindex_mul_transpose {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [DecidableEq κ]
    {f : κ → ι}
    (hf : Function.Injective f) : reindex_matrix R f * (reindex_matrix R f).transpose = 1 := by
  ext k k'
  simp [row_selection_mul, reindex_matrix, Matrix.one_apply, hf.eq_iff]
theorem reindex_transpose_mul_self (R : Type) [CommRing R] (ι J : Type) [Fintype ι] [Fintype J]
    [DecidableEq (ι × J)] :
    ∑ j : J, (reindex_matrix R fun i : ι => (i, j)).transpose * reindex_matrix R (fun i : ι => (i, j)) = 1 := by
  classical
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.sum_apply, Matrix.mul_apply, reindex_matrix, Matrix.one_apply, ite_and]
theorem sum_transpose_reindex_mul_reindex (R : Type) [CommRing R] (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∑ j : ι, (reindex_matrix R fun _ : Unit => j).transpose * reindex_matrix R (fun _ : Unit => j) = 1 := by
  ext a c
  simp [Matrix.sum_apply, Matrix.mul_apply, reindex_matrix, Matrix.one_apply]

section AdmissibleSubobjectAction
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W]
  {ι κ μ : Type} [Fintype ι] [Fintype κ]
omit [Fintype κ] in
theorem reindex_matrix_action (f : κ → ι) (x : ι → W) : arithmeticAction_1 W (reindex_matrix R f) x = fun k => x (f k) :=
  action_select_eq_comp f x
end AdmissibleSubobjectAction

namespace int_102.Sub
variable {R : Type} [CommRing R] {M : int_102.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem mem_finset_inf_iff {J : Type} {s : Finset J} {A : J → M.Sub ι} {x} :
    x ∈ (s.inf A).1 ↔ ∀ j ∈ s, x ∈ (A j).1 := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.inf_empty]; exact iff_of_true (subfield_condition_top _) (by simp)
  | cons a s ha ih => rw [Finset.inf_cons, mem_inf_iff_1, ih]; simp

theorem map_comap_le_1 (t : Matrix κ ι R) (B : M.Sub κ) : (B.exi_108 t).map t ≤ B :=
  (map_comap_galois_connection t).l_u_le B
theorem le_comap_map_1 (t : Matrix κ ι R) (A : M.Sub ι) : A ≤ (A.map t).exi_108 t :=
  (map_comap_galois_connection t).le_u_l A
theorem map_inf_le_1 (t : Matrix κ ι R) (A B : M.Sub ι) : (A ⊓ B).map t ≤ A.map t ⊓ B.map t :=
  le_inf (map_monomial_1 t inf_le_left) (map_monomial_1 t inf_le_right)
theorem map_smul_le (c : R) (t : Matrix κ ι R) (A : M.Sub ι) : A.map (c • t) ≤ A.map t := by
  rw [subobject_le_iff]; rintro _ ⟨x, hx, rfl⟩
  exact variable_pow_eq_sum_iff_map.2 ⟨c • x, A.1.smul_mem c hx, by rw [matrix_action_smul, map_smul]⟩
theorem map_bot_of_left_inverse [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) :
    exi_108 t (⊥ : M.Sub κ) = ⊥ := by
  refine le_antisymm (subobject_le_iff.2 fun x hx => ?_) bot_le
  rw [mem_matrix_preimage_iff, mem_bot_of_empty_variables] at hx
  rw [mem_bot_of_empty_variables, ← one_matrix_action (R := R) (W := M.W) x, ← h, matrix_mul_action_eq_comp_apply, hx, map_zero]
theorem map_top_of_right_inverse [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1) :
    (⊤ : M.Sub ι).map t = ⊤ := by
  refine le_antisymm le_top (subobject_le_iff.2 fun y _ => ?_)
  exact variable_pow_eq_sum_iff_map.2 ⟨arithmeticAction_1 M.W s y, subfield_condition_top _, by rw [matrix_action_comp_1, h, one_matrix_action]⟩
theorem matrix_kernel_intersection_formula [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R}
    (h : s * t = 1)
    (A : M.Sub ι) : A.map t = exi_108 (1 - t * s) ⊥ ⊓ A.exi_108 s := by
  apply ext_apply_of_mem; intro y
  rw [mem_inf_iff_1, mem_matrix_preimage_iff, mem_matrix_preimage_iff, mem_bot_of_empty_variables, variable_pow_eq_sum_iff_map, matrix_action_sub, one_matrix_action, matrix_mul_action_eq_comp_apply, sub_eq_zero]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have e : arithmeticAction_1 M.W s (arithmeticAction_1 M.W t x) = x := by rw [matrix_action_comp_1, h, one_matrix_action]
    exact ⟨by rw [e], by rw [e]; exact hx⟩
  · rintro ⟨e, hs⟩
    exact ⟨_, hs, e.symm⟩

theorem mem_reindex_comap_iff {f : κ → ι} {B : M.Sub κ} {x} :
    x ∈ (B.exi_108 (reindex_matrix R f)).1 ↔ (fun k => x (f k)) ∈ B.1 :=
  mem_selection_preimage_iff

theorem map_pow_le_pow_1 (t : Matrix κ ι R) (U : M.Sub Unit) : (pow ι U).map t ≤ pow κ U := by
  rw [subobject_le_iff]; intro y hy
  obtain ⟨x, hx, rfl⟩ := variable_pow_eq_sum_iff_map.1 hy
  rw [aeval_mem_submodule_pow] at hx ⊢; intro k
  have e : (fun _ : Unit => arithmeticAction_1 M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext u; simp [binary_map_apply_eq_sum, Finset.sum_apply]
  rw [e]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hx i)
theorem map_id_pow [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1)
    (U : M.Sub Unit) :
    (pow ι U).map t = pow κ U := by
  refine le_antisymm (map_pow_le_pow_1 t U) ?_
  calc pow κ U = ((pow κ U).map s).map t := by rw [ring_map_comp_compatible, h, map_one_1]
    _ ≤ (pow ι U).map t := map_monomial_1 t (map_pow_le_pow_1   s U)
theorem pow_unit_1 (U : M.Sub Unit) : pow Unit U = U :=
  ext_apply_of_mem fun x => by rw [aeval_mem_submodule_pow]; exact ⟨fun h => h (), fun h _ => h⟩
theorem map_sum_index_block_diagonal {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ ι R)
    (t' : Matrix κ' ι' R)
    (A : M.Sub ι) (A' : M.Sub ι') :
    (A.sum_index_submodule A').map (Matrix.fromBlocks t 0 0 t') = (A.map t).sum_index_submodule (A'.map t') := by
  apply ext_apply_of_mem; intro y
  simp only [variable_pow_eq_sum_iff_map, mem_sum_index_submodule_iff, matrix_action_from_blocks, zero_matrix_action, add_zero, zero_add]
  constructor
  · rintro ⟨x, ⟨hl, hr⟩, rfl⟩
    exact ⟨⟨_, hl, rfl⟩, ⟨_, hr, rfl⟩⟩
  · rintro ⟨⟨a, ha, complex_linear_part_basis⟩, ⟨b, hb, antilinear_part_eq⟩⟩
    exact ⟨Sum.elim a b, ⟨ha, hb⟩, by ext (i | i); exacts [congrFun complex_linear_part_basis i, congrFun antilinear_part_eq i]⟩
theorem map_sum_index_from_cols {ι' : Type} [Fintype ι'] (t : Matrix κ ι R) (t' : Matrix κ ι' R)
    (A : M.Sub ι) (A' : M.Sub ι') :
    (A.sum_index_submodule A').map (Matrix.fromCols t t') = A.map t ⊔ A'.map t' := by
  apply ext_apply_of_mem; intro w
  simp only [variable_pow_eq_sum_iff_map, mem_sum_index_submodule_iff, mem_adjoin_inv_iff_mul_pow_mem, arithmetic_action_from_cols]
  constructor
  · rintro ⟨x, ⟨hl, hr⟩, rfl⟩
    exact ⟨_, ⟨_, hl, rfl⟩, _, ⟨_, hr, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨Sum.elim a b, ⟨ha, hb⟩, rfl⟩
theorem coordinate_inf_eq {J : Type} [Fintype J] (A : J → M.Sub ι) :
    wei_100 A = Finset.univ.inf fun j => (A j).exi_108 (reindex_matrix R fun i => (i, j)) :=
  coordinate_product_eq_inf A
theorem inf_matrix_bounds_le [DecidableEq κ] {J : Type} [Fintype J] (P : J → Matrix ι κ R)
    (I : J → Matrix κ ι R)
    (h : ∑ j, I j * P j = 1) {A : J → M.Sub ι} {B : M.Sub κ} (hA : ∀ j, (A j).map (I j) ≤ B) :
    (Finset.univ.inf fun j => (A j).exi_108 (P j)) ≤ B := by
  rw [subobject_le_iff]; intro x hx
  rw [mem_finset_inf_iff] at hx
  have key : arithmeticAction_1 M.W (∑ j, I j * P j) x = ∑ j, arithmeticAction_1 M.W (I j * P j) x :=
    map_sum (AddMonoidHom.mk' (fun t : Matrix κ κ R => arithmeticAction_1 M.W t x) (witt_action_add · · x)) _ _
  rw [← one_matrix_action (R := R) (W := M.W) x, ← h, key]
  exact B.1.sum_mem fun j _ => subobject_le_iff.1 (hA j) _
    (variable_pow_eq_sum_iff_map.2 ⟨_, mem_matrix_preimage_iff.1 (hx j (Finset.mem_univ j)), (matrix_mul_action_eq_comp_apply _ _ _).symm⟩)
theorem map_transpose_le_coordinate_product {J : Type} [Fintype J] (A : J → M.Sub ι) (j : J) :
    (A j).map (reindex_matrix R fun i => (i, j)).transpose ≤ wei_100 A := by
  rw [subobject_le_iff]; intro y hy
  obtain ⟨x, hx, rfl⟩ := variable_pow_eq_sum_iff_map.1 hy
  rw [mem_weighted_product_iff]; intro j'
  by_cases hj : j' = j
  · subst hj; convert hx using 1; funext i; classical simp [binary_map_apply_eq_sum, reindex_matrix]
  · convert (A j').1.zero_mem using 1; funext i; simp [binary_map_apply_eq_sum, reindex_matrix, hj]
theorem matrix_map_inf (U : ι → M.Sub Unit) (j : ι) : (U j).map (reindex_matrix R fun _ => j).transpose ≤
    Finset.univ.inf fun j' => (U j').exi_108 (reindex_matrix R fun _ => j') := by
  rw [subobject_le_iff]; intro y hy
  obtain ⟨x, hx, rfl⟩ := variable_pow_eq_sum_iff_map.1 hy
  rw [mem_finset_inf_iff]; intro j' _
  rw [mem_reindex_comap_iff]
  by_cases hj : j' = j
  · subst hj; convert hx using 1; funext u; simp [binary_map_apply_eq_sum, reindex_matrix]
  · convert (U j').1.zero_mem using 1; funext u; simp [binary_map_apply_eq_sum, reindex_matrix, hj]
end int_102.Sub

end Ari_102

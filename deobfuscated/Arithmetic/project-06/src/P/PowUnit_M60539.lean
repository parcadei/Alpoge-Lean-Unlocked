module

public import P.MemBotOfEmptyVariables_M47759

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102
universe u

open Classical in
def reindex_matrix (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) : Matrix κ ι R := fun k i => if i = f k then 1 else 0
theorem map_reindex_matrix {R S : Type} [CommRing R] [CommRing S] {ι κ : Type} (φ : R →+* S) (f : κ → ι) :
    (reindex_matrix R f).map φ = reindex_matrix S f := by
  ext k i; simp only [reindex_matrix, Matrix.map_apply]; split_ifs <;> simp
theorem row_selection_mul {R : Type} [CommRing R] {ι κ μ : Type} [Fintype ι] (f : κ → ι) (t : Matrix ι μ R) :
    reindex_matrix R f * t = t.submatrix f id := by
  classical
  ext k m; simp [reindex_matrix, Matrix.mul_apply]
theorem reindex_mul_transpose {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [DecidableEq κ] {f : κ → ι}
    (hf : Function.Injective f) : reindex_matrix R f * (reindex_matrix R f).transpose = 1 := by
  ext k m; simp [row_selection_mul, reindex_matrix, Matrix.one_apply, hf.eq_iff]
theorem reindex_transpose_mul_self (R : Type) [CommRing R] (ι J : Type) [Fintype ι] [Fintype J] [DecidableEq (ι × J)] :
    ∑ j : J, (reindex_matrix R fun i : ι => (i, j)).transpose * reindex_matrix R (fun i : ι => (i, j)) = 1 := by
  classical
  ext ⟨i, j⟩ ⟨i', j'⟩
  by_cases hi : i = i' <;> by_cases hj : j = j' <;>
    simp [Matrix.sum_apply, Matrix.mul_apply, reindex_matrix, Matrix.one_apply, ite_and, hi, hj, @eq_comm _ i', @eq_comm _ j']
theorem sum_transpose_reindex_mul_reindex (R : Type) [CommRing R] (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∑ j : ι, (reindex_matrix R fun _ : Unit => j).transpose * reindex_matrix R (fun _ : Unit => j) = 1 := by
  ext i i'
  simp [Matrix.sum_apply, Matrix.mul_apply, reindex_matrix, Matrix.one_apply, @eq_comm _ i']

section AdmissibleSubobjectAction
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W]
  {ι κ μ : Type} [Fintype ι] [Fintype κ]
omit [Fintype κ] in
theorem reindex_matrix_action (f : κ → ι) (x : ι → W) : arithmeticAction_1 W (reindex_matrix R f) x = fun k => x (f k) := by
  classical
  funext k; simp [binary_map_apply_eq_sum, reindex_matrix]
end AdmissibleSubobjectAction

namespace int_102.Sub
variable {R : Type} [CommRing R] {M : int_102.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem mem_finset_inf_iff {J : Type} {s : Finset J} {A : J → M.Sub ι} {x} :
    x ∈ (s.inf A).1 ↔ ∀ j ∈ s, x ∈ (A j).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mem_top x
  | insert j s hj ih => simp [Finset.inf_insert, mem_inf_iff_1, ih]

theorem map_comap_le_1 (t : Matrix κ ι R) (B : M.Sub κ) : (B.exi_108 t).map t ≤ B := map_le_iff_le_comap_1.2 le_rfl
theorem le_comap_map_1 (t : Matrix κ ι R) (A : M.Sub ι) : A ≤ (A.map t).exi_108 t := map_le_iff_le_comap_1.1 le_rfl
theorem map_inf_le_1 (t : Matrix κ ι R) (A B : M.Sub ι) : (A ⊓ B).map t ≤ A.map t ⊓ B.map t :=
  le_inf (map_monomial_1 t inf_le_left) (map_monomial_1 t inf_le_right)
theorem map_smul_le (c : R) (t : Matrix κ ι R) (A : M.Sub ι) : A.map (c • t) ≤ A.map t := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨c • x, A.1.smul_mem c hx, by rw [matrix_action_smul, map_smul]⟩
theorem map_bot_of_left_inverse [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) :
    exi_108 t (⊥ : M.Sub κ) = ⊥ :=
  le_bot_iff.1 fun x hx => mem_bot_of_empty_variables.2 <| by
    rw [← one_matrix_action (R := R) x, ← h, matrix_mul_action_eq_comp_apply, mem_bot_of_empty_variables.1 (mem_matrix_preimage_iff.1 hx), LinearMap.map_zero]
theorem map_top_of_right_inverse [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1) :
    (⊤ : M.Sub ι).map t = ⊤ :=
  top_le_iff.1 fun y _ => ⟨arithmeticAction_1 M.W s y, subfield_condition_top _, by rw [← matrix_mul_action_eq_comp_apply, h, one_matrix_action]⟩
theorem matrix_kernel_intersection_formula [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (A : M.Sub ι) : A.map t = exi_108 (1 - t * s) ⊥ ⊓ A.exi_108 s := by
  refine ext_apply_of_mem fun y => ?_
  simp only [variable_pow_eq_sum_iff_map, mem_inf_iff_1, mem_matrix_preimage_iff, mem_bot_of_empty_variables, matrix_action_sub, one_matrix_action, matrix_mul_action_eq_comp_apply, sub_eq_zero]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← matrix_mul_action_eq_comp_apply s, h, one_matrix_action]
    exact ⟨rfl, hx⟩
  · exact fun ⟨h₁, h₂⟩ => ⟨_, h₂, h₁.symm⟩

theorem mem_reindex_comap_iff {f : κ → ι} {B : M.Sub κ} {x} :
    x ∈ (B.exi_108 (reindex_matrix R f)).1 ↔ (fun k => x (f k)) ∈ B.1 := by rw [mem_matrix_preimage_iff, reindex_matrix_action]

theorem map_pow_le_pow_1 (t : Matrix κ ι R) (U : M.Sub Unit) : (pow ι U).map t ≤ pow κ U := by
  rintro _ ⟨x, hx, rfl⟩
  refine aeval_mem_submodule_pow.2 fun k => ?_
  have : (fun _ : Unit => arithmeticAction_1 M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext; simp [binary_map_apply_eq_sum]
  rw [this]
  exact U.1.sum_mem fun i _ => U.1.smul_mem _ (aeval_mem_submodule_pow.1 hx i)
theorem map_id_pow [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1) (U : M.Sub Unit) :
    (pow ι U).map t = pow κ U :=
  le_antisymm (map_pow_le_pow_1 t U) <| by
    rw [← map_one_1 (pow κ U), ← h, ← ring_map_comp_compatible]
    exact map_monomial_1 t (map_pow_le_pow_1 s U)
theorem pow_unit_1 (U : M.Sub Unit) : pow Unit U = U :=
  ext_apply_of_mem fun x => by rw [aeval_mem_submodule_pow]; exact ⟨fun h => h (), fun h _ => h⟩
theorem map_sum_index_block_diagonal {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ ι R) (t' : Matrix κ' ι' R)
    (A : M.Sub ι) (A' : M.Sub ι') :
    (A.sum_index_submodule A').map (Matrix.fromBlocks t 0 0 t') = (A.map t).sum_index_submodule (A'.map t') := by
  refine ext_apply_of_mem fun y => ?_
  simp only [variable_pow_eq_sum_iff_map, mem_sum_index_submodule_iff, matrix_action_from_blocks, zero_matrix_action, add_zero, zero_add]
  constructor
  · rintro ⟨x, ⟨h, h'⟩, rfl⟩
    exact ⟨⟨_, h, rfl⟩, _, h', rfl⟩
  · rintro ⟨⟨a, ha, e⟩, a', ha', e'⟩
    refine ⟨Sum.elim a a', ⟨ha, ha'⟩, ?_⟩
    funext k
    cases k
    exacts [congrFun e _, congrFun e' _]
theorem map_sum_index_from_cols {ι' : Type} [Fintype ι'] (t : Matrix κ ι R) (t' : Matrix κ ι' R)
    (A : M.Sub ι) (A' : M.Sub ι') : (A.sum_index_submodule A').map (Matrix.fromCols t t') = A.map t ⊔ A'.map t' := by
  refine ext_apply_of_mem fun y => ?_
  simp only [variable_pow_eq_sum_iff_map, mem_sum_index_submodule_iff, mem_adjoin_inv_iff_mul_pow_mem, arithmetic_action_from_cols]
  constructor
  · rintro ⟨x, ⟨h, h'⟩, rfl⟩
    exact ⟨_, ⟨_, h, rfl⟩, _, ⟨_, h', rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨a', ha', rfl⟩, rfl⟩
    exact ⟨Sum.elim a a', ⟨ha, ha'⟩, rfl⟩
theorem coordinate_inf_eq {J : Type} [Fintype J] (A : J → M.Sub ι) :
    wei_100 A = Finset.univ.inf fun j => (A j).exi_108 (reindex_matrix R fun i => (i, j)) :=
  ext_apply_of_mem fun x => by simp only [mem_weighted_product_iff, mem_finset_inf_iff, mem_matrix_preimage_iff, Finset.mem_univ, forall_true_left, reindex_matrix_action]
theorem inf_matrix_bounds_le [DecidableEq κ] {J : Type} [Fintype J] (P : J → Matrix ι κ R) (I : J → Matrix κ ι R)
    (h : ∑ j, I j * P j = 1) {A : J → M.Sub ι} {B : M.Sub κ} (hA : ∀ j, (A j).map (I j) ≤ B) :
    (Finset.univ.inf fun j => (A j).exi_108 (P j)) ≤ B := by
  intro x hx
  have hsum : ∀ s : Finset J, arithmeticAction_1 M.W (∑ j ∈ s, I j * P j) x = ∑ j ∈ s, arithmeticAction_1 M.W (I j) (arithmeticAction_1 M.W (P j) x) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp [zero_matrix_action]
    | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, witt_action_add, matrix_mul_action_eq_comp_apply, ih]
  rw [← one_matrix_action (R := R) x, ← h, hsum]
  exact B.1.sum_mem fun j hj => hA j ⟨_, mem_finset_inf_iff.1 hx j hj, rfl⟩
theorem map_transpose_le_coordinate_product {J : Type} [Fintype J] (A : J → M.Sub ι) (j : J) :
    (A j).map (reindex_matrix R fun i => (i, j)).transpose ≤ wei_100 A := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  refine mem_weighted_product_iff.2 fun j' => ?_
  by_cases h : j' = j
  · simpa [binary_map_apply_eq_sum, reindex_matrix, h] using hx
  · simp only [binary_map_apply_eq_sum, reindex_matrix, Matrix.transpose_apply, Prod.mk.injEq, h, and_false, ite_false, zero_smul,
      Finset.sum_const_zero]
    exact (A j').1.zero_mem
theorem matrix_map_inf (U : ι → M.Sub Unit) (j : ι) : (U j).map (reindex_matrix R fun _ => j).transpose ≤
    Finset.univ.inf fun j' => (U j').exi_108 (reindex_matrix R fun _ => j') := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  refine mem_finset_inf_iff.2 fun j' _ => mem_reindex_comap_iff.2 ?_
  by_cases h : j' = j
  · simpa [binary_map_apply_eq_sum, reindex_matrix, h] using hx
  · simp only [binary_map_apply_eq_sum, reindex_matrix, Matrix.transpose_apply, h, ite_false, zero_smul, Finset.sum_const_zero]
    exact (U j').1.zero_mem
end int_102.Sub

end Ari_102

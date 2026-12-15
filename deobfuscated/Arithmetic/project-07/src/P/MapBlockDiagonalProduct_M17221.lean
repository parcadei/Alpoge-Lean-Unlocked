module

public import P.RatioMultiplierMono_M87874

@[expose] public section

open scoped BigOperators Kronecker
noncomputable section
namespace Ari_102.ProjectiveMatrix
open int_102 int_102.Sub Fin_101
universe u

section Blocks
variable {R : Type} [CommRing R] {ι κ J J' : Type} [Fintype ι] [Fintype κ] [Fintype J] [Fintype J']

omit [Fintype κ] in
theorem block_diagonal_action_apply {W : Type u} [AddCommGroup W] [Module R W] [DecidableEq J] (t : Matrix κ ι R)
    (x : ι × J → W) (j : J) :
    (fun k => arithmeticAction_1 W (Matrix.blockDiagonal fun _ : J => t) x (k, j)) = arithmeticAction_1 W t fun i => x (i, j) := by
  funext k
  simp [binary_map_apply_eq_sum, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]

theorem map_block_diagonal_product {M : int_102.{u} R} [DecidableEq J] (t : Matrix κ ι R) (A : J → M.Sub ι) :
    (Sub.wei_100 A).map (Matrix.blockDiagonal fun _ : J => t) = Sub.wei_100 fun j => (A j).map t := by
  refine Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact mem_weighted_product_iff.2 fun j => ⟨_, mem_weighted_product_iff.1 hx j, (block_diagonal_action_apply t x j).symm⟩
  · choose x hx e using fun j => variable_pow_eq_sum_iff_map.1 (mem_weighted_product_iff.1 hy j)
    exact ⟨fun p => x p.2 p.1, mem_weighted_product_iff.2 hx, funext fun p =>
      (congrFun (block_diagonal_action_apply t (fun p => x p.2 p.1) p.2) p.1).trans (congrFun (e p.2) p.1)⟩

theorem map_kronecker_product_le_product {M : int_102.{u} R} [DecidableEq ι] (P : Matrix J' J R) (A : M.Sub ι) :
    (Sub.wei_100 fun _ : J => A).map ((1 : Matrix ι ι R) ⊗ₖ P) ≤ Sub.wei_100 fun _ : J' => A := by
  rintro _ ⟨x, hx, rfl⟩
  refine mem_weighted_product_iff.2 fun j' => ?_
  have e : (fun i => arithmeticAction_1 M.W ((1 : Matrix ι ι R) ⊗ₖ P) x (i, j')) = ∑ j, P j' j • fun i => x (i, j) := by
    funext i
    simp [binary_map_apply_eq_sum, Fintype.sum_prod_type, Matrix.one_apply]
  rw [e]
  exact A.1.sum_mem fun j _ => A.1.smul_mem _ (mem_weighted_product_iff.1 hx j)

theorem map_kronecker_product_eq_product {M : int_102.{u} R} [DecidableEq ι] [DecidableEq J'] {P : Matrix J' J R} {Q : Matrix J J' R}
    (h : P * Q = 1) (A : M.Sub ι) :
    (Sub.wei_100 fun _ : J => A).map ((1 : Matrix ι ι R) ⊗ₖ P) = Sub.wei_100 fun _ : J' => A := by
  refine le_antisymm (map_kronecker_product_le_product P A) ?_
  rw [← Sub.map_one_1 (Sub.wei_100 fun _ : J' => A), ← Matrix.one_kronecker_one, ← h]
  nth_rw 1 [← Matrix.mul_one (1 : Matrix ι ι R)]
  rw [Matrix.mul_kronecker_mul, ← ring_map_comp_compatible]
  exact map_monomial_1 _ (map_kronecker_product_le_product Q A)

omit [Fintype κ] [Fintype J] in
theorem selected_approximation_error_le (f : κ → ι) (t : Matrix ι J R) : complexity_select_option R f * t = t.submatrix f id := row_selection_mul f t

omit [Fintype ι] [Fintype J] in
theorem mul_reindex_matrix (t : Matrix J κ R) (e : κ ≃ ι) : t * complexity_select_option R e = t.submatrix id e.symm := by
  ext j i
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm i) (fun k _ h => ?_) (by simp)]
  · simp [complexity_select_option]
  · simp [complexity_select_option, ← e.symm_apply_eq, h.symm]

theorem ratio_multiplier_map_invariant {M : Fin_101.{u} R} [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (A : M.Sub ι) : eta_100 (A.map t : M.Sub κ) = eta_100 A := by
  rw [weight_eq_map_add_inf_ker t A, map_bot_of_left_inverse h, inf_bot_eq, bottom_weight_eq_zero, add_zero]

theorem rank_select_option {M : Fin_101.{u} R} (e : κ ≃ ι) (A : M.Sub ι) : eta_100 (A.map (complexity_select_option R e) : M.Sub κ) = eta_100 A := by
  classical
  refine ratio_multiplier_map_invariant (s := complexity_select_option R e.symm) ?_ A
  rw [selection_matrix_mul_1, e.self_comp_symm, selection_complexity_id]
end Blocks

section EquivariantDomainMap
variable {K F E : Type} [Field K] [Field F] [Field E] [Algebra K F] [Algebra K E]
  {n m m' ι κ : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m']

def restrict_scalars_matrix_1 (b : Module.Basis n K F) (t : Matrix κ ι F) : Matrix (κ × n) (ι × n) K :=
  Matrix.of fun k i => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2

theorem restrict_scalars_matrix_apply (b : Module.Basis n K F) (t : Matrix κ ι F) (k : κ × n) (i : ι × n) :
    restrict_scalars_matrix_1 b t k i = b.repr (t k.1 i.1 * b i.2) k.2 := Algebra.leftMulMatrix_eq_repr_mul _ _ _ _

theorem restrict_scalars_matrix_map (b : Module.Basis n K F) (t : Matrix κ ι K) :
    restrict_scalars_matrix_1 b (t.map (algebraMap K F)) = Matrix.blockDiagonal fun _ : n => t := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  simp [restrict_scalars_matrix_1, Matrix.blockDiagonal_apply, Matrix.algebraMap_matrix_apply]

variable [Fintype ι] [Fintype κ] {M : Fin_101.{u} K}

theorem restrict_scalars_matrix_change_basis [DecidableEq ι] [DecidableEq κ] (c : Module.Basis m K E) (c' : Module.Basis m' K E)
    (t : Matrix κ ι E) :
    restrict_scalars_matrix_1 c t = ((1 : Matrix κ κ K) ⊗ₖ c.toMatrix c') * restrict_scalars_matrix_1 c' t * ((1 : Matrix ι ι K) ⊗ₖ c'.toMatrix c) := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  have h := congrFun₂ (basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix c c' c c'
    (Algebra.lmul K E (t k i))) l l'
  simp only [Matrix.mul_apply] at h
  simpa [restrict_scalars_matrix_1, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Algebra.leftMulMatrix_apply] using h.symm

theorem restrict_scalars_rank_basis_independent (c : Module.Basis m K E) (c' : Module.Basis m' K E) (t : Matrix κ ι E) (A : M.Sub ι) :
    eta_100 (M := M) ((Sub.wei_100 fun _ : m => A).map (restrict_scalars_matrix_1 c t)) = eta_100 (M := M) ((Sub.wei_100 fun _ : m' => A).map (restrict_scalars_matrix_1 c' t)) := by
  classical
  rw [restrict_scalars_matrix_change_basis c c', ← ring_map_comp_compatible, ← ring_map_comp_compatible, map_kronecker_product_eq_product (Module.Basis.toMatrix_mul_toMatrix_flip c' c)]
  refine ratio_multiplier_map_invariant (s := (1 : Matrix κ κ K) ⊗ₖ c'.toMatrix c) ?_ _
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.one_kronecker_one]

theorem restrict_scalars_rank_tower [Algebra F E] [IsScalarTower K F E] (b : Module.Basis n K F) (d : Module.Basis m F E)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    eta_100 (M := M) ((Sub.wei_100 fun _ : n × m => A).map (restrict_scalars_matrix_1 (b.smulTower d) (t.map (algebraMap F E)))) =
      Fintype.card m * eta_100 (M := M) ((Sub.wei_100 fun _ : n => A).map (restrict_scalars_matrix_1 b t)) := by
  have hA : (Sub.wei_100 fun _ : n × m => A).map (complexity_select_option K (Equiv.prodAssoc ι n m)) =
      Sub.wei_100 fun _ : m => Sub.wei_100 fun _ : n => A := by
    refine Sub.ext fun y => mem_map_reindex_iff.trans ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact mem_weighted_product_iff.2 fun j => mem_weighted_product_iff.2 fun l => mem_weighted_product_iff.1 hx (l, j)
    · exact ⟨y ∘ (Equiv.prodAssoc ι n m).symm, mem_weighted_product_iff.2 fun p => mem_weighted_product_iff.1 (mem_weighted_product_iff.1 hy p.2) p.1, rfl⟩
  have ht : complexity_select_option K (Equiv.prodAssoc κ n m) * restrict_scalars_matrix_1 (b.smulTower d) (t.map (algebraMap F E)) =
      (Matrix.blockDiagonal fun _ : m => restrict_scalars_matrix_1 b t) * complexity_select_option K (Equiv.prodAssoc ι n m) := by
    rw [selected_approximation_error_le, mul_reindex_matrix]
    ext ⟨⟨k, l⟩, j⟩ ⟨i, l', j'⟩
    simp [restrict_scalars_matrix_1, Algebra.smulTower_leftMulMatrix_algebraMap, Matrix.blockDiagonal_apply]
  rw [← rank_select_option (Equiv.prodAssoc κ n m), ring_map_comp_compatible, ht, ← ring_map_comp_compatible, hA, map_block_diagonal_product, product_dimension_eq_sum]
  simp

theorem rank_restrict_scalars_bound (φ : F →ₐ[K] E) (b : Module.Basis n K F) (c : Module.Basis m K E)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    Fintype.card n * eta_100 (M := M) ((Sub.wei_100 fun _ : m => A).map (restrict_scalars_matrix_1 c (t.map φ))) =
      Fintype.card m * eta_100 (M := M) ((Sub.wei_100 fun _ : n => A).map (restrict_scalars_matrix_1 b t)) := by
  let _ : Algebra F E := φ.toAlgebra
  have : IsScalarTower K F E := .of_algHom φ
  have : Module.Finite K E := .of_basis c
  have : Module.Finite F E := .of_restrictScalars_finite K F E
  let d := Module.finBasis F E
  have card : Fintype.card m = Fintype.card n * Fintype.card (Fin (Module.finrank F E)) := by
    rw [← Fintype.card_prod, Fintype.card_congr (c.indexEquiv (b.smulTower d))]
  rw [restrict_scalars_rank_basis_independent c (b.smulTower d), card, Nat.cast_mul, mul_assoc]
  exact congrArg _ (restrict_scalars_rank_tower b d t A)

theorem map_restrict_scalars_eq_supremum (b : Module.Basis n K F) (t : Matrix κ ι F) (U : ι → M.Sub Unit) :
    (Sub.wei_100 fun _ : n => Sub.wei_100 U).map (restrict_scalars_matrix_1 b (Matrix.of fun k (p : Unit × ι) => t k p.2)) =
      (⨆ p : ι × n, Sub.homogeneous_gradient_estimate (fun r => restrict_scalars_matrix_1 b t r p) (U p.1) : M.Sub (κ × n)) := by
  have hU : (Sub.wei_100 fun p : ι × n => U p.1).map (complexity_select_option K (Equiv.prodAssoc Unit ι n)) =
      Sub.wei_100 fun _ : n => Sub.wei_100 U := by
    refine Sub.ext fun y => mem_map_reindex_iff.trans ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact mem_weighted_product_iff.2 fun l => mem_weighted_product_iff.2 fun i => mem_weighted_product_iff.1 hx (i, l)
    · exact ⟨y ∘ (Equiv.prodAssoc Unit ι n).symm, mem_weighted_product_iff.2 fun p => mem_weighted_product_iff.1 (mem_weighted_product_iff.1 hy p.2) p.1, rfl⟩
  rw [isup_column_images_eq_product_map, ← hU, ring_map_comp_compatible, mul_reindex_matrix]
  rfl
end EquivariantDomainMap

end Ari_102.ProjectiveMatrix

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
theorem block_diagonal_action_apply {W : Type u} [AddCommGroup W] [Module R W] [DecidableEq J]
    (t : Matrix κ ι R) (x : ι × J → W) (j : J) :
    (fun k => arithmeticAction_1 W (Matrix.blockDiagonal fun _ : J => t) x (k, j)) =
      arithmeticAction_1 W t fun i => x (i, j) := by
  funext k
  simp [binary_map_apply_eq_sum, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, ite_smul]

theorem map_block_diagonal_product {M : int_102.{u} R} [DecidableEq J] (t : Matrix κ ι R) (A : J → M.Sub ι) :
    (Sub.wei_100 A).map (Matrix.blockDiagonal fun _ : J => t) = Sub.wei_100 fun j => (A j).map t := by
  ext y
  simp only [variable_pow_eq_sum_iff_map, mem_weighted_product_iff]
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨x, hx, rfl⟩ j
    exact ⟨_, hx j, (block_diagonal_action_apply t x j).symm⟩
  choose x hx hxy using h
  exact ⟨fun p => x p.2 p.1, hx, funext fun ⟨k, j⟩ =>
    (congrFun (block_diagonal_action_apply t _ j) k).trans (congrFun (hxy j) k)⟩

theorem map_kronecker_product_le_product {M : int_102.{u} R} [DecidableEq ι] (P : Matrix J' J R) (A : M.Sub ι) :
    (Sub.wei_100 fun _ : J => A).map ((1 : Matrix ι ι R) ⊗ₖ P) ≤ Sub.wei_100 fun _ : J' => A := by
  refine map_le_iff_le_comap_2.2 fun x hx => mem_matrix_preimage_iff.2 (mem_weighted_product_iff.2 fun j' => ?_)
  convert Submodule.sum_mem _ (t := Finset.univ) fun j _ =>
    Submodule.smul_mem _ (P j' j) (mem_weighted_product_iff.1 hx j) using 1
  funext k
  simp [binary_map_apply_eq_sum, Fintype.sum_prod_type, Matrix.one_apply, ite_smul, Finset.sum_apply]

theorem map_kronecker_product_eq_product {M : int_102.{u} R} [DecidableEq ι] [DecidableEq J'] {P : Matrix J' J R}
    {Q : Matrix J J' R}
    (h : P * Q = 1) (A : M.Sub ι) :
    (Sub.wei_100 fun _ : J => A).map ((1 : Matrix ι ι R) ⊗ₖ P) = Sub.wei_100 fun _ : J' => A := by
  refine le_antisymm (map_kronecker_product_le_product P A) ?_
  have := map_monomial_1 ((1 : Matrix ι ι R) ⊗ₖ P) (map_kronecker_product_le_product Q A)
  rwa [ring_map_comp_compatible, ← Matrix.mul_kronecker_mul, Matrix.one_mul, h, Matrix.one_kronecker_one,
    Sub.map_one_1] at this

omit [Fintype κ] [Fintype J] in
theorem selected_approximation_error_le (f : κ → ι) (t : Matrix ι J R) : complexity_select_option R f * t = t.submatrix f id := by
  ext k j
  rw [Matrix.mul_apply, Finset.sum_eq_single (f k)] <;> simp +contextual [complexity_select_option]

omit [Fintype ι] [Fintype J] in
theorem mul_reindex_matrix (t : Matrix J κ R) (e : κ ≃ ι) : t * complexity_select_option R e = t.submatrix id e.symm := by
  ext j i
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm i)] <;>
    simp +contextual [complexity_select_option, Equiv.eq_symm_apply, eq_comm]

theorem ratio_multiplier_map_invariant {M : Fin_101.{u} R} [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R}
    (h : s * t = 1)
    (A : M.Sub ι) : eta_100 (A.map t : M.Sub κ) = eta_100 A := by
  rw [weight_eq_map_add_inf_ker t A, int_102.Sub.map_bot_of_left_inverse h, inf_bot_eq, bottom_weight_eq_zero, add_zero]

theorem rank_select_option {M : Fin_101.{u} R} (e : κ ≃ ι) (A : M.Sub ι) :
    eta_100 (A.map (complexity_select_option R e) : M.Sub κ) = eta_100 A := by
  classical
  exact ratio_multiplier_map_invariant (s := complexity_select_option R e.symm) (by rw [selection_matrix_mul_1, e.self_comp_symm, selection_complexity_id]) A
end Blocks

section Reindex
variable {R : Type} [CommRing R] {M : int_102.{u} R} {ι J J' : Type} [Fintype ι] [Fintype J] [Fintype J']

private theorem weighted_product_swap (B : J → J' → M.Sub ι) :
    (Sub.wei_100 fun p : J' × J => B p.2 p.1).map (complexity_select_option R (Equiv.prodAssoc ι J' J)) =
      Sub.wei_100 fun j => Sub.wei_100 fun j' => B j j' := by
  ext y
  simp only [mem_map_reindex_iff, mem_weighted_product_iff]
  refine ⟨?_, fun h => ⟨y ∘ (Equiv.prodAssoc ι J' J).symm, fun p => h p.2 p.1, by funext; simp⟩⟩
  rintro ⟨x, hx, rfl⟩ j j'
  exact hx (j', j)
end Reindex

section EquivariantDomainMap
variable {K F E : Type} [Field K] [Field F] [Field E] [Algebra K F] [Algebra K E]
  {n m m' ι κ : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype m']
  [DecidableEq m']

def restrict_scalars_matrix_1 (b : Module.Basis n K F) (t : Matrix κ ι F) : Matrix (κ × n) (ι × n) K :=
  Matrix.of fun k i => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2

theorem restrict_scalars_matrix_apply (b : Module.Basis n K F) (t : Matrix κ ι F) (k : κ × n) (i : ι × n) :
    restrict_scalars_matrix_1 b t k i = b.repr (t k.1 i.1 * b i.2) k.2 := by
  simp [restrict_scalars_matrix_1, Algebra.leftMulMatrix_eq_repr_mul]

theorem restrict_scalars_matrix_map (b : Module.Basis n K F) (t : Matrix κ ι K) :
    restrict_scalars_matrix_1 b (t.map (algebraMap K F)) = Matrix.blockDiagonal fun _ : n => t := by
  ext ⟨k, a⟩ ⟨i, c⟩
  by_cases hac : a = c <;>
    simp [restrict_scalars_matrix_apply, Matrix.blockDiagonal_apply, ← Algebra.smul_def, hac]

variable [Fintype ι] [Fintype κ] {M : Fin_101.{u} K}

theorem restrict_scalars_matrix_change_basis [DecidableEq ι] [DecidableEq κ] (c : Module.Basis m K E)
    (c' : Module.Basis m' K E) (t : Matrix κ ι E) :
    restrict_scalars_matrix_1 c t = ((1 : Matrix κ κ K) ⊗ₖ c.toMatrix c') * restrict_scalars_matrix_1 c' t *
      ((1 : Matrix ι ι K) ⊗ₖ c'.toMatrix c) := by
  have key : ∀ x : E, Algebra.leftMulMatrix c x =
      c.toMatrix c' * Algebra.leftMulMatrix c' x * c'.toMatrix c := fun x => by
    rw [Algebra.leftMulMatrix_apply, Algebra.leftMulMatrix_apply,
      basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
  ext ⟨k, a⟩ ⟨i, d⟩
  simp only [restrict_scalars_matrix_1, Matrix.of_apply, key]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, Finset.sum_ite_irrel]

theorem restrict_scalars_rank_basis_independent (c : Module.Basis m K E) (c' : Module.Basis m' K E) (t : Matrix κ ι E)
    (A : M.Sub ι) :
    eta_100 (M := M) ((Sub.wei_100 fun _ : m => A).map (restrict_scalars_matrix_1 c t)) =
      eta_100 (M := M) ((Sub.wei_100 fun _ : m' => A).map (restrict_scalars_matrix_1 c' t)) := by
  classical
  have h₁ := Module.Basis.toMatrix_mul_toMatrix_flip c' c
  rw [restrict_scalars_matrix_change_basis c c' t, ← ring_map_comp_compatible, ← ring_map_comp_compatible, map_kronecker_product_eq_product h₁,
    ratio_multiplier_map_invariant (by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, h₁, Matrix.one_kronecker_one])]

theorem restrict_scalars_rank_tower [Algebra F E] [IsScalarTower K F E] (b : Module.Basis n K F)
    (d : Module.Basis m F E)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    eta_100 (M := M) ((Sub.wei_100 fun _ : n × m => A).map (restrict_scalars_matrix_1 (b.smulTower d) (t.map (algebraMap F E)))) =
      Fintype.card m * eta_100 (M := M) ((Sub.wei_100 fun _ : n => A).map (restrict_scalars_matrix_1 b t)) := by
  have h_loc_21243 : restrict_scalars_matrix_1 (b.smulTower d) (t.map (algebraMap F E)) =
      complexity_select_option K (Equiv.prodAssoc κ n m).symm * Matrix.blockDiagonal (fun _ : m => restrict_scalars_matrix_1 b t) *
        complexity_select_option K (Equiv.prodAssoc ι n m) := by
    rw [selected_approximation_error_le, mul_reindex_matrix]
    ext ⟨k, a, p⟩ ⟨i, a', p'⟩
    have hx : algebraMap F E (t k i) * (b a' • d p') = (t k i * b a') • d p' := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
    by_cases hp : p = p' <;>
      simp [restrict_scalars_matrix_apply, Module.Basis.smulTower_repr, hx, Matrix.blockDiagonal_apply, hp]
  rw [h_loc_21243, ← ring_map_comp_compatible, ← ring_map_comp_compatible, rank_select_option,
    weighted_product_swap (fun (_ : m) (_ : n) => A), map_block_diagonal_product, product_dimension_eq_sum]
  simp

theorem rank_restrict_scalars_bound (φ : F →ₐ[K] E) (b : Module.Basis n K F) (c : Module.Basis m K E)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    Fintype.card n * eta_100 (M := M) ((Sub.wei_100 fun _ : m => A).map (restrict_scalars_matrix_1 c (t.map φ))) =
      Fintype.card m * eta_100 (M := M) ((Sub.wei_100 fun _ : n => A).map (restrict_scalars_matrix_1 b t)) := by
  let _ : Algebra F E := φ.toRingHom.toAlgebra
  have : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  have : Module.Finite K E := Module.Finite.of_basis c
  have : Module.Finite F E := Module.Finite.of_restrictScalars_finite K F E
  let d := Module.finBasis F E
  rw [show t.map φ = t.map (algebraMap F E) from rfl, restrict_scalars_rank_basis_independent c (b.smulTower d),
    restrict_scalars_rank_tower, ← Module.finrank_eq_card_basis c,
    Module.finrank_eq_card_basis (b.smulTower d), Fintype.card_prod]
  push_cast
  ring

theorem map_restrict_scalars_eq_supremum (b : Module.Basis n K F) (t : Matrix κ ι F) (U : ι → M.Sub Unit) :
    (Sub.wei_100 fun _ : n => Sub.wei_100 U).map (restrict_scalars_matrix_1 b (Matrix.of fun k (p : Unit × ι) => t k p.2)) =
      (⨆ p : ι × n, Sub.homogeneous_gradient_estimate (fun r => restrict_scalars_matrix_1 b t r p) (U p.1) : M.Sub (κ × n)) := by
  classical
  have h_loc_21243 : restrict_scalars_matrix_1 b (Matrix.of fun k (p : Unit × ι) => t k p.2) =
      (Matrix.of fun r (q : Unit × (ι × n)) => restrict_scalars_matrix_1 b t r q.2) *
        complexity_select_option K (Equiv.prodAssoc Unit ι n).symm := by
    rw [mul_reindex_matrix]
    ext ⟨k, a⟩ ⟨⟨u, i⟩, c⟩
    simp [restrict_scalars_matrix_1]
  rw [h_loc_21243, ← weighted_product_swap (M := M.toint_102) fun (_ : n) => U, ring_map_comp_compatible, Matrix.mul_assoc,
    selection_matrix_mul_1, Equiv.self_comp_symm, selection_complexity_id, Matrix.mul_one]
  exact (Fin_101.isup_column_images_eq_product_map (restrict_scalars_matrix_1 b t) fun p => U p.1).symm
end EquivariantDomainMap

end Ari_102.ProjectiveMatrix

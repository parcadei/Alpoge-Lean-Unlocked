module

public import P.Core_M38654

@[expose] public section

open scoped ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

theorem block_diagonal_action_apply {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ J : Type}
    [Fintype ι] [Fintype J] [DecidableEq J] (t : J → Matrix κ ι R) (x : ι × J → W) (j : J) :
    (fun k => arithmeticAction_1 W (Matrix.blockDiagonal t) x (k, j)) = arithmeticAction_1 W (t j) fun i => x (i, j) := by
  funext k
  simp [binary_map_apply_eq_sum, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]

namespace int_102.Sub
variable {R : Type} [CommRing R] {M : int_102.{u} R} {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

theorem map_product_block_diagonal [DecidableEq J] (t : J → Matrix κ ι R) (A : J → M.Sub ι) :
    (wei_100 A).map (Matrix.blockDiagonal t) = wei_100 fun j => (A j).map (t j) := by
  refine ext_apply_of_mem fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact mem_weighted_product_iff.2 fun j => ⟨_, mem_weighted_product_iff.1 hx j, (block_diagonal_action_apply t x j).symm⟩
  · choose x hx e using mem_weighted_product_iff.1 hy
    refine ⟨fun p => x p.2 p.1, mem_weighted_product_iff.2 hx, funext fun p => ?_⟩
    exact (congrFun (block_diagonal_action_apply t _ p.2) p.1).trans (congrFun (e p.2) p.1)

theorem product_coordinate_matrix_bounds [DecidableEq J] (t : J → Matrix κ ι R) (B : J → M.Sub κ) :
    (wei_100 B).exi_108 (Matrix.blockDiagonal t) = wei_100 fun j => (B j).exi_108 (t j) :=
  ext_apply_of_mem fun x => by simp only [mem_matrix_preimage_iff, mem_weighted_product_iff, block_diagonal_action_apply]

omit [Fintype κ] in
theorem matrix_action_mem_of_maps_le {t : Matrix κ ι R} {x : ι → M.W} {U : ι → M.Sub Unit} {V : M.Sub Unit} (k : κ)
    (hx : ∀ i, (fun _ : Unit => x i) ∈ (U i).1) (h : ∀ i, (U i).map (t k i • (1 : Matrix Unit Unit R)) ≤ V) :
    (fun _ : Unit => arithmeticAction_1 M.W t x k) ∈ V.1 := by
  have : (fun _ : Unit => arithmeticAction_1 M.W t x k) = ∑ i, arithmeticAction_1 M.W (t k i • (1 : Matrix Unit Unit R)) fun _ => x i := by
    funext; simp [binary_map_apply_eq_sum]
  rw [this]
  exact V.1.sum_mem fun i _ => h i ⟨_, hx i, rfl⟩

end int_102.Sub

namespace RelativeSubmoduleMeasure
variable {R : Type} [CommRing R] (M : RelativeSubmoduleMeasure.{u} R) {ι J : Type} [Fintype ι] [Fintype J]
open int_102 int_102.Sub

theorem sum_relative_measures_le_product (U : M.toint_102.Sub Unit) (V : J → M.toint_102.Sub Unit) {X : M.toint_102.Sub J}
    (h : ∀ x ∈ X.1, ∀ j, (fun _ : Unit => x j) ∈ (V j).1) : ∑ j, M.rel U (V j) ≤ M.rel (U.pow J) X := by
  rw [← M.rel_product_eq_sum fun _ => U]
  refine le_trans ?_ (M.rel_map_le (reindex_matrix R (Prod.snd : Unit × J → J)) _ _)
  refine (M.rel_monotone_left (fun y hy => ?_) _).trans (M.rel_antitone_right_1 _ ?_)
  · exact ⟨fun j => y ((), j), aeval_mem_submodule_pow.2 (mem_weighted_product_iff.1 hy), reindex_matrix_action _ _⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [reindex_matrix_action]
    exact mem_weighted_product_iff.2 (h x hx)
end RelativeSubmoduleMeasure

end Ari_102

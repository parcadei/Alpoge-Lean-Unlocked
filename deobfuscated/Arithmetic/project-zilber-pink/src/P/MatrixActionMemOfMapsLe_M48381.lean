module

public import P.Core_M38654

@[expose] public section

open scoped ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

theorem block_diagonal_action_apply {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W]
    {ι κ J : Type} [Fintype ι] [Fintype J] [DecidableEq J] (t : J → Matrix κ ι R) (x : ι × J → W)
    (j : J) :
    (fun k => arithmeticAction_1 W (Matrix.blockDiagonal t) x (k, j)) = arithmeticAction_1 W (t j) fun i => x (i, j) := by
  funext k; simp [binary_map_apply_eq_sum, Matrix.blockDiagonal_apply, Fintype.sum_prod_type]

namespace int_102.Sub
variable {R : Type} [CommRing R] {M : int_102.{u} R} {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

theorem map_product_block_diagonal [DecidableEq J] (t : J → Matrix κ ι R) (A : J → M.Sub ι) :
    (wei_100 A).map (Matrix.blockDiagonal t) = wei_100 fun j => (A j).map (t j) := by
  refine Sub.ext fun x => ⟨fun hx => ?_, fun h => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := variable_pow_eq_sum_iff_map.1 hx
    exact mem_weighted_product_iff.2 fun j => variable_pow_eq_sum_iff_map.2 ⟨_, mem_weighted_product_iff.1 hy j, (block_diagonal_action_apply t y j).symm⟩
  choose y hy e using mem_weighted_product_iff.1 h
  exact variable_pow_eq_sum_iff_map.2 ⟨fun p => y p.2 p.1, mem_weighted_product_iff.2 hy,
    funext fun p => (congrFun (block_diagonal_action_apply t _ p.2) p.1).trans (congrFun (e p.2) p.1)⟩

theorem product_coordinate_matrix_bounds [DecidableEq J] (t : J → Matrix κ ι R) (B : J → M.Sub κ) :
    (wei_100 B).exi_108 (Matrix.blockDiagonal t) = wei_100 fun j => (B j).exi_108 (t j) :=
  Sub.ext fun x => by simp only [mem_matrix_preimage_iff, mem_weighted_product_iff, block_diagonal_action_apply]

omit [Fintype κ] in
theorem matrix_action_mem_of_maps_le {t : Matrix κ ι R} {x : ι → M.W} {U : ι → M.Sub Unit} {V : M.Sub Unit} (k : κ)
    (hx : ∀ i, (fun _ : Unit => x i) ∈ (U i).1)
    (h : ∀ i, (U i).map (t k i • (1 : Matrix Unit Unit R)) ≤ V) :
    (fun _ : Unit => arithmeticAction_1 M.W t x k) ∈ V.1 := by
  convert V.1.sum_mem (t := Finset.univ) fun i _ => h i (variable_pow_eq_sum_iff_map.2 ⟨_, hx i, rfl⟩) using 1
  funext; simp [binary_map_apply_eq_sum, Finset.sum_apply]

end int_102.Sub

namespace RelativeSubmoduleMeasure
variable {R : Type} [CommRing R] (M : RelativeSubmoduleMeasure.{u} R) {ι J : Type} [Fintype ι] [Fintype J]
open int_102 int_102.Sub

theorem sum_relative_measures_le_product (U : M.toint_102.Sub Unit) (V : J → M.toint_102.Sub Unit) {X : M.toint_102.Sub J}
    (h : ∀ x ∈ X.1, ∀ j, (fun _ : Unit => x j) ∈ (V j).1) :
    ∑ j, M.rel U (V j) ≤ M.rel (U.pow J) X := by
  classical
  let C (j : J) := (V j).exi_108 (complexity_select_option R fun _ : Unit => j)
  let Y (s : Finset J) := U.pow J ⊓ s.inf C
  have key (s : Finset J) : ∑ j ∈ s, M.rel U (V j) ≤ M.rel (U.pow J) (Y s) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hU : U ≤ (Y s).map (complexity_select_option R fun _ => a) := Sub.le_iff_pointwise.2 fun u hu => variable_pow_eq_sum_iff_map.2
        ⟨Pi.single a (u ()), by
          simp only [Y, inf_val, finset_inf_val, Finset.inf_eq_iInf, Submodule.mem_inf,
            Submodule.mem_iInf]
          refine ⟨aeval_mem_submodule_pow.2 fun i => ?_, fun j hj => mem_selection_preimage_iff.2 ?_⟩ <;>
            simp only [Pi.single_apply, Function.comp_def] <;> split_ifs with e
          exacts [hu, U.1.zero_mem, absurd (e ▸ hj) ha, (V j).1.zero_mem], by ext; simp⟩
      rw [Finset.sum_insert ha,
        show Y (insert a s) = Y s ⊓ C a by simp only [Y, Finset.inf_insert]; ac_rfl,
        M.rel_add inf_le_left inf_le_left, M.rel_inf_right (Y s), add_comm]
      exact add_le_add ih ((M.rel_monotone_left hU _).trans_eq (M.rel_map_eq_rel_preimage _ _ _))
  exact (key _).trans <| (M.rel_antitone_right_1 _ <| le_inf inf_le_left <| Finset.le_inf fun j _ =>
    inf_le_right.trans <| Sub.le_iff_pointwise.2 fun x hx => mem_selection_preimage_iff.2 (h x hx j)).trans_eq
    (M.rel_inf_right _ _)

end RelativeSubmoduleMeasure

end Ari_102

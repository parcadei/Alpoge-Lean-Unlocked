module
public import P.SublatticeShiftAndTailConditions_M25422
import P.MemScalarFamilyIff_M83197

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
set_option warn.classDefReducibility false
universe u

namespace OrderedShiftAction
variable {T : Type} [Preorder T] (τ : OrderedShiftAction T)

theorem radius_nonneg (φ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T) : 0 ≤ τ.r φ v l :=
  MatrixSubmodules_3.radius_nonneg τ φ v l

theorem exists_filtered_matrix_rank : Nonempty τ.FilteredMatrixRank := by
  classical
  choose M U mono val using fun i : Finset T × ℝ => MatrixSubmodules_3.shifted_family_relation_bound τ i.1 i.2
  let 𝒰 := Ultrafilter.of (atTop : Filter (Finset T × ℝ))
  have exi_138 : ∀ a, ∀ᶠ i in (𝒰 : Filter (Finset T × ℝ)), a ≤ i := fun a =>
    Ultrafilter.of_le _ (eventually_ge_atTop a)
  obtain ⟨N, ψ, -, lim⟩ := Fin_101.exists_ultraproduct_measure_hom 𝒰 (fun i => (M i).toRelativeSubmoduleMeasure)
    ⟨fun k : ℕ => {i | (k : ℝ) ≤ i.2}, fun k => (exi_138 (∅, k)).mono fun _ h => h.2,
      Set.eq_empty_of_forall_notMem fun i hi => (exists_nat_gt i.2).elim fun k hk =>
        absurd (Set.mem_iInter.1 hi k) (not_le.2 hk)⟩
  refine ⟨⟨N, fun t => ψ.app Unit (int_102.product_subobject_1 fun i => U i t),
    fun a b h => ψ.mono (int_102.product_subobject_le_iff.2 fun i => mono i h), fun φ ρ κ _ _ v l => ?_⟩⟩
  rw [← MatrixSubmodules_3.map_specialized_block_matrix ψ v (fun k => int_102.product_subobject_1 fun i => U i (l k)), MatrixSubmodules_3.block_map_product, ← ψ.map_submodule_pow,
    MatrixSubmodules_3.product_subobject_pow]
  refine tendsto_nhds_unique (lim ρ _ _) (tendsto_const_nhds.congr' ?_)
  refine (exi_138 (insert (τ.sh (-φ) τ.o) (Finset.univ.image l), φ)).mono fun i h => ?_
  have hs : _ ⊆ i.1 := h.1
  refine (val i φ h.2 v l (hs (Finset.mem_insert_self _ _)) fun k => hs ?_).symm
  exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem l (Finset.mem_univ k))
end OrderedShiftAction

end Ari_102

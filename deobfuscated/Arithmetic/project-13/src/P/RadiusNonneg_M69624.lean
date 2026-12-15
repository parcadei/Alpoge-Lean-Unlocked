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
  choose M U mono level using fun p : Finset T × ℕ => MatrixSubmodules_3.shifted_family_relation_bound τ p.1 p.2
  let 𝒰 : Ultrafilter (Finset T × ℕ) := Ultrafilter.of atTop
  have final : ∀ p, ∀ᶠ q in (𝒰 : Filter (Finset T × ℕ)), p ≤ q := fun p =>
    Ultrafilter.of_le atTop (eventually_ge_atTop p)
  obtain ⟨N, ψ, -, lim⟩ := Fin_101.exists_ultraproduct_measure_hom 𝒰 (fun p => (M p).toRelativeSubmoduleMeasure)
    ⟨fun n => {p | n ≤ p.2}, fun n => (final (∅, n)).mono fun _ h => h.2,
      Set.eq_empty_of_forall_notMem fun p hp => Nat.not_succ_le_self _ (Set.mem_iInter.1 hp (p.2 + 1))⟩
  refine ⟨⟨N, fun l => ψ.app Unit (int_102.product_subobject_1 fun p => U p l),
    fun l l' h => ψ.mono (int_102.product_subobject_le_iff.2 fun p => mono p h), fun φ ρ κ _ _ v l => ?_⟩⟩
  rw [← MatrixSubmodules_3.map_specialized_block_matrix, ← ψ.map_submodule_pow, MatrixSubmodules_3.block_map_product, MatrixSubmodules_3.product_subobject_pow]
  refine tendsto_nhds_unique (lim ρ _ _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [final (insert (τ.sh (-φ) τ.o) (Finset.univ.image l), ⌈φ⌉₊)] with p hp
  refine (level p φ ((Nat.le_ceil φ).trans (Nat.cast_le.2 hp.2)) v l (hp.1 ?_) fun i => hp.1 ?_).symm <;> simp
end OrderedShiftAction

end Ari_102

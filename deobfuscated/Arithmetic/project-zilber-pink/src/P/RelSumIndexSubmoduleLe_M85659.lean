module
public import P.SublatticeTransformVal_M11735
public import P.EvalSumElimEqAlgebraMapMul_M31633

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace com_125.Field
open Ari_102

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

namespace FiniteMass_2

theorem rel_sum_index_submodule_le (T : Closed_1) {ι κ : Type} [Fintype ι] [Fintype κ] (A A' : T.Sub ι) (C C' : T.Sub κ) :
    T.rel (A.sum_index_submodule C) (A'.sum_index_submodule C') ≤ T.rel A A' + T.rel C C' := by
  rw [int_102.Sub.sum_index_submodule_eq_inf, int_102.Sub.sum_index_submodule_eq_inf]
  refine (rel_inf_le _ _ _).trans (add_le_add ?_ ?_)
  · exact (rel_mono_left inf_le_left _).trans (RelativeSubmoduleMeasure.rel_comap_le _ _ _ _)
  · exact (rel_mono_left inf_le_right _).trans (RelativeSubmoduleMeasure.rel_comap_le _ _ _ _)

open Classical in
theorem sum_index_submodule_reindex {T : Closed_1} {ω : Module.Basis D ℤ O} {f : ℕ} (h_ne_99 : SubmoduleRankComparison T ω f) (B : PairedPrincipalPartBases T ω f)
    (ι κ : Type) [Fintype ι] [Fintype κ] :
    B.u (ι ⊕ κ) = ((B.u ι).sum_index_submodule (B.u κ)).map (equiv_permutation_matrix (Equiv.sumProdDistrib ι κ D).symm) := by
  rw [← h_ne_99.basis_power_image B (ι ⊕ κ), FiniteMatrices_1.pow_sum_index, h_ne_99.subobject_comparison, h_ne_99.basis_power_image, h_ne_99.basis_power_image]

end FiniteMass_2

namespace SubmoduleMeasure
variable {T : Closed_1} {ω : Module.Basis D ℤ O} {f : ℕ} {h_ne_99 : SubmoduleRankComparison T ω f} {B : PairedPrincipalPartBases T ω f}

theorem coordinate_sublattice_sum_mem {ι κ : Type} [Fintype ι] [Fintype κ] : ∀ S ∈ coordinate_sublattice_2 h_ne_99 B ι, ∀ S' ∈ coordinate_sublattice_2 h_ne_99 B κ,
    S.sum_index_submodule S' ∈ coordinate_sublattice_2 h_ne_99 B (ι ⊕ κ) := by
  intro S hS S' hS'
  refine ⟨?_, ?_⟩ <;> rw [h_ne_99.subobject_comparison]
  · exact T.matrix_mem_1 _ _ (T.matrix_mem_closed _ hS.1 _ hS'.1)
  · have h := hS.2.add hS'.2
    rw [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) (fun φ => ?_)
    dsimp only
    rw [FiniteMass_2.sum_index_submodule_reindex h_ne_99 B ι κ, Closed_1.map_end_pow_apply _ _ (T.matrix_mem_closed _ B.mem_adjoin_and_derivation _ B.mem_adjoin_and_derivation),
      Closed_1.scale_sum_index _ B.mem_adjoin_and_derivation B.mem_adjoin_and_derivation]
    exact (RelativeSubmoduleMeasure.rel_map_le _ _ _ _).trans (FiniteMass_2.rel_sum_index_submodule_le T _ _ _ _)

theorem sum_mem_coordinate_sublattice {ι κ : Type} [Fintype ι] [Fintype κ] : ∀ A ∈ coordinate_sublattice_1 h_ne_99 B ι, ∀ A' ∈ coordinate_sublattice_1 h_ne_99 B κ,
    A.sum_index_submodule A' ∈ coordinate_sublattice_1 h_ne_99 B (ι ⊕ κ) := by
  intro A hA A' hA'
  refine ⟨coordinate_sublattice_sum_mem A hA.1 A' hA'.1, ?_⟩
  rw [h_ne_99.subobject_comparison, FiniteMass_2.sum_index_submodule_reindex h_ne_99 B ι κ]
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hA.2, hA'.2⟩)
    ((RelativeSubmoduleMeasure.rel_map_le _ _ _ _).trans (FiniteMass_2.rel_sum_index_submodule_le T _ _ _ _))

end SubmoduleMeasure

end com_125.Field

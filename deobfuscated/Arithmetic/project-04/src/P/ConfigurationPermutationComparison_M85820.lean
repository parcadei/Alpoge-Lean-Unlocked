module

public import P.ConfigurationConstraintLocalIdealExpan_M53094
public import P.FlatConditionTranspose_M10269
import P.SpanInsertOnePowMono_M94065

@[expose] public section

noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteMeasureMatrices
open int_102.Sub

def map_tag {C C' : Type} (f : C → C') : Tag C →o Tag C' := ⟨Tag.map f, fun _ _ h => ⟨congrArg f h.1, h.2⟩⟩

theorem configuration_permutation_comparison {r : FinitelyGeneratedRelAlgClosedBase (configuration_space indexed_three_by_three_matrix) (configuration_space indexed_three_by_three_matrix)} (h : MatrixMoveCompatibility r) (ρ : MonotoneSubspacePair r) {ι σ : Type} [Fintype ι]
    [Fintype σ] (v : Matrix σ ι ℚ) {x : ι → configuration_space indexed_three_by_three_matrix} (hx : ∀ i, (x i).ProjectiveKobayashiChain) (b : ι → ℝ)
    {g : Equiv.Perm (local_residue_space indexed_three_by_three_matrix)} (hg : admissible_permutation g) :
    ρ.M.rel ((exists_independent_test_columns v fun i => configuration_subspace ρ ((x i).move g) 0 (b i)) ⊔ pow σ (ρ.K ⟨configuration_space.exists_bounded_local_ideal_expansion, 0⟩))
        (pow σ (ρ.K ⟨configuration_space.exists_bounded_local_ideal_expansion, 0⟩)) =
      ρ.M.rel ((exists_independent_test_columns v fun i => configuration_subspace ρ (x i) 0 (b i)) ⊔ pow σ (ρ.K ⟨configuration_space.exists_bounded_local_ideal_expansion, 0⟩))
        (pow σ (ρ.K ⟨configuration_space.exists_bounded_local_ideal_expansion, 0⟩)) := by
  let val : Tag {y : configuration_space indexed_three_by_three_matrix // y.ProjectiveKobayashiChain} →o Tag (configuration_space indexed_three_by_three_matrix) := map_tag Subtype.val
  let exists_full_root_presentation : Tag {y : configuration_space indexed_three_by_three_matrix // y.ProjectiveKobayashiChain} →o Tag (configuration_space indexed_three_by_three_matrix) := map_tag fun y => y.1.move g
  let k₀ : Tag {y : configuration_space indexed_three_by_three_matrix // y.ProjectiveKobayashiChain} := ⟨⟨configuration_space.exists_bounded_local_ideal_expansion, (configuration_constraint_local_ideal_expansion ∅).1⟩, 0⟩
  have steps := MatrixIntegration_1.subspace_correspondence_test_columns v fun i => (ρ.pull val val).local_scale_comparison (ρ.pull exists_full_root_presentation exists_full_root_presentation) k₀
    (fun y => ⟨configuration_condition_transform (x i) y, transformed_kobayashi_chain (hx i) y⟩) 0 (b i)
  have sta_101 := MonotoneSubspacePair.SubspaceCorrespondence.subspace_comparison_of_norm_scaling (c := 1) (fun b a m => (h.move (val ∘ b) (val ∘ a) m g (fun k => (b k).c.2)
    (fun i => (a i).c.2) hg).trans (one_mul _).symm) steps (MatrixIntegration_1.subspace_correspondence_power k₀)
  rw [ENNReal.coe_one, one_mul] at sta_101
  refine Eq.trans ?_ sta_101
  change _ = ρ.M.rel ((exists_independent_test_columns v fun i => ρ.mat_100 ⟨configuration_space.exists_bounded_local_ideal_expansion.move g, 0⟩ (fun y => (configuration_condition_transform (x i) y).move g) 0 (b i)) ⊔
    pow σ (ρ.K ⟨configuration_space.exists_bounded_local_ideal_expansion.move g, 0⟩)) (pow σ (ρ.K ⟨configuration_space.exists_bounded_local_ideal_expansion.move g, 0⟩))
  simp only [move_base_configuration, ← transform_move]

end Ari_102.FiniteConfigurations.FiniteMeasureMatrices

module

public import P.ConfigurationConstraintLocalIdealExpan_M53094
public import P.FlatConditionTranspose_M10269
import P.SpanInsertOnePowMono_M94065

@[expose] public section

noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteMeasureMatrices
open int_102.Sub

def map_tag {C C' : Type} (f : C → C') : Tag C →o Tag C' :=
  ⟨Tag.map f, fun _ _ h => ⟨congrArg f h.1, h.2⟩⟩

theorem configuration_permutation_comparison {r : FinitelyGeneratedRelAlgClosedBase (configuration_space indexed_three_by_three_matrix) (configuration_space indexed_three_by_three_matrix)} (h : MatrixMoveCompatibility r) (ρ : MonotoneSubspacePair r)
    {ι σ : Type} [Fintype ι] [Fintype σ] (v : Matrix σ ι ℚ) {x : ι → configuration_space indexed_three_by_three_matrix}
    (hx : ∀ i, (x i).ProjectiveKobayashiChain) (b : ι → ℝ) {g : Equiv.Perm (local_residue_space indexed_three_by_three_matrix)} (hg : admissible_permutation g) :
    ρ.M.rel ((exists_independent_test_columns v fun i => configuration_subspace ρ ((x i).move g) 0 (b i)) ⊔ pow σ (ρ.K ⟨configuration_space.exists_bounded_local_ideal_expansion, 0⟩))
        (pow σ (ρ.K ⟨configuration_space.exists_bounded_local_ideal_expansion, 0⟩)) =
      ρ.M.rel ((exists_independent_test_columns v fun i => configuration_subspace ρ (x i) 0 (b i)) ⊔ pow σ (ρ.K ⟨configuration_space.exists_bounded_local_ideal_expansion, 0⟩))
        (pow σ (ρ.K ⟨configuration_space.exists_bounded_local_ideal_expansion, 0⟩)) := by
  let P := {y : configuration_space indexed_three_by_three_matrix // y.ProjectiveKobayashiChain}
  let f₁ : P → configuration_space indexed_three_by_three_matrix := Subtype.val
  let f₂ : P → configuration_space indexed_three_by_three_matrix := fun y => y.1.move g
  let ρ₂ := ρ.pull (map_tag f₂) (map_tag f₂)
  let z : Tag P := ⟨⟨configuration_space.exists_bounded_local_ideal_expansion, (configuration_constraint_local_ideal_expansion ∅).1⟩, 0⟩
  let γ : ι → ℝ → P := fun i y => ⟨configuration_condition_transform (x i) y, transformed_kobayashi_chain (hx i) y⟩
  have hc := MonotoneSubspacePair.SubspaceCorrespondence.subspace_comparison_of_norm_scaling (c := 1) (by
      intro _ _ _ _ b a m; rw [one_mul]
      exact h.move (Tag.map f₁ ∘ b) (Tag.map f₁ ∘ a) m g (fun k => (b k).c.2) (fun i => (a i).c.2)
        hg)
    (MatrixIntegration_1.subspace_correspondence_test_columns v fun i =>
      MonotoneSubspacePair.local_scale_comparison (ρ.pull (map_tag f₁) (map_tag f₁)) ρ₂ z (γ i) 0 (b i)) (MatrixIntegration_1.subspace_correspondence_power z)
  have e₁ (i : ι) : ρ₂.mat_100 z (γ i) 0 (b i) = configuration_subspace ρ ((x i).move g) 0 (b i) :=
    congrArg₂ (fun t γ => ρ.mat_100 ⟨t, 0⟩ γ 0 (b i)) (move_base_configuration g) (funext (transform_move _ _ · |>.symm))
  have e₂ : ρ₂.K z = ρ.K ⟨configuration_space.exists_bounded_local_ideal_expansion, 0⟩ := congrArg (fun t => ρ.K ⟨t, 0⟩) (move_base_configuration g)
  simp only [ENNReal.coe_one, one_mul, e₁, e₂] at hc
  exact hc

end Ari_102.FiniteConfigurations.FiniteMeasureMatrices

module

public import P.MulVolumeBallLeLintegralOfCircleAverag_M17602

@[expose] public section

open scoped NNReal
noncomputable section
namespace Ari_102
open MetricCone

theorem MetricCone.exists_additive_pairing_cone_3 {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X] {J : Type*} {x x' : J → X}
    (adj_100 : ∀ j, x j ⊞₂ x' j = 0) (par : ∀ i j, HomogeneousEliminationData (x i) (x' i) (x j) ∧ HomogeneousEliminationData (x i) (x' i) (x' j)) :
    ∃ 𝒦 : Set X, AdditivePairingCone 𝒦 ∧ (∀ j, x j ∈ 𝒦 ∧ x' j ∈ 𝒦) ∧ ∀ j, ∀ y ∈ 𝒦, HomogeneousEliminationData (x j) (x' j) y := by
  let P : X → Prop := fun z => ∀ j, HomogeneousEliminationData (x j) (x' j) z
  refine ⟨{y | ∃ y', y ⊞₂ y' = 0 ∧ P y ∧ P y' ∧ ∀ z, P z → HomogeneousEliminationData y y' z}, ⟨?_, ?_, ?_, ?_⟩, fun j => ⟨?_, ?_⟩, ?_⟩
  · exact ⟨0, box_zero_eq_top 0, fun j => vanishes_iff_of_homogeneous_elimination _ _, fun j => vanishes_iff_of_homogeneous_elimination _ _, fun z _ => by simp [HomogeneousEliminationData]⟩
  · rintro a y ⟨y', h, hy, hy', hz⟩
    exact ⟨a • y', compatible_pair_smul_1 h a, fun j => (hy j).smul a, fun j => (hy' j).smul a, fun z h => (hz z h).bilinear_rat_smul_left a⟩
  · rintro y ⟨y', h, hy, hy', hz⟩ w ⟨w', k, hw, hw', exists_unimodular_congr_lower_bound_of_diag⟩
    obtain ⟨h₁, h₂⟩ := orthogonal_sum_compatibility k h (exists_unimodular_congr_lower_bound_of_diag y hy) (exists_unimodular_congr_lower_bound_of_diag y' hy')
    exact ⟨y' ⊞₂ w', h₁, fun j => HomogeneousEliminationData.box (adj_100 j) (hy j) (hw j), fun j => HomogeneousEliminationData.box (adj_100 j) (hy' j) (hw' j),
      fun z h => h₂ z (exists_unimodular_congr_lower_bound_of_diag z h) (hz z h)⟩
  · rintro y ⟨-, -, hy, -⟩ w ⟨-, -, hw, -⟩ z ⟨z', h, -, -, hz⟩
    exact HomogeneousEliminationData.pairing_add_of_complementary h (hz y hy) (hz w hw)
  · exact ⟨x' j, adj_100 j, fun i => (par i j).1, fun i => (par i j).2, fun z h => h j⟩
  · exact ⟨x j, (binary_sum_comm _ _).trans (adj_100 j), fun i => (par i j).2, fun i => (par i j).1, fun z h => (h j).symm⟩
  · rintro j y ⟨-, -, hy, -⟩
    exact hy j

theorem Mri_100.Pai_100.exists_weighted_matrix_pairs {L : Type*} [CompleteValuedLattice L] {J : Type} {x x' : J → Mri_100 L} (h : Mri_100.Pai_100 x x') :
    ∃ 𝒦 : Set (Mri_100 L), AdditivePairingCone 𝒦 ∧ (∀ j, x j ∈ 𝒦 ∧ x' j ∈ 𝒦) ∧ ∀ j, ∀ y ∈ 𝒦, Mri_100.weighted_witt_matrix_condition (x j) (x' j) y := by
  obtain ⟨𝒦, h₁, h₂, h₃⟩ := MetricCone.exists_additive_pairing_cone_3 (x := x) (x' := x') h.adj_100 fun i j =>
    ⟨((h.adj_100 i).filtration_split_iff _).1 (h.the_104 i j).1, ((h.adj_100 i).filtration_split_iff _).1 (h.the_104 i j).2⟩
  exact ⟨𝒦, h₁, h₂, fun j y hy => ((h.adj_100 j).filtration_split_iff y).2 (h₃ j y hy)⟩

end Ari_102

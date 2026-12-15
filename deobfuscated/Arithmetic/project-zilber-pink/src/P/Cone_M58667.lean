module

public import P.MulVolumeBallLeLintegralOfCircleAverag_M17602

@[expose] public section

open scoped NNReal
noncomputable section
namespace Ari_102
open MetricCone

section Cone
variable {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X] {J : Type*} {x x' : J → X}

private def reindexed_fiber_set (x x' : J → X) (z : X) : Prop := ∀ j, HomogeneousEliminationData (x j) (x' j) z

private def con_100 (x x' : J → X) : Set X :=
  {y | ∃ y', y ⊞₂ y' = 0 ∧ reindexed_fiber_set x x' y ∧ reindexed_fiber_set x x' y' ∧ ∀ z, reindexed_fiber_set x x' z → HomogeneousEliminationData y y' z}

private theorem additive_pairing_cone_of_sum_zero (adj_100 : ∀ j, x j ⊞₂ x' j = 0) : AdditivePairingCone (con_100 x x') where
  zero := ⟨0, box_zero_eq_top 0, fun _ => vanishes_iff_of_homogeneous_elimination _ _, fun _ => vanishes_iff_of_homogeneous_elimination _ _, fun z _ => by simp [HomogeneousEliminationData]⟩
  smul c _ := fun ⟨a', o, mem_level_three_of_related, ka', hp⟩ => ⟨c • a', compatible_pair_smul_1 o c, fun j => (mem_level_three_of_related j).smul c,
    fun j => (ka' j).smul c, fun z hz => (hp z hz).bilinear_rat_smul_left c⟩
  box a := by
    rintro ⟨a', o, mem_level_three_of_related, ka', hp⟩ b ⟨b', o', analytic_growth_bound_of_local_estimates, kb', hq⟩
    obtain ⟨e, to_homogeneous_elimination_data⟩ := orthogonal_sum_compatibility o' o (hq a mem_level_three_of_related) (hq a' ka')
    exact ⟨a' ⊞₂ b', e, fun j => HomogeneousEliminationData.box (adj_100 j) (mem_level_three_of_related j) (analytic_growth_bound_of_local_estimates j),
      fun j => HomogeneousEliminationData.box (adj_100 j) (ka' j) (kb' j), fun z hz => to_homogeneous_elimination_data z (hq z hz) (hp z hz)⟩
  add a ha b := by
    rintro ⟨b', o, -, -, hq⟩ z hz
    exact HomogeneousEliminationData.pairing_box_add_of_opposite o (hq a ha.choose_spec.2.1) (hq z hz.choose_spec.2.1)

end Cone

theorem MetricCone.exists_additive_pairing_cone_3 {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X]
    {J : Type*} {x x' : J → X} (adj_100 : ∀ j, x j ⊞₂ x' j = 0)
    (par : ∀ i j, HomogeneousEliminationData (x i) (x' i) (x j) ∧ HomogeneousEliminationData (x i) (x' i) (x' j)) :
    ∃ 𝒦 : Set X, AdditivePairingCone 𝒦 ∧ (∀ j, x j ∈ 𝒦 ∧ x' j ∈ 𝒦) ∧ ∀ j, ∀ y ∈ 𝒦, HomogeneousEliminationData (x j) (x' j) y :=
  ⟨con_100 x x', additive_pairing_cone_of_sum_zero adj_100,
    fun j => ⟨⟨x' j, adj_100 j, fun i => (par i j).1, fun i => (par i j).2, fun _ hz => hz j⟩,
      ⟨x j, (binary_sum_comm _ _).trans (adj_100 j), fun i => (par i j).2, fun i => (par i j).1,
        fun _ hz => (hz j).symm⟩⟩,
    fun j _ hy => hy.choose_spec.2.1 j⟩

theorem Mri_100.Pai_100.exists_weighted_matrix_pairs {L : Type*} [CompleteValuedLattice L] {J : Type} {x x' : J → Mri_100 L}
    (h : Mri_100.Pai_100 x x') :
    ∃ 𝒦 : Set (Mri_100 L), AdditivePairingCone 𝒦 ∧ (∀ j, x j ∈ 𝒦 ∧ x' j ∈ 𝒦) ∧
      ∀ j, ∀ y ∈ 𝒦, Mri_100.weighted_witt_matrix_condition (x j) (x' j) y := by
  obtain ⟨𝒦, f, m, p⟩ := MetricCone.exists_additive_pairing_cone_3 h.adj_100 fun i j =>
    ⟨(h.adj_100 i).weighted_condition_iff_elimination.1 (h.the_104 i j).1, (h.adj_100 i).weighted_condition_iff_elimination.1 (h.the_104 i j).2⟩
  exact ⟨𝒦, f, m, fun j y hy => (h.adj_100 j).weighted_condition_iff_elimination.2 (p j y hy)⟩

end Ari_102

import P.CompatiblePairingCone_M38855

noncomputable section

open w_arith.V.SchemeSetting_1

namespace w_arith.Hyperbolic_1.IdealLocus.CompatiblePairingCone

variable {k K : Type} [Field k] [Field K] [Algebra k K] {Y : ProjectiveImageCriterion k K} (G : CompatiblePairingCone Y)

def index : Fin (Y.M + 1) × Fin (G.R + 1) ≃ Fin (G.lifted_constraint_subspace.M + 1) := G.unit_torsion_equiv

abbrev ambient_index (j : Fin (G.lifted_constraint_subspace.M + 1)) : Fin (Y.M + 1) := (G.index.symm j).1

abbrev lifted_constraint_index (j : Fin (G.lifted_constraint_subspace.M + 1)) : Fin (G.R + 1) := (G.index.symm j).2

@[simp]
theorem ambient_index_index (p : Fin (Y.M + 1) × Fin (G.R + 1)) : G.ambient_index (G.index p) = p.1 := by
  simp [ambient_index]

@[simp]
theorem secondary_index_index (p : Fin (Y.M + 1) × Fin (G.R + 1)) : G.lifted_constraint_index (G.index p) = p.2 := by
  simp [lifted_constraint_index]

theorem index_zero_1 : G.index (0, 0) = 0 := G.unit_torsion_equiv_zero

theorem ambient_fibre_le_lifted_fibre (j : Fin (G.lifted_constraint_subspace.M + 1)) : Y.exists_chart_for_parameter_fiber (G.ambient_index j) ≤ G.lifted_constraint_subspace.exists_chart_for_parameter_fiber j := by
  obtain ⟨p, rfl⟩ := G.index.surjective j
  simp only [ambient_index_index]
  exact G.indicator_transform_mono p.1 p.2

theorem mapped_coordinate_mem_chart (j : Fin (G.lifted_constraint_subspace.M + 1)) (m : Fin (G.R + 1)) :
    G.g m / G.g (G.lifted_constraint_index j) ∈ G.lifted_constraint_subspace.exists_chart_for_parameter_fiber j := by
  obtain ⟨p, rfl⟩ := G.index.surjective j
  simp only [secondary_index_index]
  exact G.integrality_of_power_relations p.1 p.2 m

theorem projective_coordinate_ratio (j j' : Fin (G.lifted_constraint_subspace.M + 1)) :
    G.lifted_constraint_subspace.x j' / G.lifted_constraint_subspace.x j =
      Y.x (G.ambient_index j') / Y.x (G.ambient_index j) * (G.g (G.lifted_constraint_index j') / G.g (G.lifted_constraint_index j)) := by
  obtain ⟨p, rfl⟩ := G.index.surjective j
  obtain ⟨p', rfl⟩ := G.index.surjective j'
  simp only [ambient_index_index, secondary_index_index]
  exact G.lifted_coordinate_ratio p.1 p'.1 p.2 p'.2

theorem adjoin_chart_ratios (j : Fin (G.lifted_constraint_subspace.M + 1)) :
    ∀ y ∈ G.lifted_constraint_subspace.exists_chart_for_parameter_fiber j,
      y ∈ Algebra.adjoin (Y.exists_chart_for_parameter_fiber (G.ambient_index j))
        (Set.range fun m => G.g m / G.g (G.lifted_constraint_index j)) := by
  set S := Algebra.adjoin (Y.exists_chart_for_parameter_fiber (G.ambient_index j)) (Set.range fun m => G.g m / G.g (G.lifted_constraint_index j))
  have hgen : ∀ j', G.lifted_constraint_subspace.x j' / G.lifted_constraint_subspace.x j ∈ S := by
    intro j'
    rw [projective_coordinate_ratio]
    have h1 : G.g (G.lifted_constraint_index j') / G.g (G.lifted_constraint_index j) ∈ S := Algebra.subset_adjoin ⟨G.lifted_constraint_index j', rfl⟩
    have hm : Y.x (G.ambient_index j') / Y.x (G.ambient_index j) ∈ Y.exists_chart_for_parameter_fiber (G.ambient_index j) :=
      Algebra.subset_adjoin ⟨G.ambient_index j', rfl⟩
    have h2 : Y.x (G.ambient_index j') / Y.x (G.ambient_index j) ∈ S :=
      S.algebraMap_mem (⟨_, hm⟩ : Y.exists_chart_for_parameter_fiber (G.ambient_index j))
    exact S.mul_mem h2 h1
  have hle : G.lifted_constraint_subspace.exists_chart_for_parameter_fiber j ≤ S.restrictScalars k :=
    Algebra.adjoin_le (by rintro _ ⟨j', rfl⟩; exact hgen j')
  exact fun y hy => hle hy

end w_arith.Hyperbolic_1.IdealLocus.CompatiblePairingCone

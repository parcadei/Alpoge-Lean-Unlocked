module

public import P.ExistsBoundedLocalIdealExpansion_M68084
public import P.InfStepLeSumStep_M77897

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100 int_102 int_102.Sub
namespace weighted_atlas_transform.PolynomialDistribution_1

section Lattice
variable {L : Type*} [CompleteValuedLattice L]

theorem weighted_matrix_conditions_1 {n n' z z' : Mri_100 L} (hn : Mri_100.compatible_ring_filtrations n n') (hz : Mri_100.compatible_ring_filtrations z z') (k : Mri_100.weighted_witt_matrix_condition n n' z)
    (k' : Mri_100.weighted_witt_matrix_condition n n' z') : Mri_100.weighted_witt_matrix_condition z z' n ∧ Mri_100.weighted_witt_matrix_condition z z' n' := by
  have h₁ := (hn.filtration_split_iff z).1 k
  have h₂ := (hn.filtration_split_iff z').1 k'
  have h₃ := hz.bilinear_le_adjoint_transform n
  have h₄ := hz.bilinear_le_adjoint_transform n'
  rw [hz.filtration_split_iff, hz.filtration_split_iff]
  rw [matrix_family_pairing_comm z n, matrix_family_pairing_comm z n'] at h₁
  rw [matrix_family_pairing_comm z' n, matrix_family_pairing_comm z' n'] at h₂
  constructor <;> linarith

theorem val_le_add_of_sup {S A B : L} (h : S = A ⊔ B) : val S ≤ val A + val B := by
  rw [h]
  linarith [Con_101.sym_101 A B, CompleteValuedLattice.padic_val_rat_nonneg_of_abs_le_one (A ⊓ B)]
end Lattice

variable {K : Type} [Field K] {Λ : ThresholdIndexedPath K} {M : Fin_101.{0} K}

variable [Infinite K]

theorem intersection_value_subadditive (x : IterateGrowthBounds Λ M) {S A B : M.Sub Unit}
    (h : ∀ t, val (x.1 t ⊓ S) ≤ val (x.1 t ⊓ A) + val (x.1 t ⊓ B)) :
    val (x ⊓ IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ S) ≤ val (x ⊓ IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ A) + val (x ⊓ IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ B) :=
  le_of_tendsto_of_tendsto' (IterateGrowthBounds.tendsto_inf_1 x (IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ S))
    ((IterateGrowthBounds.tendsto_inf_1 x (IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ A)).add (IterateGrowthBounds.tendsto_inf_1 x (IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ B))) h

namespace GeneratorPreservingMap
variable {j : ℕ} {s : OnePoint K} {c : CoreHypotheses M} {F F' : IterateGrowthBounds Λ M →o M.Sub Unit} (hF : GeneratorPreservingMap j s c F)
include hF

theorem filtration_intersection_comparison_1 (x : IterateGrowthBounds Λ M) {S A B : M.Sub Unit} (hA : A ≤ S) (hB : B ≤ S) (hAB : Disjoint A B)
    (pow_mul_unit_identity : Mri_100.filtration_pair_compatible_1 c.z c.z' A) (finite_intersection_property : Mri_100.filtration_pair_compatible_1 c.z c.z' B) (h : ∀ t, x.1 t ⊓ S = x.1 t ⊓ A ⊔ x.1 t ⊓ B) :
    F (x ⊓ IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ S) = F (x ⊓ IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ A) ⊔ F (x ⊓ IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ B) :=
  CompleteValuedLattice.map_eq_sup_of_disjoint F.mono hF.val (inf_le_inf_left x fun _ => hA) (inf_le_inf_left x fun _ => hB)
    (intersection_value_subadditive x fun t => val_le_add_of_sup (h t))
    (hAB.mono (hF.iterate_le_of_le_cutoff pow_mul_unit_identity inf_le_right) (hF.iterate_le_of_le_cutoff finite_intersection_property inf_le_right))

theorem filtration_compatibility_of_pointwise {n n' : M.F} (hn : Mri_100.compatible_ring_filtrations n n') (hz : Mri_100.weighted_witt_matrix_condition n n' c.z) (hz' : Mri_100.weighted_witt_matrix_condition n n' c.z')
    {x : IterateGrowthBounds Λ M} (hx : ∀ t, Mri_100.filtration_pair_compatible_1 n n' (x.1 t)) : Mri_100.filtration_pair_compatible_1 n n' (F x) := by
  obtain ⟨k, k'⟩ := weighted_matrix_conditions_1 hn c.adj_100 hz hz'
  refine (hn.com_101 _).2 fun a ha => le_antisymm ?_ (sup_le inf_le_left inf_le_left)
  have split := hF.filtration_intersection_comparison_1 x le_top le_top (hn.is_compl_step_of_mass_zero ha).disjoint (k a) (k' (-a)) fun t => by
    rw [inf_top_eq]
    exact (hn.com_101 _).1 (hx t) a ha
  rw [IterateGrowthBounds.map_top_unit, inf_top_eq] at split
  exact split.trans_le (sup_le_sup (le_inf (F.mono inf_le_left) (hF.iterate_le_of_le_cutoff (k a) inf_le_right))
    (le_inf (F.mono inf_le_left) (hF.iterate_le_of_le_cutoff (k' (-a)) inf_le_right)))

end GeneratorPreservingMap

end weighted_atlas_transform.PolynomialDistribution_1
end Ari_102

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
  rw [Mri_100.compatible_ring_filtrations.filtration_split_iff hn] at k k'
  rw [Mri_100.compatible_ring_filtrations.filtration_split_iff hz, Mri_100.compatible_ring_filtrations.filtration_split_iff hz]
  constructor <;> linarith [Mri_100.compatible_ring_filtrations.bilinear_le_adjoint_transform hz n, Mri_100.compatible_ring_filtrations.bilinear_le_adjoint_transform hz n', matrix_family_pairing_comm n z, matrix_family_pairing_comm n z', matrix_family_pairing_comm n' z, matrix_family_pairing_comm n' z']

theorem val_le_add_of_sup {S A B : L} (h : S = A ⊔ B) : val S ≤ val A + val B := by
  subst h
  linarith [Con_101.sym_101 A B, CompleteValuedLattice.padic_val_rat_nonneg_of_abs_le_one (A ⊓ B)]
end Lattice

variable {K : Type} [Field K] {Λ : ThresholdIndexedPath K} {M : Fin_101.{0} K}

variable [Infinite K]

theorem intersection_value_subadditive (x : IterateGrowthBounds Λ M) {S A B : M.Sub Unit}
    (h : ∀ t, val (x.1 t ⊓ S) ≤ val (x.1 t ⊓ A) + val (x.1 t ⊓ B)) :
    val (x ⊓ IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ S) ≤ val (x ⊓ IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ A) + val (x ⊓ IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ B) := by
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  exact le_of_tendsto_of_tendsto' (IterateGrowthBounds.tendsto_inf_1 x _) ((IterateGrowthBounds.tendsto_inf_1 x _).add (IterateGrowthBounds.tendsto_inf_1 x _)) h

namespace GeneratorPreservingMap
variable {j : ℕ} {s : OnePoint K} {c : CoreHypotheses M} {F F' : IterateGrowthBounds Λ M →o M.Sub Unit} (hF : GeneratorPreservingMap j s c F)
include hF

theorem filtration_intersection_comparison_1 (x : IterateGrowthBounds Λ M) {S A B : M.Sub Unit} (hA : A ≤ S) (hB : B ≤ S) (hAB : Disjoint A B)
    (pow_mul_unit_identity : Mri_100.filtration_pair_compatible_1 c.z c.z' A) (finite_intersection_property : Mri_100.filtration_pair_compatible_1 c.z c.z' B) (h : ∀ t, x.1 t ⊓ S = x.1 t ⊓ A ⊔ x.1 t ⊓ B) :
    F (x ⊓ IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ S) = F (x ⊓ IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ A) ⊔ F (x ⊓ IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ B) := by
  have up : ∀ {T : M.Sub Unit}, T ≤ S → F (x ⊓ IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ T) ≤ F (x ⊓ IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ S) := fun {T} hT => by
    have hc : IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ T ≤ IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ S := by rw [← inf_eq_left.2 hT, IterateGrowthBounds.specialization_inf]; exact inf_le_right
    exact F.monotone (inf_le_inf_left _ hc)
  have hP := hF.iterate_le_of_le_cutoff pow_mul_unit_identity (x := x ⊓ IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ A) inf_le_right
  have hQ := hF.iterate_le_of_le_cutoff finite_intersection_property (x := x ⊓ IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ B) inf_le_right
  have bot := (hAB.mono hP hQ).eq_bot
  refine (Con_101.eq_of_le_of_val_ge (sup_le (up hA) (up hB)) ?_).symm
  have mod := Con_101.sym_101 (F (x ⊓ IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ A)) (F (x ⊓ IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ B))
  rw [bot, CompleteValuedLattice.val_bot, hF.val, hF.val] at mod
  linarith [hF.val (x ⊓ IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ S), intersection_value_subadditive x fun t => val_le_add_of_sup (h t)]

theorem filtration_compatibility_of_pointwise {n n' : M.F} (hn : Mri_100.compatible_ring_filtrations n n') (hz : Mri_100.weighted_witt_matrix_condition n n' c.z) (hz' : Mri_100.weighted_witt_matrix_condition n n' c.z')
    {x : IterateGrowthBounds Λ M} (hx : ∀ t, Mri_100.filtration_pair_compatible_1 n n' (x.1 t)) : Mri_100.filtration_pair_compatible_1 n n' (F x) := by
  have hk := weighted_matrix_conditions_1 hn c.adj_100 hz hz'
  refine (Mri_100.compatible_ring_filtrations.com_101 hn (F x)).2 fun a ha => ?_
  have e := hF.filtration_intersection_comparison_1 x le_top le_top (Mri_100.compatible_ring_filtrations.is_compl_step_of_mass_zero hn ha).disjoint (hk.1 a) (hk.2 (-a)) fun t => by
    rw [inf_top_eq]; exact (Mri_100.compatible_ring_filtrations.com_101 hn _).1 (hx t) a ha
  rw [IterateGrowthBounds.map_top_unit, inf_top_eq] at e
  have part : ∀ {T : M.Sub Unit}, Mri_100.filtration_pair_compatible_1 c.z c.z' T → F (x ⊓ IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ T) ≤ F x ⊓ T := fun hT =>
    le_inf (F.monotone inf_le_left) (hF.iterate_le_of_le_cutoff hT inf_le_right)
  exact le_antisymm (e.le.trans (sup_le_sup (part (hk.1 a)) (part (hk.2 (-a))))) (sup_le inf_le_left inf_le_left)

end GeneratorPreservingMap

end weighted_atlas_transform.PolynomialDistribution_1
end Ari_102

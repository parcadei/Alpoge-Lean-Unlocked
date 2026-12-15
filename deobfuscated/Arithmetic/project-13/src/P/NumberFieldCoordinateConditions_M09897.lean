module

public import P.ExistsResidueSpecialization_M99512
public import P.PairedIntegralsEqDiagonal_M44720
import P.MatrixActionSmul_M23618
import P.HomogeneousIdealVanishesSmul_M42680

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {a₂ : AdmissibleSubobjectAction (residue_linear_subgroup p) N}
open EquivariantVectorCovectorFamily
def local_derivation_defect (x x' z : M.F) : ℝ := -(matrix_family_bilinear_form z x + matrix_family_bilinear_form z x')
structure EquivariantFiltrationFamily (X : EquivariantVectorCovectorFamily a) (ε : ℝ) where
  H : finite_coordinate_space p → M.F
  dual_equivariant : ∀ (g : residue_linear_subgroup p) j, j ≠ 0 → a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) (H j) = H (g.1 j)
  h_smul : ∀ (c : ZMod p) j, c ≠ 0 → H (c • j) = H j
  tail : ∀ A, dist (H (e p 0)) ((H (e p 0)).prime_weight_bound_of_uniform_estimate A) ≤ dist X.equivariant_pairing_2 (X.equivariant_pairing_2.prime_weight_bound_of_uniform_estimate A) + ε
  norm : |isi_100 (H (e p 0)) - isi_100 X.equivariant_pairing_2| ≤ ε
  mean : |(H (e p 0)).mul_volume_ball_le_lintegral_of_circle_average| ≤ ε
  local_derivation_defect_le : ∀ i ≤ 2, local_derivation_defect (X.f i) (X.h i) (H (e p 0)) ≤ ε
  pairing_sum_error : |matrix_family_bilinear_form (H (e p 0)) (X.f 0) + matrix_family_bilinear_form (H (e p 0)) (X.f 1) - (p + 1) * isi_100 (X.f 0) ^ 2| ≤ ε
  energy_gap_le_perturbed_norm_sq : (p ^ 2 + p + 1) * (X.exists_aeval_compatible_specialization - p * isi_100 (X.f 0) ^ 2) ≤
    projective_family_weight_2 (fun s => H (projective_line_vector_1 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 + ε
namespace EquivariantFiltrationFamily
variable {X : EquivariantVectorCovectorFamily a} {ε : ℝ} (Φ : EquivariantFiltrationFamily X ε)
abbrev H₀ : M.F := Φ.H (e p 0)
def b : M.F := transcendence_under_algebraic_extension fun n => Φ.H (e p n)
def block_diagonal_adjoint : M.F := Φ.b ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.h 0
def sig : M.F := Φ.H₀ ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.V'
def g : ℝ := matrix_family_bilinear_form Φ.H₀ (X.f 0) - (p + 1) * isi_100 (X.f 0) ^ 2 / 2
def equivariant_expansion_condition (G : EquivariantVectorCovectorFamily a) (η : ℝ) : Prop := ∀ i ≤ 2, local_derivation_defect (G.f i) (G.h i) Φ.H₀ ≤ η
def AlgebraicCoordinateData (η : ℝ) (Z : M.F) : Prop :=
  X.local_height_condition_on_valuation_subring 0 Z → ∑ s, matrix_family_bilinear_form (X.F (projective_line_vector_1 s)) Z - η * isi_100 Z ≤ matrix_family_bilinear_form Φ.H₀ Z
def RelationTerm (η : ℝ) (Y : EquivariantVectorCovectorFamily a) : Prop :=
  X.local_height_condition_on_valuation_subring 0 (Y.f 0) → Y.exists_aeval_compatible_specialization ≤ X.exists_aeval_compatible_specialization + 2 * (p + 1) * matrix_family_bilinear_form Φ.H₀ (Y.f 0 ⊞₂ X.h 0) +
    2 * ((p + 1) * isi_100 (Y.f 0 ⊞₂ X.h 0)) ^ 2 + η * (1 + isi_100 (Y.f 0 ⊞₂ X.h 0)) ^ 2
def UniformTestBounds (η : ℝ) : Prop :=
  ∀ (N : Fin_101.{0} K) (φ : M.toint_102.Hom N.toint_102)
    (h : ∀ ι [Fintype ι] (A : M.Sub ι), Fin_101.eta_100 (M := N) (φ.app ι A) = Fin_101.eta_100 A) (n n' : N.F), Mri_100.compatible_ring_filtrations n n' →
    (∀ x, Mri_100.weighted_witt_matrix_condition n n' (Fin_101.map_mem_cone_of_maps_generators φ (h Unit) x)) →
    ∑ s, matrix_family_bilinear_form (Fin_101.map_mem_cone_of_maps_generators φ (h Unit) (X.F (projective_line_vector_1 s))) n - η * isi_100 n ≤ matrix_family_bilinear_form (Fin_101.map_mem_cone_of_maps_generators φ (h Unit) Φ.H₀) n
theorem exists_coordinate_basis_extension : sequence_condition fun n => Φ.H (e p n) := fun i j =>
  ⟨a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding (residue_elementary_transform p i j)), PrimeMeasureBounds_5.isometry_adjoint_action a _, PrimeMeasureBounds_5.matrix_action_smul a _, fun n => by
    rw [Φ.dual_equivariant _ _ (exponent_ne_zero_1 n), PrimeMeasureBounds_5.residue_transform_basis_swap]⟩
theorem subgroup_fixes_base (g : residue_linear_subgroup p) : a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) Φ.b = Φ.b := by
  refine Φ.exists_coordinate_basis_extension.fixed_of_eventually_fixed_isometry (PrimeMeasureBounds_5.isometry_adjoint_action a _) ?_
  filter_upwards [g.2] with n hn
  rw [Φ.dual_equivariant _ _ (exponent_ne_zero_1 n), hn]
theorem block_adjoint_fixed (g : residue_linear_subgroup p) : a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) Φ.block_diagonal_adjoint = Φ.block_diagonal_adjoint := by
  rw [block_diagonal_adjoint, PrimeMeasureBounds_5.involution_span_identity, PrimeMeasureBounds_5.matrix_action_smul, Φ.subgroup_fixes_base, PrimeMeasureBounds_5.reindex_fixes_origin_1]
variable [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1)
open PrimeDensity_6
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
include hM in
theorem exists_hom_of_period_map (i : AdmissibleActionHom a a₂) : ∃ Φ' : EquivariantFiltrationFamily (X.coordinate_le_of_le i) ε, ∀ j, Φ'.H j = i.adjoint_sub_eq_smul_imaginary_unit (Φ.H j) := by
  refine ⟨{
    H j := i.adjoint_sub_eq_smul_imaginary_unit (Φ.H j)
    dual_equivariant g j hj := by rw [← i.map_action_1, Φ.dual_equivariant g j hj]
    h_smul c j hc := by rw [Φ.h_smul c j hc]
    tail A := by
      rw [pairing_map_eq, dist_prime_weight_invariant, dist_prime_weight_invariant]
      exact Φ.tail A
    norm := by
      rw [pairing_map_eq, integrality_test_transfer, integrality_test_transfer]
      exact Φ.norm
    mean := by
      rw [action_preserves_projection]
      exact Φ.mean
    local_derivation_defect_le n hn := by simpa only [local_derivation_defect, map_equivariant_family_apply, reindex_height_apply, adjoint_preserves_pairing] using Φ.local_derivation_defect_le n hn
    pairing_sum_error := by simpa only [map_equivariant_family_apply, adjoint_preserves_pairing, integrality_test_transfer] using Φ.pairing_sum_error
    energy_gap_le_perturbed_norm_sq := ?_ }, fun _ => rfl⟩
  simpa only [specialization_preserved_by_inclusion, map_equivariant_family_apply, reindex_height_apply, integrality_test_transfer, ← homogeneous_ideal_vanishes_smul, ← rank_bound_of_infinite_field, projective_weight_map] using Φ.energy_gap_le_perturbed_norm_sq
def map (i : AdmissibleActionHom a a₂) : EquivariantFiltrationFamily (X.coordinate_le_of_le i) ε := (Φ.exists_hom_of_period_map hM i).choose
theorem map_component (i : AdmissibleActionHom a a₂) (j) : (Φ.map hM i).H j = i.adjoint_sub_eq_smul_imaginary_unit (Φ.H j) := (Φ.exists_hom_of_period_map hM i).choose_spec j
theorem map_b_eq_action (i : AdmissibleActionHom a a₂) : (Φ.map hM i).b = i.adjoint_sub_eq_smul_imaginary_unit Φ.b := by
  rw [b, b, Φ.exists_coordinate_basis_extension.isometry_map_sequence_limit (isometry_adjoint_action_1 i)]
  exact congrArg transcendence_under_algebraic_extension (funext fun n => Φ.map_component hM i _)
theorem map_block_diagonal_adjoint_1 (i : AdmissibleActionHom a a₂) : (Φ.map hM i).block_diagonal_adjoint = i.adjoint_sub_eq_smul_imaginary_unit Φ.block_diagonal_adjoint := by
  rw [block_diagonal_adjoint, block_diagonal_adjoint, map_b_eq_action, rank_bound_of_infinite_field, homogeneous_ideal_vanishes_smul]
  rfl
theorem map_sig (i : AdmissibleActionHom a a₂) : (Φ.map hM i).sig = i.adjoint_sub_eq_smul_imaginary_unit Φ.sig := by
  rw [sig, sig, H₀, map_component, rank_bound_of_infinite_field, homogeneous_ideal_vanishes_smul, transport_covector_eq_adjoint]
theorem expansion_condition_map (i : AdmissibleActionHom a a₂) {G η} (h : Φ.equivariant_expansion_condition G η) : (Φ.map hM i).equivariant_expansion_condition (G.coordinate_le_of_le i) η := fun n hn => by
  simpa only [local_derivation_defect, map_component, map_equivariant_family_apply, reindex_height_apply, adjoint_preserves_pairing] using h n hn
end EquivariantFiltrationFamily
def EquivariantFiltrationFamily.Num_100 {X : EquivariantVectorCovectorFamily a₂} (Φ : EquivariantFiltrationFamily X 0) (i : AdmissibleActionHom a a₂) : Prop :=
  (∀ Z, Φ.AlgebraicCoordinateData 0 (i.adjoint_sub_eq_smul_imaginary_unit Z)) ∧ ∀ Y : EquivariantVectorCovectorFamily a, Φ.RelationTerm 0 (Y.coordinate_le_of_le i)

end Ari_102.PrimeLocalAnalysis

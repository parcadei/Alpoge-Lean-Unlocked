module

public import P.MeasureConditionOfPerfectResidue_M97127
public import P.Cone_M52225
import P.PairingEqZeroOfPrimeSupport_M10397
import P.FiltrationEstimateOfIndep_M42771

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K] [IsAlgClosed K]
open EquivariantVectorCovectorFamily
structure LocalMatrixApproximation (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [Infinite K] [CharP K p]
    [PerfectRing K p] [Algebra (ZMod p) K] : Type 1 where
  S : ScaleStepHypotheses K (residue_linear_subgroup p)
  X : EquivariantVectorCovectorFamily S.src.a
  X' : EquivariantVectorCovectorFamily S.tgt.a
  operator_relations_of_anticommutation : S.d.PrescribedLocalFactors X X'
  B : FundamentalIntervalMeasure X'
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] in
theorem Ext.bound_of_prescribed_local_factors {S T : ScaleStepHypotheses K (residue_linear_subgroup p)} (E : Ext S T) {X : EquivariantVectorCovectorFamily S.src.a}
    {X' : EquivariantVectorCovectorFamily S.tgt.a} (h : S.d.PrescribedLocalFactors X X') : T.d.PrescribedLocalFactors (X.coordinate_le_of_le E.i) (X'.coordinate_le_of_le E.i') :=
  ⟨(congrArg E.i'.adjoint_sub_eq_smul_imaginary_unit h.1).trans (E.comm _).symm, (congrArg E.i'.adjoint_sub_eq_smul_imaginary_unit h.2).trans (E.comm _).symm⟩

namespace LocalMatrixApproximation
variable (σ : LocalMatrixApproximation K p)
@[reducible] def push {T : ScaleStepHypotheses K (residue_linear_subgroup p)} (E : Ext σ.S T) : LocalMatrixApproximation K p :=
  ⟨T, σ.X.coordinate_le_of_le E.i, σ.X'.coordinate_le_of_le E.i', E.bound_of_prescribed_local_factors σ.operator_relations_of_anticommutation, σ.B.map σ.S.tgt.one E.i'⟩
@[reducible] def exists_dual_coordinate_expansion : LocalMatrixApproximation K p :=
  ⟨σ.S.exists_residue_specialization (local_component_lifting p), σ.X.exists_dual_coordinate_expansion, σ.X'.exists_dual_coordinate_expansion, σ.operator_relations_of_anticommutation.exists_dual_coordinate_expansion, σ.B.exists_dual_coordinate_expansion σ.S.tgt.one⟩
structure BaseChangeCompatibility (Y : EquivariantVectorCovectorFamily σ.S.src.a) (γ : galois_weight_type (p := p)) : Prop where
  compat : theta_transformation_law σ.X Y
  operator_relations_of_anticommutation : σ.S.d.PrescribedLocalFactors Y (σ.B.frame_vanishing_and_independence γ)
theorem base_change_compatibility_smul (l : ℝ≥0) : σ.BaseChangeCompatibility (l • σ.X) (.const l) where
  compat := by simpa only [EquivariantVectorCovectorFamily.one_smul_family] using σ.X.theta_transformation_refl.smul 1 l
  operator_relations_of_anticommutation := ⟨(σ.B.constant_frame_equiv_smul l).1.trans (by simp [σ.operator_relations_of_anticommutation.1]; exact (adjoint_map_nnreal_smul _ l _).symm),
    (σ.B.constant_frame_equiv_smul l).2.trans (by simp [σ.operator_relations_of_anticommutation.2]; exact (adjoint_map_nnreal_smul _ l _).symm)⟩

theorem BaseChangeCompatibility.push {σ : LocalMatrixApproximation K p} {Y γ} (h : σ.BaseChangeCompatibility Y γ) {T} (E : Ext σ.S T) :
    (σ.push E).BaseChangeCompatibility (Y.coordinate_le_of_le E.i) γ :=
  ⟨(transformation_law_reindex_iff E.i).2 h.compat, σ.B.frame_coordinate_commutes σ.S.tgt.one E.i' γ ▸ E.bound_of_prescribed_local_factors h.operator_relations_of_anticommutation⟩

theorem BaseChangeCompatibility.exists_dual_coordinate_expansion {σ : LocalMatrixApproximation K p} {Y γ} (h : σ.BaseChangeCompatibility Y γ) : σ.exists_dual_coordinate_expansion.BaseChangeCompatibility Y.exists_dual_coordinate_expansion γ :=
  ⟨h.compat.exists_dual_coordinate_expansion, σ.B.dual_expansion_commutes_with_frame σ.S.tgt.one γ ▸ h.operator_relations_of_anticommutation.exists_dual_coordinate_expansion⟩

private theorem local_derivation_defect_le {l : ℝ≥0} (hl : 0 < l) (Φ : EquivariantFiltrationFamily (l • σ.X) 0) : Φ.equivariant_expansion_condition σ.X 0 := by
  intro i hi
  have k := Φ.local_derivation_defect_le i hi
  simp only [local_derivation_defect, smul_family_apply, covector_eval_smul, matrix_family_bilinear_form_smul_right] at k ⊢
  nlinarith [(mod_cast hl : (0 : ℝ) < l)]

theorem tendsto_zero_of_le_finset_sum {Y γ} (h : σ.BaseChangeCompatibility Y γ) (Φ : EquivariantFiltrationFamily Y 0)
    (hK : local_derivation_defect (σ.X.f 2) (σ.X.h 2) Φ.H₀ ≤ 0) : Y.S ^ 2 = γ.galois_weight_expression σ.B.m :=
  PrimeIntegration_1.tendsto_zero_of_le_finset_sum Φ σ.S.src.one σ.S.tgt.one σ.operator_relations_of_anticommutation σ.B hK h.operator_relations_of_anticommutation

theorem frame_integrality_bounds {l : ℝ≥0} (hl : measure_scale_condition p σ.B.m l) (Φ : EquivariantFiltrationFamily (l • σ.X) 0) :
    let P := σ.B.frame_vanishing_and_independence (galois_weight_type.const l).bounded_sum_nat_ceil
    isi_100 (P.f 1) ^ 2 ≤ matrix_family_bilinear_form (σ.S.d.adjoint_sub_eq_smul_imaginary_unit Φ.H₀) (P.f 1) ∧
      isi_100 (P.f 1) ^ 2 =
        (p + 1) ^ 2 * isi_100 ((l • σ.X).f 0) ^ 2 / 4 + (l • σ.X).S ^ 2 / 2 - (p + 1) * Φ.g :=
  PrimeIntegration_1.frame_integrality_bounds Φ σ.S.src.one σ.S.tgt.one σ.operator_relations_of_anticommutation σ.B (σ.local_derivation_defect_le hl.1 Φ 2 le_rfl) hl
    (σ.base_change_compatibility_smul l).operator_relations_of_anticommutation

theorem frame_integrality_bound {l : ℝ≥0} (hl : measure_scale_condition p σ.B.m l) (Φ : EquivariantFiltrationFamily (l • σ.X) 0) :
    let γ : galois_weight_type (p := p) := .const l
    isi_100 Φ.block_diagonal_adjoint ^ 2 = (l • σ.X).S ^ 2 / 2 ∧
      σ.S.d.adjoint_sub_eq_smul_imaginary_unit Φ.H₀ = σ.S.d.adjoint_sub_eq_smul_imaginary_unit Φ.b ⊞₂ (σ.B.frame_vanishing_and_independence γ.bounded_sum_nat_ceil).f 1 ∧
      matrix_family_bilinear_form (σ.S.d.adjoint_sub_eq_smul_imaginary_unit Φ.H₀) (σ.S.d.adjoint_sub_eq_smul_imaginary_unit Φ.b) = matrix_family_bilinear_form Φ.H₀ Φ.b ∧
      σ.S.d.adjoint_sub_eq_smul_imaginary_unit Φ.sig = σ.S.d.adjoint_sub_eq_smul_imaginary_unit Φ.block_diagonal_adjoint ⊞₂ σ.B.norm_kronecker_eq_mul γ.root_enumeration_certificate_at_scale_1 γ.galois_weight_kernel 1 ∧
      ∀ δ i, 1 ≤ i → (σ.B.frame_vanishing_and_independence δ).local_height_condition_on_valuation_subring i (σ.S.d.adjoint_sub_eq_smul_imaginary_unit Φ.block_diagonal_adjoint) ∧
        matrix_family_bilinear_form (σ.S.d.adjoint_sub_eq_smul_imaginary_unit Φ.block_diagonal_adjoint) ((σ.B.frame_vanishing_and_independence δ).f i) = 0 :=
  let ⟨h₁, h₂⟩ := σ.frame_integrality_bounds hl Φ
  PrimeMeasureEstimates_3.frame_integrality_bound Φ σ.S.src.one σ.S.tgt.one σ.operator_relations_of_anticommutation (σ.local_derivation_defect_le hl.1 Φ) (σ.base_change_compatibility_smul l).operator_relations_of_anticommutation h₁ h₂

end LocalMatrixApproximation

end Ari_102.PrimeLocalAnalysis

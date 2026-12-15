module

public import P.ExistsResidueSpecialization_M99512
import P.EnergyGapLePerturbedNormSq_M11474
import P.ExistsExtensionOfBoxCondition_M98951

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100 EquivariantPrimeFamilies

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {b : AdmissibleSubobjectAction (residue_linear_subgroup p) N}
namespace EquivariantVectorCovectorFamily
def compatible_submonoid (A B Y : EquivariantVectorCovectorFamily a) : ℝ :=
  -matrix_family_bilinear_form (Y.change_box_modulus (1 : ZMod p)) (A.change_box_modulus (0 : ZMod p) ⊞₂ B.change_box_modulus OnePoint.infty)
variable {X Y Z L A B : EquivariantVectorCovectorFamily a}
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
theorem theta_transformation_law.line_derivative_pairing_nonnegative (h : theta_transformation_law X Y) : 0 ≤ has_line_deriv_at_pairing X Y := by
  have := (Y.compatible_pair_of_ne_1 coe_zero_ne_infty).bilinear_le_adjoint_transform (X.change_box_modulus (1 : ZMod p))
  rw [pairing_change_box_modulus h zero_ne_one'.symm, pairing_change_box_modulus h infty_ne_one.symm] at this
  linarith
theorem Le.pairing_le_of_theta_law (h : Le X Y) (hX : theta_transformation_law X Z) (hY : theta_transformation_law Y Z) : has_line_deriv_at_pairing X Z ≤ has_line_deriv_at_pairing Y Z := by
  obtain ⟨W, hW⟩ := h
  have matrix_field_condition := hW.theta_law_of_scalar_retraction_1 hX hY
  rw [hW.has_line_deriv_at_pairing hX matrix_field_condition]
  exact le_add_of_nonneg_right matrix_field_condition.line_derivative_pairing_nonnegative
theorem compatible_pair_eq_neg_bilinear_form (A B Y : EquivariantVectorCovectorFamily a) {s t u} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u) :
    compatible_submonoid A B Y = -matrix_family_bilinear_form (Y.change_box_modulus u) (A.change_box_modulus s ⊞₂ B.change_box_modulus t) := by
  obtain ⟨g, hg⟩ := change_modulus_transport (a := a) coe_zero_ne_infty zero_ne_one' infty_ne_one h₁ h₂ h₃
  rw [compatible_submonoid, ← bilinear_form_invariant (a := a) g, shadow_map_add_pair, (hg A).1, (hg B).2.1, (hg Y).2.2]
theorem compatible_submonoid_comm (A B Y : EquivariantVectorCovectorFamily a) : compatible_submonoid A B Y = compatible_submonoid B A Y := by
  rw [compatible_pair_eq_neg_bilinear_form B A Y coe_zero_ne_infty.symm infty_ne_one zero_ne_one', binary_sum_comm, compatible_submonoid]
theorem compatible_submonoid_congr {A' B' C : EquivariantVectorCovectorFamily a} (hA : ScalarRetractionFamily A C A') (hB : ScalarRetractionFamily B C B') (hAB : theta_transformation_law A B) (Y) :
    compatible_submonoid A' B' Y = compatible_submonoid A B Y := by
  rw [compatible_submonoid, hA.change_box_modulus, hB.change_box_modulus, HomogeneousEliminationData.add_elimination_cancel (C.compatible_pair_of_ne_1 coe_zero_ne_infty) (elimination_of_distinct_parameters hA.1 coe_zero_ne_infty)
    (theta_transform_change_modulus hB.1 coe_zero_ne_infty), compatible_submonoid]
theorem compatible_submonoid_smul (s t : ℝ≥0) (A B Y : EquivariantVectorCovectorFamily a) : compatible_submonoid (s • A) (s • B) (t • Y) = s * t * compatible_submonoid A B Y := by
  rw [compatible_submonoid, compatible_submonoid, change_box_modulus_smul_weight, change_box_modulus_smul_weight, change_box_modulus_smul_weight, ← smul_metric_cone_box, bilinear_form_smul_invariant]
  ring
theorem compatible_submonoid_eq_half_pairing (h : ScalarRetractionFamily B Z A) (int_109 : theta_transformation_law Z Y) : compatible_submonoid A B Y = has_line_deriv_at_pairing Z Y / 2 := by
  rw [compatible_submonoid, h.symm.change_box_modulus, HomogeneousEliminationData.presentation_support_restriction (B.compatible_pair_of_ne_1 coe_zero_ne_infty) (elimination_of_distinct_parameters h.1.symm coe_zero_ne_infty), matrix_family_pairing_comm,
    pairing_change_box_modulus int_109 zero_ne_one']
  ring
theorem compatible_submonoid_subadditive {A₁ A₂ B₁ B₂} (hA : ScalarRetractionFamily A₁ A₂ A) (hB : ScalarRetractionFamily B₁ B₂ B) (h₁₁ : theta_transformation_law A₁ B₁)
    (h₁₂ : theta_transformation_law A₁ B₂) (h₂₁ : theta_transformation_law A₂ B₁) (h₂₂ : theta_transformation_law A₂ B₂) (Y) :
    compatible_submonoid A B Y ≤ compatible_submonoid A₁ B₁ Y + compatible_submonoid A₂ B₂ Y := by
  have ne := coe_zero_ne_infty (p := p)
  rw [compatible_submonoid, compatible_submonoid, compatible_submonoid, hA.change_box_modulus, hB.change_box_modulus, HomogeneousEliminationData.partial_add_interchange (A₂.compatible_pair_of_ne_1 ne) (B₂.compatible_pair_of_ne_1 ne.symm) (elimination_of_distinct_parameters hA.1 ne)
    (theta_transform_change_modulus h₂₁.symm ne) (theta_transform_change_modulus h₁₂ ne.symm) (elimination_of_distinct_parameters hB.1 ne.symm) (theta_transform_change_modulus h₂₂ ne.symm)]
  linarith [pairing_box_add_of_opposite (Y.change_box_modulus (1 : ZMod p)) (A₁.change_box_modulus (0 : ZMod p) ⊞₂ B₁.change_box_modulus OnePoint.infty)
    (A₂.change_box_modulus (0 : ZMod p) ⊞₂ B₂.change_box_modulus OnePoint.infty)]
theorem compatible_submonoid_subadditive_1 {Y₁ Y₂} (h : ScalarRetractionFamily Y₁ Y₂ Y) (A B) : compatible_submonoid A B Y ≤ compatible_submonoid A B Y₁ + compatible_submonoid A B Y₂ := by
  rw [compatible_submonoid, compatible_submonoid, compatible_submonoid, h.change_box_modulus, matrix_family_pairing_comm, matrix_family_pairing_comm (Y₁.change_box_modulus _), matrix_family_pairing_comm (Y₂.change_box_modulus _)]
  linarith [pairing_box_add_of_opposite (A.change_box_modulus (0 : ZMod p) ⊞₂ B.change_box_modulus OnePoint.infty) (Y₁.change_box_modulus (1 : ZMod p)) (Y₂.change_box_modulus (1 : ZMod p))]
theorem le_of_pairing_gap (h : theta_transformation_law X Z) (hN : compatible_submonoid Z X X ≤ (has_line_deriv_at_pairing Z X - has_line_deriv_at_pairing X X) / 2) : Le X Z := by
  refine equivariant_family_relation.le (fun s t u hst finite_family_of_valuation_bound => ?_) h.symm
  rcases eq_or_ne t u with rfl | htu
  · rfl
  · exact change_modulus_sum_identity h.symm hst finite_family_of_valuation_bound (compatible_pair_eq_neg_bilinear_form Z X X hst finite_family_of_valuation_bound htu ▸ hN)
variable [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1)
include hM
theorem CompatibleThetaPair.le {P : EquivariantVectorCovectorFamily a} (h : CompatibleThetaPair X P) : Le X P ∧ Le P ((p : ℝ≥0) • X) := by
  refine ⟨le_of_pairing_gap h.compat (theta_pair_bilinear_bound hM h coe_zero_ne_infty _), ?_⟩
  have hp : (p : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have e : (p : ℝ≥0) • (p : ℝ≥0)⁻¹ • P = P := by rw [EquivariantVectorCovectorFamily.smul_smul_1, mul_inv_cancel₀ hp, EquivariantVectorCovectorFamily.one_smul_family]
  have hc : theta_transformation_law ((p : ℝ≥0)⁻¹ • P) X := by simpa only [EquivariantVectorCovectorFamily.one_smul_family] using h.compat.symm.smul (p : ℝ≥0)⁻¹ 1
  simpa only [e] using (le_of_pairing_gap hc (scaled_theta_pair_bound hM (e.symm ▸ h) hc coe_zero_ne_infty _)).smul p
end EquivariantVectorCovectorFamily

end Ari_102.PrimeLocalAnalysis

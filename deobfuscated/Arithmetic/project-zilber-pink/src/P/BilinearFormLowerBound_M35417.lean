module
public import P.FiniteFiberMapEqModification_M81457

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace com_125.Field.subspace_bound_condition
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform

variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem bilinear_form_lower_bound_2 (s w : OnePoint K) (z : M.F) {ξ : scalar_extension_condition_1 p M} (hξ : ξ.transcendental_parameter_condition) :
    TranscendentalParameter.estimate_of_single_depth_weight s z ξ - ξ.coefficient_bound_of_algebraic_independence ≤ matrix_family_bilinear_form (ξ.exi_113 w) z := by
  obtain ⟨b, hb⟩ : ∃ b : OnePoint K, b ≠ s := exists_ne s
  have h := marked_fiber_dichotomy_of_val_le_two p hb.symm z 0 hξ
  rw [TranscendentalParameter.estimate_zero, MetricCone.box_zero_eq_top] at h
  have h2 := TranscendentalParameter.bilinear_form_le_specialization ξ (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ z) w
  rw [TranscendentalParameter.recover_lattice_coordinate] at h2
  linarith

end com_125.Field.subspace_bound_condition

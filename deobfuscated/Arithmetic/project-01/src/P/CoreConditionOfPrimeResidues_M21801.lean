import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)
open Ari_102.Pri_101 (BoundedLatticePairs)

theorem core_condition_of_prime_residues : core_uniqueness := by
  intro exists_ad_nilpotent_eigenvector_of_row_pairings height_bihomogeneous_le A n ι _ _ K dep
  refine ⟨fun z s t b => ?_, fun U x hU => ?_⟩
  · intro P hP E hE h hh
    have hL := exists_ad_nilpotent_eigenvector_of_row_pairings K.S P (normalized_weight_polynomial K dep z) E hP (((height_bihomogeneous_le K).2 dep z z).2.2.2.2.1 P) hE
    change ((A.exists_residue_specialization P).act.hom h).app Unit ((K.S.field_range_le_of_ratios_generate (normalized_weight_polynomial K dep z) (G.wt dep s t) P E).step b) =
      (K.S.field_range_le_of_ratios_generate (normalized_weight_polynomial K dep z) (G.wt dep s t) P E).step b
    rw [← NormalizedMeasureAction.action_step, ← NormalizedMeasureAction.smul_eq_left_mul_matrix, hL.fix _ h hh]
  · intro P hP E hE h hh
    induction x with
    | atom i => exact hU i P hP E hE h hh
    | sup x y ihx ihy =>
      change ((A.exists_residue_specialization P).act.hom h).app Unit (x.eval _ ⊔ y.eval _) = x.eval _ ⊔ y.eval _
      rw [int_102.Hom.app_sup, ihx, ihy]
    | inf x y ihx ihy =>
      change ((A.exists_residue_specialization P).act.hom h).app Unit (x.eval _ ⊓ y.eval _) = x.eval _ ⊓ y.eval _
      rw [int_102.Hom.app_inf, ihx, ihy]

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

module

public import P.FiltrationSplitIff_M66584
public import P.PairingLeAndNormEq_M20991

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.Mri_100.IntegrableFunctions_2
open MetricCone
variable {L : Type*} [CompleteValuedLattice L]

section Icc
variable {b a : L} [hba : Fact (b ≤ a)]

theorem relative_meet_value_eq_sub (T : Icc b a) (U : L) :
    val (T ⊓ valuation_model_of_spanning_family b a U) = val (T.1 ⊓ U) - val (b ⊓ U) := by
  have hb : b ≤ T.1 := T.2.1
  have hT : (T ⊓ valuation_model_of_spanning_family b a U).1 = T.1 ⊓ U ⊔ b := by
    change T.1 ⊓ (U ⊓ a ⊔ b) = T.1 ⊓ U ⊔ b
    rw [← inf_sup_assoc_of_le _ hb, ← inf_assoc, inf_eq_left.2 (inf_le_left.trans T.2.2)]
  have hm := Con_101.sym_101 (T.1 ⊓ U) b
  rw [inf_right_comm, inf_eq_right.2 hb] at hm
  rw [CompleteValuedLattice.interval_value_formula, hT]
  linarith

theorem relative_bilinear_form_eq_sub (T : Icc b a) (x : Mri_100 L) :
    matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top T) (exists_residue_specialization b a x) = matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top T.1) x - matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top b) x := by
  rw [step_pairing_eq_integral, step_pairing_eq_integral, step_pairing_eq_integral,
    ← integral_sub (integrable_meet_step_sub _ _) (integrable_meet_step_sub _ _)]
  congr 1
  ext c
  have hs : (exists_residue_specialization b a x).step c = valuation_model_of_spanning_family b a (x.step c) := by
    unfold Mri_100.exists_residue_specialization
    exact Mri_100.map_filtration_step_1 _ _ _ _ _ _ _
  rw [hs, relative_meet_value_eq_sub, CompleteValuedLattice.interval_value_formula]
  split_ifs <;> ring

theorem specialization_value_eq_pairing_sub (x : Mri_100 L) : (exists_residue_specialization b a x).mul_volume_ball_le_lintegral_of_circle_average = matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top a) x - matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top b) x := by
  rw [← pairing_top_eq, relative_bilinear_form_eq_sub]
  rfl

variable {x x' : Mri_100 L}

end Icc

end Ari_102.Mri_100.IntegrableFunctions_2

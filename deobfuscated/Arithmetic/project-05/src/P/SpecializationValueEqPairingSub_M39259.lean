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

theorem relative_meet_value_eq_sub (T : Icc b a) (U : L) : val (T ⊓ valuation_model_of_spanning_family b a U) = val (T.1 ⊓ U) - val (b ⊓ U) := by
  have h₁ : T.1 ⊓ (U ⊓ a ⊔ b) = b ⊔ T.1 ⊓ U := by
    rw [inf_comm, sup_comm, sup_inf_assoc_of_le _ T.2.1, inf_assoc, inf_eq_right.2 T.2.2, inf_comm]
  have h₂ := Con_101.sym_101 b (T.1 ⊓ U)
  rw [← inf_assoc, inf_eq_left.2 T.2.1] at h₂
  change val (T.1 ⊓ (U ⊓ a ⊔ b)) - val b = _
  rw [h₁]
  linarith

theorem relative_bilinear_form_eq_sub (T : Icc b a) (x : Mri_100 L) : matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top T) (exists_residue_specialization b a x) = matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top T.1) x - matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top b) x := by
  simp only [step_pairing_eq_integral]
  rw [← integral_sub (integrable_meet_step_sub _ x) (integrable_meet_step_sub _ x)]
  refine integral_congr_ae (.of_forall fun c => ?_)
  have h := relative_meet_value_eq_sub T (x.step c)
  have h' := CompleteValuedLattice.interval_value_formula T
  dsimp only
  rw [show (exists_residue_specialization b a x).step c = valuation_model_of_spanning_family b a (x.step c) from rfl]
  split_ifs <;> linarith

theorem specialization_value_eq_pairing_sub (x : Mri_100 L) : (exists_residue_specialization b a x).mul_volume_ball_le_lintegral_of_circle_average = matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top a) x - matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top b) x := by
  rw [← pairing_top_eq, relative_bilinear_form_eq_sub]
  rfl

variable {x x' : Mri_100 L}

end Icc

end Ari_102.Mri_100.IntegrableFunctions_2

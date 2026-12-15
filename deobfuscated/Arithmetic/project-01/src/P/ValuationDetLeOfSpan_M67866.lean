import P.Core_M98206
import P.CoefficientDegreeCondition_M05632
import P.SumPullbackEqOfBilinearFormEq_M58490
import P.CoeffMulSubExtremesMem_M37326
import P.RationalSymplecticTransport_M56999

namespace TupleClosureAxioms.H

open NumberField int_106 PairedCoreHypotheses Matrix Complex

def FilteredCoefficientConditions (Φ : ℕ → ℕ) : Prop := Computable Φ ∧ Monotone Φ

variable {f g : ℕ → ℕ}

theorem valuation_two_family_condition.smooth_mollifier_commutator_deriv_bound (h : valuation_two_family_condition f) : FilteredCoefficientConditions f := ⟨h.1, h.2.1⟩

theorem filtered_coefficients_const (k : ℕ) : FilteredCoefficientConditions fun _ => k := ⟨.const _, monotone_const⟩

theorem identity_filtered_coefficients : FilteredCoefficientConditions fun n => n := ⟨.id, monotone_id⟩

theorem FilteredCoefficientConditions.add (h : FilteredCoefficientConditions f) (k : FilteredCoefficientConditions g) : FilteredCoefficientConditions fun n => f n + g n := ⟨IntegralExtension_3.add_residue_representatives h.1 k.1, h.2.add k.2⟩

theorem FilteredCoefficientConditions.mul (h : FilteredCoefficientConditions f) (k : FilteredCoefficientConditions g) : FilteredCoefficientConditions fun n => f n * g n :=
  ⟨IntegralExtension_3.coeff_mul_sub_extremes_mem h.1 k.1, fun _ _ e => Nat.mul_le_mul (h.2 e) (k.2 e)⟩

theorem FilteredCoefficientConditions.pow (h : FilteredCoefficientConditions f) (k : FilteredCoefficientConditions g) : FilteredCoefficientConditions fun n => (f n + 1) ^ g n :=
  ⟨IntegralExtension_3.cartier_operator_pow_sub_pow (IntegralExtension_3.add_residue_representatives h.1 (.const 1)) k.1, fun _ _ e =>
    (Nat.pow_le_pow_left (Nat.succ_le_succ (h.2 e)) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (k.2 e))⟩

theorem FilteredCoefficientConditions.comp (h : FilteredCoefficientConditions f) (k : FilteredCoefficientConditions g) : FilteredCoefficientConditions fun n => f (g n) := ⟨h.1.comp k.1, h.2.comp k.2⟩

theorem valuation_two_family_condition.at (h : valuation_two_family_condition f) (k : FilteredCoefficientConditions g) : FilteredCoefficientConditions fun n => f (g n) := h.smooth_mollifier_commutator_deriv_bound.comp k

theorem FilteredCoefficientConditions.valuation_det_le_of_span (h : FilteredCoefficientConditions f) (k : ∀ n, n < f n) : valuation_two_family_condition f := ⟨h.1, h.2, k⟩

theorem FilteredCoefficientConditions.valuation_family_of_filtered (h : FilteredCoefficientConditions f) : valuation_two_family_condition fun n => f n + n + 1 :=
  ((h.add identity_filtered_coefficients).add (filtered_coefficients_const 1)).valuation_det_le_of_span fun n => by omega

variable {L : Equ_100} [NumberField L] {m n : ℕ}
end TupleClosureAxioms.H

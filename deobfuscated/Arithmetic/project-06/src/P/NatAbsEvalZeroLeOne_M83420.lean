import P.NumField_ENNReal_M46522

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace PrimeEmbeddings

theorem nat_abs_eval_zero_le_one (e : ℕ) (k : Unit) (i : Fin e) : (PolynomialMatrixMethods.ev 0 e k i).natAbs ≤ 1 := by
  rw [PolynomialMatrixMethods.ev_apply_eq_ev_proj]
  rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
  · simp [h]
  · simp [zero_pow h.ne']

end PrimeEmbeddings

theorem finite_index_condition_of_analytic_bound : ∀ (_ : w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.has_analytic_bound), number_field_prime_hypothesis := by
  intro h_arg_12820 A e S hS
  have h := h_arg_12820 A (PolynomialMatrixMethods.ev 0 e) S 1 hS one_ne_zero (PrimeEmbeddings.nat_abs_eval_zero_le_one e)
  simp only [Nat.cast_one, Real.log_one, mul_zero, zero_add, Fintype.card_unit, Fintype.card_fin] at h
  linarith

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions

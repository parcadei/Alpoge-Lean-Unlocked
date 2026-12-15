import P.DedekindFactorialBound_M57941

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField IsDedekindDomain Module

def dedekind_factorial_bound_context_condition : Prop := ∀ (F : Type) [Field F] [NumberField F], 0 ≤ log_discriminant F ∧
  (∀ B B' : ℕ, B ≤ B' → recursive_complexity_bound B F ≤ recursive_complexity_bound B' F) ∧ (∀ B : ℕ, (B : ℝ) ≤ recursive_complexity_bound B F) ∧
  (∀ B c : ℕ, c ≤ B → B * ((1 + Real.log (finrank ℚ F)) ^ c + log_discriminant F) ≤ recursive_complexity_bound B F) ∧
  ∀ B c : ℕ, c * recursive_complexity_bound B F ≤ recursive_complexity_bound (c * B) F

end w_arith.AllDegreesForm_1

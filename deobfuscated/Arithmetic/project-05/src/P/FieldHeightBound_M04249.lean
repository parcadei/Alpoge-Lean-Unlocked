module
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.Computability.Partrec

@[expose] public section

namespace Corollaries_1

open Height Module

def bounded_log_height_encard_bound (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ d J : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    {t : F | logHeight₁ t ≤ J}.encard ≤ B d J

def field_height_bound_2 (d J : ℕ) : ℕ := 3 ^ J * (d * (2 ^ (d + 1) * 9 ^ (d * J) + 1) ^ (d + 1))

def field_height_bound_satisfies_degree_bound : Prop := bounded_log_height_encard_bound field_height_bound_2

def number_field_bound_condition_8 : Prop := Computable₂ field_height_bound_2

end Corollaries_1

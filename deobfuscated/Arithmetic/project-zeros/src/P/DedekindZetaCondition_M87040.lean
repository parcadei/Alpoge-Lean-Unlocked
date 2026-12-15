module

public import Mathlib.NumberTheory.NumberField.DedekindZeta

@[expose] public section

namespace com_125

open NumberField

def number_field_strip_condition (K : Type*) [Field K] [NumberField K] (σ₀ : ℝ) : Prop :=
  ∃ Z : ℂ → ℂ, DifferentiableOn ℂ Z {s : ℂ | σ₀ < s.re} ∧
    (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta K s) ∧
    ∀ s : ℂ, σ₀ < s.re → Z s ≠ 0

def dedekind_zeta_condition_1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], number_field_strip_condition K (1 / 2)

end com_125

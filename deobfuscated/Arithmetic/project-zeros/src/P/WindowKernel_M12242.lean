module

public import Mathlib

@[expose] public section

namespace com_125

open Real MeasureTheory Filter

noncomputable def prime_count_scale (X : ℝ) : ℝ :=
  ∑ p ∈ Finset.Ioc 0 ⌊X⌋₊ with p.Prime, log p * log (X / p)

def prime_error_condition_1 (δ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ x in atTop, ∃ x' ≥ 2 * x,
    ∫ X in x..x', (prime_count_scale X - X) / X ^ 2 ≤ C * x ^ (-δ)

noncomputable def window_kernel (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, (prime_count_scale (exp u) * exp (-u) - 1)

end com_125

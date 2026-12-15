module

public import P.WindowKernel_M12242
public import P.LipschitzOnNonneg_M30865

@[expose] public section

namespace com_125

open Real MeasureTheory Filter Topology

noncomputable def real_measure_profile (y : ℝ) : ℝ :=
  (1 - (max (1 - y) 0) ^ 4) / y

noncomputable def prime_scale_1 (y : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..y, real_measure_profile u

def eventual_prime_scale_difference_bound (δ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ x in atTop, ∃ x' ≥ 2 * x, ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
    ∑ p ∈ S, Real.log p *
        (prime_scale_1 (x / p) / x - prime_scale_1 (x' / p) / x') ≤
      4 * Real.log (x' / x) + C * x ^ (-δ)

def prime_measure_tolerance (δ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ x in atTop, ∃ x' ≥ 2 * x, ∃ Z ≥ x' ^ 2,
    ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, Real.log p *
        (prime_scale_1 (x / p) / x - prime_scale_1 (x' / p) / x') ≤
      4 * Real.log (x' / x) + C * x ^ (-δ)

noncomputable def prime_weight_function : ℝ → ℝ :=
  translated_weight_sum ![12, -24, 12] ![1, 2, 3] window_kernel

end com_125

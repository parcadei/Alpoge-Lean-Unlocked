module
public import Mathlib

@[expose] public section

noncomputable section
namespace com_125

structure LipschitzCutoff (η : ℝ) (e : ℝ → ℝ) : Prop where
  supp : ∀ x, e x ≠ 0 → x ∈ Set.Ioo (1 - η / 4) (1 + η / 2)
  nonneg : ∀ x, 0 ≤ e x
  error_le_half : ∀ x, e x ≤ 1 / 2
  exists_eval_growth_lipschitz : ∀ x y, |e x - e y| ≤ (2 / η + 1) * |x - y|
  low : ∀ x ∈ Set.Icc (1 - η / 8) (1 + η / 8), 1 / 8 ≤ e x

def log_scale_error_1 (e : ℝ → ℝ) (h : ℝ) (r : ℤ) : ℝ := e (Real.exp (r * h))

def log_scale_index (η h : ℝ) : ℕ := ⌈η / h⌉₊

def log_error_term (e : ℝ → ℝ) (η h : ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc (-(log_scale_index η h : ℤ)) (log_scale_index η h), log_scale_error_1 e h r

def log_window_weight (e : ℝ → ℝ) (η h : ℝ) (j₁ j₂ t : ℤ) : ℝ :=
  (∑ j ∈ Finset.Ico j₁ j₂, log_scale_error_1 e h (t - j)) / log_error_term e η h

def log_interval_term (e : ℝ → ℝ) (η h β : ℝ) (j₁ j₂ : ℤ) (μ : ℝ) : ℝ :=
  if 0 < μ then log_window_weight e η h j₁ j₂ ⌊Real.log (μ / β) / h⌋ else 0

def logarithmic_weight (η x : ℝ) : ℝ := max 0 (min (1 + η / 2 - x) (2 * x - 2 + η / 2)) / η

end com_125

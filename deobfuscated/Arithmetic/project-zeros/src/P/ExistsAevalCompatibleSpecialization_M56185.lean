module
public import Mathlib.Data.Real.Basic
public import Mathlib.Logic.Function.Iterate

@[expose] public section

noncomputable section
namespace com_125.RealMeasure_1

def weighted_sequence_term (γ : ℝ) (om : ℕ → ℝ) (i : ℕ) : ℝ := if i = 0 then om 0 + max γ 0 else om (i - 1)

def function_adjusted_bound (γ e : ℝ) (om : ℕ → ℝ) (i : ℕ) : ℝ := max ((weighted_sequence_term γ om i + om i) / 2 - e) 0

def adjusted_scale_bound (e : ℝ) (om : ℕ → ℝ) (i : ℕ) : ℝ := max ((om i + om (i + 1)) / 2 - e) 0

def exists_aeval_compatible_specialization (γ e : ℝ) (om : ℕ → ℝ) : ℕ → ℝ := fun i => (function_adjusted_bound γ e om i + adjusted_scale_bound e om i) / 2

def exists_uniform_auxiliary_parameters (γ e : ℝ) (N : ℕ) : ℕ → ℝ := (exists_aeval_compatible_specialization γ e)^[N] 0

end com_125.RealMeasure_1

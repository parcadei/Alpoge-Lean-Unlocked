module
public import P.RadicalBoundCondition_M07174

@[expose] public section

namespace AbcStatement_1

open NumberField Height IsDedekindDomain Real Module

def naturalRadical_1 (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

def NaturalInequalityAt_1 (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → (c : ℝ) ≤ K * (naturalRadical_1 (a * b * c) : ℝ) ^ (1 + ε)

def SmoothHypersurfaceEstimates : Prop := ∀ ε > 0, ∃ K, NaturalInequalityAt_1 ε K

def computable_natural_inequality_threshold : Prop := ∃ K : ℕ → ℕ, Computable K ∧ ∀ n : ℕ, NaturalInequalityAt_1 (1 / (n + 1)) (K n)

variable {F : Type} [Field F] [NumberField F]

noncomputable def ht (x : F) : ℝ := logHeight₁ x / finrank ℚ F

noncomputable def logarithmicRadical_1 (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def EtaleSolution (d : ℕ) (ε A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + ε) * logarithmicRadical_1 x + A * (1 + log |(discr F : ℝ)|)

def epsilon_bound_condition (ε : ℝ) : Prop := ∀ d, ∃ A, EtaleSolution d ε A

def Uniform_1 : Prop := ∀ ε > 0, epsilon_bound_condition ε

def rational_abc_inequality_4 : Prop := ∃ A : ℕ → ℕ → ℕ, Computable₂ A ∧ ∀ d n : ℕ, EtaleSolution d (1 / (n + 1)) (A d n)

def exists_computable_etale_solution_bound : Prop := ∃ (ε : ℝ) (A : ℕ → ℕ), Computable A ∧ ∀ d, EtaleSolution d ε (A d)

end AbcStatement_1

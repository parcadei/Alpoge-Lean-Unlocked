import P.SharpInequalityAt_M24050

section

noncomputable section
namespace w_arith.Superelliptic_1
open NumberField IsDedekindDomain Module Polynomial AbcStatement_1

section
variable {F : Type} [Field F] [NumberField F]

def mvp_100 (f : F[X]) : ℝ := ∑ i ∈ f.support, ht (f.coeff i)

variable (F) in
def dedekind_constant : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F

end

def Hyperbolic_1 (N m : ℕ) : Prop := N = 2 ∧ 5 ≤ m ∨ N = 3 ∧ 4 ≤ m ∨ 4 ≤ N ∧ 3 ≤ m

def valuation_condition_at_pair (m d : ℕ) (C : ℝ) : Prop := ∀ N, Hyperbolic_1 N m →
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ f : F[X], Squarefree f →
      f.natDegree = m →
    ∀ x y : F, y ^ N = f.eval x → ht x ≤ 17 * dedekind_constant F + 200 * m ^ 2 * (mvp_100 f + 1) + C

def IndependentTriple : Prop := ∀ m d, ∃ C, valuation_condition_at_pair m d C

end w_arith.Superelliptic_1

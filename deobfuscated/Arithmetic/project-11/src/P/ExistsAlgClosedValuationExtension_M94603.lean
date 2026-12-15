import P.UniformBoxBounds_M96119
import P.EtaleSolutionOfCoarsening_M74360

section

noncomputable section
namespace ExplicitBounds_1.LocalArithmetic_1.is_surjective_mod_prime
open Module AbcStatement_1 Filter LocalArithmetic_1.directional_derivative_nonneg_criterion

def exists_alg_closed_valuation_extension (w : Option Nat.Primes) : AbsoluteValue ℚ ℝ :=
  w.elim Rat.AbsoluteValue.real fun q => haveI : Fact (q : ℕ).Prime :=
      ⟨q.2⟩; Rat.AbsoluteValue.padic q

def AbsoluteValueExtensionLaws : Prop := (∀ w x, exists_alg_closed_valuation_extension w x = rational_place_norm w x) ∧ (∀ q, IsNonarchimedean (exists_alg_closed_valuation_extension (some q))) ∧
  ∀ x : ℚ, x ≠ 0 → (Function.support fun w => Real.log (rational_place_norm w x)).Finite ∧ ∑ᶠ w,
    Real.log (rational_place_norm w x) = 0 ∧ ∑ᶠ w, |Real.log (rational_place_norm w x)| ≤ 2 * ht x

end ExplicitBounds_1.LocalArithmetic_1.is_surjective_mod_prime

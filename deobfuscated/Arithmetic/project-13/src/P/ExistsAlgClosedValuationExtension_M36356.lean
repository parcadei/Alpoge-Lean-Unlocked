import P.CompactChartDensityGluing_M44987
import Mathlib

section

noncomputable section
namespace w_arith.V.weighted_order_bound.is_surjective_mod_prime
open Module AbcStatement_1 Filter

def exists_complementary_rank_minor {𝒮 : SmoothHomogeneousPresentation} (X : MonicPolynomialSystem 𝒮) {κ : Type} (Φ : Finset X.K) (m : X.K → κ → 𝒮.𝔸.L) (i : ℕ)
    (w : Option Nat.Primes) :
    Φ → κ → ℚ := fun f a => by classical exact if X.parametrization_support_condition i w f then 𝒮.𝔸.val i (m f a) else 0

def exists_alg_closed_valuation_extension (w : Option Nat.Primes) : AbsoluteValue ℚ ℝ :=
  w.elim Rat.AbsoluteValue.real fun q => haveI : Fact (q : ℕ).Prime :=
      ⟨q.2⟩; Rat.AbsoluteValue.padic q

end w_arith.V.weighted_order_bound.is_surjective_mod_prime

import P.MvPoly_Poly_M60969
import P.CompactChartDensityGluing_M44987
import P.CommonFormallyEtaleHypersurfaceChart_M47699

section

noncomputable section
namespace w_arith.arithmetic_scheme_condition_1
open Module MvPolynomial Filter Height Real
open w_arith.V (FieldValuedPoint)
open w_arith.V.weighted_order_bound (NumberFieldLimitModel rational_place_norm subfield_degree_condition)

abbrev Place_1 : Type := Option Nat.Primes

structure RationalUltrascale : Type 1 where
  U : Ultrafilter ℕ
  J : ℕ → ℝ
  tendsto : Tendsto J U atTop
  𝔸 : NumberFieldLimitModel U J fun _ => ℚ

def RationalUltrascale.point_lies_in_open (𝒮 : RationalUltrascale) {M : ℕ} (P : ℕ → Set (Fin (M + 1) → ℚ))
    (x : Fin (M + 1) → 𝒮.𝔸.L) : Prop :=
  ∀ᶠ i in 𝒮.U, (fun a => 𝒮.𝔸.val i (x a)) ∈ P i

def RationalUltrascale.log_has_finite_support_of_finite_ne_one (𝒮 : RationalUltrascale) {γ : Type} [Fintype γ] (g : γ → 𝒮.𝔸.L) (V : Finset (γ → ℚ)) (i : ℕ)
    (w : Place_1) : ℝ :=
  ⨆ η : V, ∑ a, (η.1 a : ℝ) * log (rational_place_norm w (𝒮.𝔸.val i (g a)))

structure System extends RationalUltrascale where
  M : ℕ
  q : ℕ
  β : ℕ
  P : ℕ → ℕ → Set (Fin (M + 1) → ℚ)
  f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) 𝔸.L
  I : Ideal (MvPolynomial (Fin (M + 1)) 𝔸.L)
  pos : 1 ≤ M
  two_le : 2 ≤ q
  cone : ∀ j i, ∀ y ∈ P j i, y ≠ 0 ∧ logHeight y ≤ J i ∧ ∀ c : ℚ, c ≠ 0 → c • y ∈ P j i
  anti : ∀ j i, P (j + 1) i ⊆ P j i
  homogeneous : ∀ l, (f l).IsHomogeneous q
  der_100 : ∀ j x, toRationalUltrascale.point_lies_in_open (P (j + 1)) x → toRationalUltrascale.point_lies_in_open (P j) (lift f x)
  dense : ∀ j g, g ∈ I ↔ ∀ x, toRationalUltrascale.point_lies_in_open (P j) x → eval x g = 0
  prime : I.IsPrime
  normal : IsIntegrallyClosed (MvPolynomial (Fin (M + 1)) 𝔸.L ⧸ I)
  integral_solution_of_inverse_matrices : ∀ g ∈ I, g.IsHomogeneous 1 → g = 0
  local_ratio_and_ne_zero : ∀ a, X a ^ β ∈ I ⊔ Ideal.span (Set.range f)

namespace System
variable (𝒯 : System)
end System

end w_arith.arithmetic_scheme_condition_1

end

end

section

noncomputable section
namespace w_arith.arithmetic_scheme_condition_1
open Module Real NumberField Matrix AbcStatement_1
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] {n : ℕ}

def size (v : InfinitePlace K ⊕ FinitePlace K) (a : K) : ℝ :=
  v.elim (fun v => v a ^ v.mult) fun w => w a

structure WeightedRingFiltration (K : Type) [Field K] [NumberField K] (n : ℕ) where
  A : InfinitePlace K ⊕ FinitePlace K → Matrix (Fin n) (Fin n) K
  y : InfinitePlace K ⊕ FinitePlace K → Fin n → ℝ
  interpolation_bound_of_height : ∀ v, (A v).det ≠ 0
  finite : {v | A v ≠ 1 ∨ y v ≠ 0}.Finite

namespace WeightedRingFiltration
variable (g : WeightedRingFiltration K n)
end WeightedRingFiltration

end w_arith.arithmetic_scheme_condition_1

end

end

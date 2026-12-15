module
public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Algebra.BigOperators.Finprod

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open WeierstrassCurve

inductive SzpiroCase where
  | h_arg_4673 (n : ℕ)
  | h_arg_11857
  | h_arg_12436
  | h_arg_4618
  | h_arg_5960 (n : ℕ)
  | h_arg_2413
  | h_arg_3775
  | h_arg_14552

def SzpiroCase.reduction_multiplicity : SzpiroCase → ℕ
  | h_arg_4673 n => max n 1
  | h_arg_11857 => 1
  | h_arg_12436 => 2
  | h_arg_4618 => 3
  | h_arg_5960 n => n + 5
  | h_arg_2413 => 7
  | h_arg_3775 => 8
  | h_arg_14552 => 9

variable {p : ℕ} [Fact p.Prime]

def HasCoefficientOrders_1 (W : WeierstrassCurve ℤ_[p]) (i₁ i₂ i₃ i₄ i₆ : ℕ) : Prop :=
  (p : ℤ_[p]) ^ i₁ ∣ W.a₁ ∧ (p : ℤ_[p]) ^ i₂ ∣ W.a₂ ∧ (p : ℤ_[p]) ^ i₃ ∣ W.a₃ ∧
    (p : ℤ_[p]) ^ i₄ ∣ W.a₄ ∧ (p : ℤ_[p]) ^ i₆ ∣ W.a₆

def HasCuspAtOrigin_1 (W : WeierstrassCurve ℤ_[p]) : Prop :=
  (p : ℤ_[p]) ∣ W.a₃ ∧ (p : ℤ_[p]) ∣ W.a₄ ∧ (p : ℤ_[p]) ∣ W.a₆ ∧ (p : ℤ_[p]) ∣ W.b₂

noncomputable def cubicDisc_1 (W : WeierstrassCurve ℤ_[p]) : ℤ_[p] :=
  W.a₂ ^ 2 * W.a₄ ^ 2 - 4 * W.a₄ ^ 3 - 4 * W.a₂ ^ 3 * W.a₆ + 18 * W.a₂ * W.a₄ * W.a₆ -
    27 * W.a₆ ^ 2

def HasStarOrders_1 (W : WeierstrassCurve ℤ_[p]) (n : ℕ) : Prop :=
  HasCoefficientOrders_1 W 1 1 ((n + 4) / 2) ((n + 5) / 2) (n + 3) ∧ ¬ (p : ℤ_[p]) ^ 2 ∣ W.a₂

def SatisfiesStarCondition_1 (W : WeierstrassCurve ℤ_[p]) (n : ℕ) : Prop :=
  if Odd n then ¬ (p : ℤ_[p]) ^ (n + 4) ∣ W.b₆
  else ¬ (p : ℤ_[p]) ^ (n + 5) ∣ W.a₄ ^ 2 - 4 * W.a₂ * W.a₆

def has_reduction_type (W : WeierstrassCurve ℤ_[p]) : SzpiroCase → Prop
  | .h_arg_4673 n => (p : ℤ_[p]) ^ n ∣ W.Δ ∧ ¬ (p : ℤ_[p]) ^ (n + 1) ∣ W.Δ ∧
      (n = 0 ∨ ¬ (p : ℤ_[p]) ∣ W.c₄)
  | .h_arg_11857 => HasCuspAtOrigin_1 W ∧ ¬ (p : ℤ_[p]) ^ 2 ∣ W.a₆
  | .h_arg_12436 => HasCuspAtOrigin_1 W ∧ (p : ℤ_[p]) ^ 2 ∣ W.a₆ ∧ ¬ (p : ℤ_[p]) ^ 3 ∣ W.b₈
  | .h_arg_4618 => HasCuspAtOrigin_1 W ∧ (p : ℤ_[p]) ^ 2 ∣ W.a₆ ∧ (p : ℤ_[p]) ^ 3 ∣ W.b₈ ∧
      ¬ (p : ℤ_[p]) ^ 3 ∣ W.b₆
  | .h_arg_5960 0 => HasCoefficientOrders_1 W 1 1 2 2 3 ∧ ¬ (p : ℤ_[p]) ^ 7 ∣ cubicDisc_1 W
  | .h_arg_5960 (n + 1) => HasStarOrders_1 W (n + 1) ∧ SatisfiesStarCondition_1 W (n + 1)
  | .h_arg_2413 => HasCoefficientOrders_1 W 1 2 2 3 4 ∧ ¬ (p : ℤ_[p]) ^ 5 ∣ W.b₆
  | .h_arg_3775 => HasCoefficientOrders_1 W 1 2 3 3 5 ∧ ¬ (p : ℤ_[p]) ^ 4 ∣ W.a₄
  | .h_arg_14552 => HasCoefficientOrders_1 W 1 2 3 4 5 ∧ ¬ (p : ℤ_[p]) ^ 6 ∣ W.a₆

def IsModelOf_1 (W : WeierstrassCurve ℤ_[p]) (E : WeierstrassCurve ℚ_[p]) : Prop :=
  ∃ C : VariableChange ℚ_[p], C • E = W.baseChange ℚ_[p]

def oggValues_1 (E : WeierstrassCurve ℚ_[p]) : Set ℕ :=
  {f | ∃ (W : WeierstrassCurve ℤ_[p]) (κ : SzpiroCase), IsModelOf_1 W E ∧ has_reduction_type W κ ∧
    f + κ.reduction_multiplicity = W.Δ.valuation + 1}

noncomputable def conductorExponent_1 (E : WeierstrassCurve ℚ_[p]) : ℕ := sInf (oggValues_1 E)

noncomputable def conductor_1 (E : WeierstrassCurve ℚ) : ℕ :=
  ∏ᶠ p : Nat.Primes,
    haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
    (p : ℕ) ^ conductorExponent_1 (E.baseChange ℚ_[p])

def szpiro_data : Type :=
  Quotient (MulAction.orbitRel (VariableChange ℚ) (WeierstrassCurve ℚ))

def szpiro_curve_data (E : WeierstrassCurve ℚ) : szpiro_data := Quotient.mk _ E

def szpiro_height_ball (X : ℝ) : Set szpiro_data :=
  {κ | ∃ E : WeierstrassCurve ℚ, szpiro_curve_data E = κ ∧ E.Δ ≠ 0 ∧ (conductor_1 E : ℝ) ≤ X}

def curve_of_invariants (A B : ℤ) : WeierstrassCurve ℚ := ⟨0, 0, 0, A, B⟩

noncomputable def local_discriminant_exponent (p : ℕ) (A B : ℤ) : ℕ :=
  if h : p.Prime then
    haveI : Fact p.Prime := ⟨h⟩
    conductorExponent_1 ((curve_of_invariants A B).baseChange ℚ_[p])
  else 0

end Corollaries_1.ConductorCount_1

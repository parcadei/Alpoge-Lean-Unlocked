import P.Core_M98206
import P.EquivariantCoordinateAlgebra_M95339

namespace int_106

open Height Polynomial

inductive RingExpr
  | var (i : ℕ)
  | nat (n : ℕ)
  | add (a b : RingExpr)
  | mul (a b : RingExpr)
  | neg (a : RingExpr)
  | inv (a : RingExpr)

inductive FormalPointLift
  | eq (a b : RingExpr)
  | base (a : RingExpr)
  | int (a : RingExpr)
  | not (φ : FormalPointLift)
  | and (φ ψ : FormalPointLift)
  | ex (φ : FormalPointLift)
  | exists_polynomial_lift_with_support (l : List ℕ) (φ : FormalPointLift)

def RingExpr.exists_bounded_projection_code : RingExpr → ℕ
  | var i => Nat.pair 0 i
  | nat n => Nat.pair 1 n
  | add a b => Nat.pair 2 (Nat.pair a.exists_bounded_projection_code b.exists_bounded_projection_code)
  | mul a b => Nat.pair 3 (Nat.pair a.exists_bounded_projection_code b.exists_bounded_projection_code)
  | neg a => Nat.pair 4 a.exists_bounded_projection_code
  | inv a => Nat.pair 5 a.exists_bounded_projection_code

def FormalPointLift.exists_bounded_projection_code : FormalPointLift → ℕ
  | eq a b => Nat.pair 0 (Nat.pair a.exists_bounded_projection_code b.exists_bounded_projection_code)
  | base a => Nat.pair 1 a.exists_bounded_projection_code
  | int a => Nat.pair 2 a.exists_bounded_projection_code
  | not φ => Nat.pair 3 φ.exists_bounded_projection_code
  | and φ ψ => Nat.pair 4 (Nat.pair φ.exists_bounded_projection_code ψ.exists_bounded_projection_code)
  | ex φ => Nat.pair 5 φ.exists_bounded_projection_code
  | exists_polynomial_lift_with_support l φ => Nat.pair 6 (Nat.pair (Encodable.encode l) φ.exists_bounded_projection_code)

def RingExpr.eval {Ω : Type} [Field Ω] (v : ℕ → Ω) : RingExpr → Ω
  | var i => v i
  | nat n => n
  | add a b => a.eval v + b.eval v
  | mul a b => a.eval v * b.eval v
  | neg a => -a.eval v
  | inv a => (a.eval v)⁻¹

def FormalPointLift.IsSaturated_1 (p : ℕ) [Fact p.Prime] : FormalPointLift → (ℕ → PadicAlgCl p) → Prop
  | eq a b, v => a.eval v = b.eval v
  | base a, v => ∃ x : ℚ_[p], algebraMap ℚ_[p] (PadicAlgCl p) x = a.eval v
  | int a, v => ∃ x : ℤ_[p], algebraMap ℚ_[p] (PadicAlgCl p) x = a.eval v
  | not φ, v => ¬ φ.IsSaturated_1 p v
  | and φ ψ, v => φ.IsSaturated_1 p v ∧ ψ.IsSaturated_1 p v
  | ex φ, v => ∃ x, φ.IsSaturated_1 p fun i => Nat.casesOn i x v
  | exists_polynomial_lift_with_support l φ, v => φ.IsSaturated_1 p fun i => v (l.getD i 0)

abbrev MarkedSubalgebraFamily := ∀ (p : ℕ) [Fact p.Prime], Alg_100 →+* PadicAlgCl p

structure EffectiveForm_1 [Primcodable Alg_100] (e : MarkedSubalgebraFamily) : Prop where
  add : Computable₂ fun a b : Alg_100 => a + b
  mul : Computable₂ fun a b : Alg_100 => a * b
  conj : ComputablePred fun x : List Alg_100 × List Alg_100 => ∃ g : RingAut Alg_100, x.1.map g = x.2
  frob : ComputablePred fun x : (ℕ × ℕ) × List Alg_100 × List Alg_100 => ∃ (_ : Fact x.1.1.Prime)
    (g : RingAut Alg_100), padic_automorphism_condition (e x.1.1) x.1.2 g ∧ x.2.1.map g = x.2.2
  sat : ComputablePred fun x : (ℕ × ℕ) × List Alg_100 => ∃ (_ : Fact x.1.1.Prime) (φ : FormalPointLift),
    φ.exists_bounded_projection_code = x.1.2 ∧ φ.IsSaturated_1 x.1.1 fun i => e x.1.1 (x.2.getD i 0)

def bounded_embedding_set (b : ℕ) : Set Alg_100 :=
  {z | ∃ g : ℤ[X], g ≠ 0 ∧ g.natDegree ≤ b ∧ (∀ i, (g.coeff i).natAbs ≤ b) ∧ aeval z g = 0}

def uniform_padic_predicate {A : Type} [Primcodable A]
    (P : A → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop) : Prop :=
  ∃ φ : A → FormalPointLift, Computable (fun a => (φ a).exists_bounded_projection_code) ∧
    ∀ (a : A) (p : ℕ) [Fact p.Prime] (v : ℕ → PadicAlgCl p), P a p v ↔ (φ a).IsSaturated_1 p v

end int_106

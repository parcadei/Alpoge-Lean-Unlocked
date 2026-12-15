import Mathlib

noncomputable section
namespace w_arith.PolyValuations
open Classical

abbrev Γ := WithZero (Multiplicative (ℝ ×ₗ ℤ))

def eta_100 (γ : Γ) : ℝ := if h : γ = 0 then 0 else (ofLex (Multiplicative.toAdd (WithZero.unzero h))).1
def sum_109 (γ : Γ) : ℤ := if h : γ = 0 then 0 else -(ofLex (Multiplicative.toAdd (WithZero.unzero h))).2

variable (p : ℕ) (K F : Type) [Field K] [Field F] [Algebra K F]

structure WeightedFiberEstimate {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) : Prop where
  add : ∀ g h, w (δ (g + h) - δ g - δ h) ≤ w p * max (w g) (w h)
  mul : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w p * (w g * w h)
  prime : w (δ p - p) ≤ w p * w p

structure DirectionalValuationData (D : Derivation K F F) where
  wei_121 : Valuation F Γ
  δ0 : F → F
  Dir : Type
  w : Dir → Valuation F Γ
  δ : Dir → F → F
  small : wei_121 p < 1
  sum_compl_eq_zero_1 : ∀ g, sum_109 (wei_121 g) = 0
  size : ∀ d g, eta_100 (w d g) = eta_100 (wei_121 g)
  const : ∀ d (c : K), sum_109 (w d (algebraMap K F c)) = 0
  scale : ∀ g, ∃ c : K, wei_121 g = wei_121 (algebraMap K F c)
  value : ∀ d g, w d g ≤ 1 → ∃ c : K, w d (g - algebraMap K F c) < 1
  fin : ∀ g, {d | sum_109 (w d g) ≠ 0}.Finite
  sum : ∀ g, ∑ᶠ d, sum_109 (w d g) = 0
  regular : ∀ g, (∀ d, w d g ≤ 1) → ∃ c : K, wei_121 (g - algebraMap K F c) < 1
  mul_vec_projection : WeightedFiberEstimate p wei_121 δ0
  ap : ∀ d, WeightedFiberEstimate p (w d) (δ d)
  compat : ∀ d, ∃ φ : F, ∀ g, wei_121 (δ d g - δ0 g - φ * D g) ≤ wei_121 p * wei_121 g

variable {p K F} {D : Derivation K F F}

def DirectionalValuationData.is_adapted_family (S : DirectionalValuationData p K F D) : Prop :=
  ∃ s : F, (∀ P : Polynomial K, S.wei_121 (Polynomial.aeval s P) =
      P.support.sup fun n => S.wei_121 (algebraMap K F (P.coeff n))) ∧
    ∀ g, g ≠ 0 → ∃ P Q : Polynomial K, S.wei_121 (g - Polynomial.aeval s P / Polynomial.aeval s Q) < S.wei_121 g

def DirectionalValuationData.IndependentTriple (S : DirectionalValuationData p K F D) (base : Set F) (d : S.Dir) : Prop :=
  ∃ R : Subalgebra K F, (∀ g ∈ base, g ∈ R ∧ g⁻¹ ∈ R) ∧
    ∀ g ∈ R, D g ∈ R ∧ S.δ d g ∈ R ∧ 0 ≤ sum_109 (S.w d g)

def DirectionalValuationData.directional_order_condition (S : DirectionalValuationData p K F D) (valuation_monomial_lt_comparison : Set F) (n : ℤ) (d : S.Dir) : Prop :=
  ∃ u : Valuation F Γ, (∀ g, eta_100 (u g) = 0) ∧ (∀ c : K, sum_109 (u (algebraMap K F c)) = 0) ∧
    (∀ g, D g ≠ 0 → (0 ≤ sum_109 (u g) → n ≤ sum_109 (u (D g))) ∧ n - 1 ≤ sum_109 (u (D g)) - sum_109 (u g)) ∧
    (∀ g, u (S.δ d g) ≤ u g) ∧
    ∀ g ∈ valuation_monomial_lt_comparison, sum_109 (S.w d g) = sum_109 (u g) ∧ (S.w d g ≤ 1 → u g ≤ 1)

variable (p K F D)

structure Complex (base : Set F) (valuation_monomial_lt_comparison : (F → F) → Set F) where
  V : Type
  finite : Finite V
  root : V
  S : V → DirectionalValuationData p K F D
  Edge : (Σ x, (S x).Dir) → (Σ x, (S x).Dir) → Prop
  symm : ∀ e e', Edge e e' → Edge e' e
  kinds : ∀ x d, (∃ e', Edge ⟨x, d⟩ e') ∨ (S x).IndependentTriple base d ∨
    ∃ n : ℤ, 0 ≤ n ∧ (S x).directional_order_condition (valuation_monomial_lt_comparison ((S x).δ d)) n d
  edge : ∀ e e', Edge e e' → (S e.1).δ e.2 = (S e'.1).δ e'.2 ∧ ∃ len : ℝ, 0 < len ∧
    ∀ g ∈ valuation_monomial_lt_comparison ((S e.1).δ e.2), sum_109 ((S e'.1).w e'.2 g) = -sum_109 ((S e.1).w e.2 g) ∧
      eta_100 ((S e'.1).w e'.2 g) = eta_100 ((S e.1).w e.2 g) - len * sum_109 ((S e.1).w e.2 g) ∧
      ((S e.1).w e.2 g ≤ 1 ↔ (S e'.1).w e'.2 g ≤ 1)
  conn : ∀ x, Relation.ReflTransGen (fun y z => ∃ d d', Edge ⟨y, d⟩ ⟨z, d'⟩) root x

variable {p K F D}

structure Complex.DirectedValuationComplex {base : Set F} {valuation_monomial_lt_comparison : (F → F) → Set F} (C : Complex p K F D base valuation_monomial_lt_comparison)
    (R : Subalgebra K F) where
  up : ∀ x, (C.S x).Dir
  height : C.V → ℕ
  exists_bounded_rational_representation : ∀ x, (C.S x).is_adapted_family
  top : (C.S C.root).directional_order_condition (valuation_monomial_lt_comparison ((C.S C.root).δ (up C.root))) 2 (up C.root)
  parent : ∀ x, x ≠ C.root → ∃ y d, d ≠ up y ∧ C.Edge ⟨x, up x⟩ ⟨y, d⟩ ∧ height x < height y
  child : ∀ x d e', d ≠ up x → C.Edge ⟨x, d⟩ e' → e'.2 = up e'.1 ∧ height e'.1 < height x
  edge_target_ne_up : ∀ x e', C.Edge ⟨x, up x⟩ e' → e'.2 ≠ up e'.1
  poly : ∀ x, ∀ g ∈ R, D g ∈ R ∧ (C.S x).δ0 g ∈ R ∧
    ∀ d, (C.S x).δ d g ∈ R ∧ (d ≠ up x → 0 ≤ sum_109 ((C.S x).w d g))

def bounded_multi_indices (N : ℕ) (L : List F) : Set F :=
  {g | ∃ e : Fin L.length → ℤ, (∀ i, |e i| ≤ N) ∧ g = ∏ i, L.get i ^ e i}

def padic_approximate_log_existence : Prop := ∀ (p : ℕ) [Fact p.Prime], ∃ l : PadicAlgCl p → PadicAlgCl p,
  (∀ a b, a ≠ 0 → b ≠ 0 → ‖l (a * b) - l a - l b‖ ≤ ‖(p : PadicAlgCl p)‖) ∧
  (∀ a b, ‖(a + b) * l (a + b) - a * l a - b * l b‖ ≤ ‖(p : PadicAlgCl p)‖ * max ‖a‖ ‖b‖) ∧
  ‖l p - 1‖ ≤ ‖(p : PadicAlgCl p)‖

def discriminant_error_bound : Prop := ∀ (p : ℕ) [Fact p.Prime],
  ∃ D : Derivation (PadicAlgCl p) (RatFunc (PadicAlgCl p)) (RatFunc (PadicAlgCl p)), D RatFunc.X = 1 ∧
  ∀ (base : Set (RatFunc (PadicAlgCl p))) (valuation_monomial_lt_comparison : (_ → _) → Set (RatFunc (PadicAlgCl p))),
    base.Finite → (∀ δ, (valuation_monomial_lt_comparison δ).Finite) →
    ∃ C : Complex p (PadicAlgCl p) (RatFunc (PadicAlgCl p)) D base valuation_monomial_lt_comparison,
      Nonempty (C.DirectedValuationComplex (Algebra.adjoin (PadicAlgCl p) {RatFunc.X}))

def archimedean_place_condition_1 : Prop := padic_approximate_log_existence → discriminant_error_bound

def polynomial_valuation_condition_69 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
  [Algebra K F] (w : Valuation F Γ) (δ : F → F) (n : ℕ) (a : Fin n → F), Odd p → w p < 1 → WeightedFiberEstimate p w δ →
  ∑ i, a i ^ p = 0 →
  w (∑ i, a i ^ (p - 1) * δ (a i) - (∑ i, a i) ^ p / p) ≤ w p * (Finset.univ.sup fun i => w (a i)) ^ p

def polynomial_valuation_bound_17 : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [CharZero F] (w : Valuation F Γ)
  (δ : F → F) (s : F), Odd p → w p < 1 → WeightedFiberEstimate p w δ → w s < 1 →
  w (δ (1 + (s - 1) ^ p) / p - (s - 1) ^ (p - 1) * δ s - (1 + (s - 1) ^ p - s ^ p) / p) ≤
    max (w (1 + (s - 1) ^ p)) (w p * w s)

def finite_specialization_condition_1 : Prop := polynomial_valuation_condition_69 ∧ polynomial_valuation_bound_17

end w_arith.PolyValuations

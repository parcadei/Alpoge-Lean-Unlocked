import Mathlib

set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.Count_1
open Filter Topology

def matrix_intertwines_complexification {K : ℕ} (ζ : Fin K → ℂ) : Fin K → ℂ :=
  fun j => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ζ j)

def Bou_100 {K : ℕ} {ι L : Type} (R : L → MvPolynomial (ι ⊕ Fin K) ℂ) (d : ι → ℂ) (ζ : Fin K → ℂ) :
    Prop := ∀ l, MvPolynomial.eval (Sum.elim d ζ) (R l) = 0

def BlockNormalFormConditions {K : ℕ} {α β : Type} [Fintype α] (F : α → (Fin K → ℂ) → ℂ) (a : β → α → ℂ)
    (ζ : Fin K → ℂ) : Prop := ∀ k, ∑ i, a k i * F i (matrix_intertwines_complexification ζ) = 0

def polynomial_expression_bound_map_of_monomials {K : ℕ} {κ : Type} (A : κ → Fin K → ℤ) (s : Fin K → ℂ) : κ → ℂ :=
  fun a => ∑ j, (A a j : ℂ) * s j

def Germ {K : ℕ} {ι : Type} [Fintype ι] (Q : (ι → ℂ) → (Fin K → ℂ) → Prop) (d₀ : ι → ℤ) (p : Fin K → ℂ) : Prop :=
  ∃ (d : ℂ → ι → ℂ) (ζ : ℂ → Fin K → ℂ), AnalyticAt ℂ d 0 ∧ AnalyticAt ℂ ζ 0 ∧ ζ 0 = p ∧
    d 0 = (fun e => (d₀ e : ℂ)) ∧ ¬ (∀ᶠ s in 𝓝 (0 : ℂ), ζ s = p) ∧ (∀ᶠ s in 𝓝 (0 : ℂ), Q (d s) (ζ s)) ∧
    ∀ e e' : ι, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![d s e, d s e'] H = 0

def analytic_polynomial_comparison_1 : Prop :=
  ∀ (K δ : ℕ) (ι L κ α β : Type) [Fintype ι] [Fintype L] [Fintype κ] [Fintype α] [Fintype β]
    (F : α → (Fin K → ℂ) → ℂ) (𝔉 : Set (Fin K → ℂ)) (c : ℝ),
    (∀ ζ ∈ 𝔉, ∀ j, 0 ≤ (ζ j).im ∧ |(ζ j).re| ≤ c) →
    (∀ q ∈ closure (matrix_intertwines_complexification '' 𝔉), ∀ i, AnalyticAt ℂ (F i) q) →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (T : ℝ) (S : Finset (Fin K → ℂ)) (v : (Fin K → ℂ) → ι → ℤ)
      (a : β → α → ℂ) (R : L → MvPolynomial (ι ⊕ Fin K) ℂ), 1 ≤ T → (∀ l, (R l).totalDegree ≤ δ) →
      (∀ p ∈ S, p ∈ 𝔉 ∧ BlockNormalFormConditions F a p ∧ Bou_100 R (fun e => (v p e : ℂ)) p ∧ ∀ e, |(v p e : ℝ)| ≤ T) →
      (∀ p' ∈ S, ∃ A : κ → Fin K → ℤ, (∀ k j, |(A k j : ℝ)| ≤ T) ∧
        (∀ s ζ, polynomial_expression_bound_map_of_monomials A s = 0 → Bou_100 R (fun e => (v p' e : ℂ)) ζ →
          Bou_100 R (fun e => (v p' e : ℂ)) (ζ + s)) ∧
        ∀ p ∈ S, Bou_100 R (fun e => (v p' e : ℂ)) p → ‖polynomial_expression_bound_map_of_monomials A p‖ ≤ T) →
      C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, Germ (fun d ζ => BlockNormalFormConditions F a ζ ∧ Bou_100 R d ζ) (v p') p

def local_component_lifting {g K : ℕ} (w : Fin K → Fin g → ℤ) (ζ : Fin K → ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  Matrix.of fun a b => ∑ j, ζ j * ((w j a : ℂ) * (w j b : ℂ))

def valuation_subring_cover_condition : Prop :=
  ∀ (g N : ℕ) (c C : ℝ), 0 < N → 0 < c → ∃ (n : ℕ) (K : Fin n → ℕ) (w : ∀ i, Fin (K i) → Fin g → ℤ)
    (B : ℝ), (∀ i j a, (N : ℤ) ∣ w i j a) ∧ (∀ i, Function.Injective (local_component_lifting (w i))) ∧
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (y : Fin g → ℝ), τ.IsSymm → (∀ a, 0 < y a) →
      (∀ a b, |(τ a b).im| ≤ C * y a) → (∀ a b, |(τ a b).re| ≤ 1) →
      (∀ m : Fin g → ℝ, c * ∑ a, y a * m a ^ 2 ≤ ∑ a, ∑ b, m a * (τ a b).im * m b) →
      ∃ (i : Fin n) (ζ : Fin (K i) → ℂ), local_component_lifting (w i) ζ = τ ∧ ∀ j, 0 ≤ (ζ j).im ∧ |(ζ j).re| ≤ B

def analytic_at_of_summable_monomial_majorant : Prop :=
  ∀ (K : ℕ) (N : Type) (a : N → ℂ) (α : N → Fin K → ℕ) (r : Fin K → ℝ) (q : Fin K → ℂ),
    (∀ j, ‖q j‖ < r j) → Summable (fun n => ‖a n‖ * ∏ j, r j ^ α n j) →
    AnalyticAt ℂ (fun x : Fin K → ℂ => ∑' n, a n * ∏ j, x j ^ α n j) q

end SiegelGeometry.Count_1

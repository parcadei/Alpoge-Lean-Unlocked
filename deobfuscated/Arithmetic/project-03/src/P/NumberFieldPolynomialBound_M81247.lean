module
public import P.FinsumOverFiberEqBaseAddIte_M73202

@[expose] public section

noncomputable section
namespace w_arith.quadratic_field_conjugate_height_bound.Frame
open Polynomial NumberField Height Module

def number_field_polynomial_bound_76 : Prop := ∀ M : ℕ, 3 ≤ M → ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F] (f : F[X]),
  f.Monic → f.natDegree = M → f.Separable → f.eval 0 ≠ 0 → f.eval 1 ≠ 0 → ∀ η : ℝ, number_field_polynomial_height f ≤ η →
    point_height f 0 ≤ η → point_height f 1 ≤ η →
      (∀ i, logHeight₁ (f.coeff i) ≤ A * (finrank ℚ F + η)) ∧
        ∀ t : F, f.eval t ≠ 0 → logHeight₁ t ≤ A * (finrank ℚ F + η + point_height f t)

def number_field_degree_condition_28 : Prop := ∀ N a : ℕ, 2 ≤ N → 3 ≤ a * (N - 1) → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F]
  (f : F[X]), f.Monic → f.natDegree = a * N → f.Separable → ∀ t y : F, y ^ N = f.eval t → y ≠ 0 →
    (∀ i : Fin (a * N + 4), translated_polynomial_coeff f t y i ≠ 0) → (∀ i : Fin (a * N + 4), translated_polynomial_coefficient N f t y i ≠ 0) →
      ∃ (p : InfinitePlace F → Fin (a * N + 4)) (q : FinitePlace F → Fin (a * N + 4)),
        (∀ w, PointTransferHypotheses N f w → w (translated_polynomial_coeff f t y (q w)) = 1) ∧
        finsum_over_fiber_eq_base_add_ite N (a * N) * point_height f t ≤
          ∑ v : InfinitePlace F, v.mult * Real.log (v (translated_polynomial_coefficient N f t y (p v))) +
            ∑ᶠ w : FinitePlace F, Real.log (w (translated_polynomial_coefficient N f t y (q w))) + C * finrank ℚ F

def degree_set_condition_2 (𝒟 : Set ℕ) : Prop := ∀ N a : ℕ, 2 ≤ N → 3 ≤ a * (N - 1) → ∃ k : ℕ, ∀ d ∈ 𝒟, ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ f : F[X], f.Monic → f.natDegree = a * N →
    f.Separable → f.eval 0 ≠ 0 → f.eval 1 ≠ 0 → ∀ η : ℝ, number_field_polynomial_height f ≤ η → point_height f 0 ≤ η →
      point_height f 1 ≤ η → ∀ W : Finset F, (∀ t ∈ W, t ∈ bounded_polynomial_values N f ∧ η ≤ point_height f t ∧
        C * (1 + Real.log |(discr F : ℝ)|) < point_height f t) → W.card ≤ k

def number_field_polynomial_condition_28 : Prop := number_field_polynomial_bound_76 → number_field_degree_condition_28 → ∀ 𝒟 : Set ℕ, derivation_valuation_condition 𝒟 → degree_set_condition_2 𝒟

end w_arith.quadratic_field_conjugate_height_bound.Frame

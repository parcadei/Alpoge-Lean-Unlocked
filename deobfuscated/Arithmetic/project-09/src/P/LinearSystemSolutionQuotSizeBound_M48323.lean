module
public import P.LocalAbsoluteValueBound_M70298

@[expose] public section

noncomputable section

namespace w_arith.AmpleCotangent_1.PolynomialHeights

open MvPolynomial _root_.Height

def linear_system_solution_quot_size_bound : Prop :=
  ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (r n : ℕ) (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F)
    (b : Fin (r + 1)), augmented_minor z y ≠ 0 → z b ≠ 0 →
    ∃ (G : Matrix (Fin n) (Fin n) F) (c : Fin n → F), (∀ j l, v (∑ k, G j k * y k l + c j * z l) ≤ 1) ∧
      v (z b) ≤ v G.det * ⨆ I, v (augmented_minor z y I)

def local_height_control : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (s : CosetPolynomialFamily ρ)
    (n N₀ a D : ℕ) (τ : Fin D → Fin n → ℤ), N₀ ≤ (s.m + 1) * a → ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ (v : AbsoluteValue F ℝ)
    (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F) (b b₀ : Fin (r + 1))
    (complexity_select_option : Fin D → (Fin a → Fin s.N) × (Fin N₀ → Fin (r + 1) × Fin (r + 1))),
    (∀ j, Tangent_1 ρ z (y j)) → z b ≠ 0 → (∀ l, v (z l) ≤ v (z b)) → (∀ j l, v (y j l) ≤ 1) →
      v (polynomial_evaluation_matrix_1 τ fun k => selected_polynomial_product (coset_coordinate_polynomial s z y b₀) (coordinate_minor_polynomial_1 z y) (complexity_select_option k).1 (complexity_select_option k).2).det *
          v (z b) ^ (((s.m + 1) * a - N₀) * D) ≤
        Λ * coset_polynomial_size s v ^ (a * D) * v (z b₀) ^ ((s.M + s.m + 1) * a * D) ∧
      (IsNonarchimedean v →
        v (polynomial_evaluation_matrix_1 τ fun k => selected_polynomial_product (coset_coordinate_polynomial s z y b₀) (coordinate_minor_polynomial_1 z y) (complexity_select_option k).1 (complexity_select_option k).2).det *
            v (z b) ^ (((s.m + 1) * a - N₀) * D) ≤
          coset_polynomial_size s v ^ (a * D) * v (z b₀) ^ ((s.M + s.m + 1) * a * D))

def evaluation_log_height_sum : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (c : AbsoluteValue F ℝ → ℝ), (∀ v, 1 ≤ c v) →
    (Function.mulSupport fun v : AdmissibleAbsValues.nonarchAbsVal (K := F) => c v).Finite →
    ∃ C : ℝ, ∀ (α β γ δ : ℕ) (κ π : Type) [Fintype κ] [Fintype π] (u w : F) (Z : κ → F) (P : π → F), u ≠ 0 →
      w ≠ 0 → (∀ v, (v ∈ AdmissibleAbsValues.archAbsVal (K := F) ∨ v ∈ AdmissibleAbsValues.nonarchAbsVal (K := F)) →
        v u ^ α * (⨆ i, v (Z i)) ^ β ≤ c v * v w ^ γ * (⨆ i, v (P i)) ^ δ) →
      β * logHeight Z ≤ δ * logHeight P + C

def absolute_value_field_condition_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F)
    (s : CosetPolynomialFamily ρ), (∀ v, 1 ≤ coset_polynomial_size s v) ∧
      (Function.mulSupport fun v : AdmissibleAbsValues.nonarchAbsVal (K := F) => coset_polynomial_size s v).Finite

end w_arith.AmpleCotangent_1.PolynomialHeights

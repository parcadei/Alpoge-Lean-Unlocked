import P.Cone_M21499

namespace ArithmeticAnalysis

inductive WeightedCoordinateMonomial {α β : Type} (k : ℕ) : ℕ → ((α → ℂ) → (β → ℂ) → ℂ) → Prop
  | one : WeightedCoordinateMonomial k 0 fun _ _ => 1
  | left (a : α) : WeightedCoordinateMonomial k 1 fun x _ => x a
  | right (b : β) : WeightedCoordinateMonomial k k fun _ z => z b
  | mul {m n : ℕ} {F G : (α → ℂ) → (β → ℂ) → ℂ} :
      WeightedCoordinateMonomial k m F → WeightedCoordinateMonomial k n G → WeightedCoordinateMonomial k (m + n) fun x z => F x z * G x z

structure ReducedFormFamily (σ α β S : Type) [Fintype σ] [Fintype α] [Fintype β] (k : ℕ) where
  domain : Set (σ → ℂ)
  reduced : Set (σ → ℂ)
  null : S → (σ → ℂ) → α → ℂ
  form : S → (σ → ℂ) → β → ℂ
  size : (σ → ℂ) → ℝ
  isOpen : IsOpen domain
  isPreconnected : IsPreconnected domain
  differential_identity : reduced ⊆ domain
  sub_add_mem_lattice_of_weierstrass_eq : ∀ ξ ∈ domain, ∀ t : ℂ, 0 ≤ t.im → (fun j => ξ j + t) ∈ domain
  null_phase_condition : ∀ s a, ∃ B, has_bounded_polynomial_representation_1 domain B fun ξ => null s ξ a
  exists_bound_scaled_gram_form : ∀ s b, ∃ B, has_bounded_polynomial_representation_1 domain B fun ξ => form s ξ b
  conjugate : ∀ s s', ∀ ξ ∈ domain, ∃ coordinate_values ∈ domain, ∃ c : ℂ, c ≠ 0 ∧ null s ξ = c • null s' coordinate_values ∧
    form s ξ = c ^ k • form s' coordinate_values
  reduce : ∀ s, ∀ ξ ∈ domain, ∃ s', ∃ coordinate_values ∈ reduced, ∃ c : ℂ, c ≠ 0 ∧ null s ξ = c • null s' coordinate_values ∧
    form s ξ = c ^ k • form s' coordinate_values
  upper : ∃ (R : ℕ) (C : ℝ) (U : Set (σ → ℂ)), reduced ⊆ U ∧ U ⊆ domain ∧
    (∀ ξ ∈ reduced, ∀ B : ℕ, R ≤ B → ∀ t : ℂ, t.im = -1 / B → (fun j => ξ j + t) ∈ U) ∧
    ∀ s, ∀ ξ ∈ U, (∀ a, ‖null s ξ a‖ ≤ C) ∧ ∀ b, ‖form s ξ b‖ ≤ C
  lower : ∀ s, ∀ ξ ∈ reduced, ∃ a, 1 / 2 ≤ ‖null s ξ a‖
  compact : ∀ r : ℝ, ∃ K, IsCompact K ∧ K ⊆ domain ∧ ∀ ξ ∈ reduced, size ξ ≤ r → ξ ∈ K
  abs_diff_bound : ∀ s, ∀ ξ ∈ reduced, ∀ (c : ℂ) (v : σ → ℂ),
    (∀ a, HasDerivAt (fun t : ℂ => null s (ξ + t • v) a) (c * null s ξ a) 0) → v = 0

namespace ReducedFormFamily

variable {σ α β S : Type} [Fintype σ] [Fintype α] [Fintype β] {k : ℕ} (X : ReducedFormFamily σ α β S k)

def character_scale_condition {γ : Type} (χ : γ → α) (t : ℝ) : Prop :=
  ∃ C : ℝ, ∀ s, ∀ ξ ∈ X.reduced, ∃ c, ‖X.null s ξ (χ c)‖ ≤ C * Real.exp (-(t * X.size ξ))

def CountingScaleBounds {κ : Type} (G : κ → (α → ℂ) → (β → ℂ) → ℂ) (r : ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∀ s, ∀ ξ ∈ X.reduced, ∃ j, c * Real.exp (-(r * X.size ξ)) ≤ ‖G j (X.null s ξ) (X.form s ξ)‖

end ReducedFormFamily

end ArithmeticAnalysis

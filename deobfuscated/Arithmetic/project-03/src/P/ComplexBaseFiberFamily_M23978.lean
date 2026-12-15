import P.Cone_M21499

namespace ArithmeticAnalysis

structure ComplexBaseFiberFamily (σ α β γ S : Type) [Fintype σ] [Fintype α] [Fintype β] (k m : ℕ) where
  domain : Set (σ → ℂ)
  reduced : Set (σ → ℂ)
  base : S → (σ → ℂ) → α → ℂ
  fibre : S → (σ → ℂ) → β → ℂ
  form : S → (σ → ℂ) → ℂ
  denominator : σ →₀ ℕ
  filtered_independent_frame : γ → α
  isOpen : IsOpen domain
  isPreconnected : IsPreconnected domain
  differential_identity : reduced ⊆ domain
  sub_add_mem_lattice_of_weierstrass_eq : ∀ ξ ∈ domain, ∀ t : ℂ, 0 ≤ t.im → (fun j => ξ j + t) ∈ domain
  left_witness : ∀ s a, ∃ B, has_bounded_polynomial_representation_1 domain B fun ξ => base s ξ a
  right_witness : ∀ s b, ∃ B, has_bounded_polynomial_representation_1 domain B fun ξ => prod_units_zpow denominator ξ * fibre s ξ b
  exists_bound_scaled_gram_form : ∀ s, ∃ B, has_bounded_polynomial_representation_1 domain B fun ξ => prod_units_zpow denominator ξ ^ m * form s ξ
  conjugate : ∀ s s', ∀ ξ ∈ domain, ∃ coordinate_values ∈ domain, ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧ base s ξ = c • base s' coordinate_values ∧
    fibre s ξ = d • fibre s' coordinate_values ∧ form s ξ = c ^ k * d ^ m * form s' coordinate_values
  reduce : ∀ s, ∀ ξ ∈ domain, ∃ s', ∃ coordinate_values ∈ reduced, ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧ base s ξ = c • base s' coordinate_values ∧
    fibre s ξ = d • fibre s' coordinate_values ∧ form s ξ = c ^ k * d ^ m * form s' coordinate_values
  upper : ∃ (R : ℕ) (C : ℝ) (U : Set (σ → ℂ)), reduced ⊆ U ∧ U ⊆ domain ∧
    (∀ ξ ∈ reduced, ∀ B : ℕ, R ≤ B → ∀ t : ℂ, t.im = -1 / B → (fun j => ξ j + t) ∈ U) ∧
    ∀ s, ∀ ξ ∈ U, (∀ a, ‖base s ξ a‖ ≤ C) ∧ (∀ b, ‖fibre s ξ b‖ ≤ C) ∧ ‖form s ξ‖ ≤ C
  lower : ∀ s, ∀ ξ ∈ reduced, (∃ a, 1 / 2 ≤ ‖base s ξ a‖) ∧ ∃ b, 1 / 2 ≤ ‖fibre s ξ b‖
  compact : ∀ δ > (0 : ℝ), ∃ K, IsCompact K ∧ K ⊆ domain ∧
    ∀ s, ∀ ξ ∈ reduced, (∀ c, δ ≤ ‖base s ξ (filtered_independent_frame c)‖) → ξ ∈ K
  coordinate_pair_ne_zero : ∃ s, ∃ ξ ∈ domain, ∀ c, base s ξ (filtered_independent_frame c) ≠ 0
  abs_diff_bound : ∀ s, ∀ ξ ∈ reduced, ∀ (c d : ℂ) (v : σ → ℂ),
    (∀ a, HasDerivAt (fun t : ℂ => base s (ξ + t • v) a) (c * base s ξ a) 0) →
    (∀ b, HasDerivAt (fun t : ℂ => fibre s (ξ + t • v) b) (d * fibre s ξ b) 0) → v = 0

noncomputable def ComplexBaseFiberFamily.complex_base_fiber_tuple_term {σ α β γ S : Type} [Fintype σ] [Fintype α] [Fintype β] {k m : ℕ}
    (X : ComplexBaseFiberFamily σ α β γ S k m) (K L e : ℕ) (s : S) (ξ : σ → ℂ) (o : Option ((Fin K → α) × (Fin L → β))) : ℂ :=
  prod_units_zpow X.denominator ξ ^ L *
    o.elim (X.form s ξ ^ e) fun u => (∏ i, X.base s ξ (u.1 i)) * ∏ i, X.fibre s ξ (u.2 i)

end ArithmeticAnalysis

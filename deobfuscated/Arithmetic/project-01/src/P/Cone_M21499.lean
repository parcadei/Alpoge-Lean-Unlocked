import Mathlib

namespace ArithmeticAnalysis

open Complex MvPolynomial Height Module

variable {σ : Type} [Fintype σ]

noncomputable def prod_units_zpow (d : σ →₀ ℕ) (ξ : σ → ℂ) : ℂ := exp (Real.pi * I * ∑ j, d j * ξ j)

def has_fourier_expansion_2 (H : Set (σ → ℂ)) (a : MvPowerSeries σ ℂ) (F : (σ → ℂ) → ℂ) : Prop :=
  ∀ ξ ∈ H, HasSum (fun d => MvPowerSeries.coeff d a * prod_units_zpow d ξ) (F ξ)

def ele_100 {K : Type} [CommRing K] (n : ℕ) (z : K) : Prop :=
  ∃ l : Multiset K, l.card ≤ n ∧ (∀ ζ ∈ l, IsOfFinOrder ζ) ∧ l.sum = z

def has_bounded_polynomial_representation_1 (H : Set (σ → ℂ)) (B : ℕ) (F : (σ → ℂ) → ℂ) : Prop :=
  ∃ a, has_fourier_expansion_2 H a F ∧ ∀ d, ele_100 ((d.degree + 2) ^ B) (MvPowerSeries.coeff d a)

structure System (σ ι S : Type) [Fintype σ] [Fintype ι] [Fintype S] (B : ℕ) where
  domain : Set (σ → ℂ)
  reduced : Set (σ → ℂ)
  value : S → (σ → ℂ) → ι → ℂ
  pos : 0 < B
  card_sym_square_le : Fintype.card σ ≤ B
  finite_and_card_torsion_phase_le : Fintype.card S ≤ B
  isOpen : IsOpen domain
  isPreconnected : IsPreconnected domain
  differential_identity : reduced ⊆ domain
  sub_add_mem_lattice_of_weierstrass_eq : ∀ ξ ∈ domain, ∀ t : ℂ, 0 ≤ t.im → (fun j => ξ j + t) ∈ domain
  exists_bound_on_forms : ∀ s i, has_bounded_polynomial_representation_1 domain B fun ξ => value s ξ i
  conjugate : ∀ s s', ∀ ξ ∈ domain, ∃ coordinate_values ∈ domain, ∃ c : ℂ, c ≠ 0 ∧ value s ξ = c • value s' coordinate_values
  reduce : ∀ s, ∀ ξ ∈ domain, ∃ s', ∃ coordinate_values ∈ reduced, ∃ c : ℂ, c ≠ 0 ∧ value s ξ = c • value s' coordinate_values
  lower : ∀ ξ ∈ reduced, ∀ t : ℂ, t.im = -1 / B →
    (fun j => ξ j + t) ∈ domain ∧ ∀ s, ‖value s fun j => ξ j + t‖ ≤ B * ‖value s ξ‖

namespace System

variable {ι S κ : Type} [Fintype ι] [Fintype S] [Fintype κ] {B : ℕ} (X : System σ ι S B)

def con_100 : Set (ι → ℂ) := {p | ∃ s, ∃ ξ ∈ X.domain, ∃ c : ℂ, c ≠ 0 ∧ p = c • X.value s ξ}

def Dominates_1 (y : κ → ι) (f : ι) : Prop := ∀ s, ∀ δ > (0 : ℝ), ∃ K, IsCompact K ∧ K ⊆ X.domain ∧
  (∀ ξ ∈ K, X.value s ξ ∘ y ≠ 0) ∧ ∀ ξ ∈ X.reduced, δ * ‖X.value s ξ ∘ y‖ ≤ ‖X.value s ξ f‖ → ξ ∈ K

def admissible_index_map (y : κ → ι) : Prop := ∀ s, ∀ ξ ∈ X.reduced, ∀ (c : ℂ) (v : σ → ℂ),
  (∀ l, HasDerivAt (fun t : ℂ => X.value s (ξ + t • v) (y l)) (c * X.value s ξ (y l)) 0) → v = 0

end System

def polynomial_size_majorant (B : ℕ) : ℕ := (B + 1) * (B * (B ^ 2 * (B + 1) + 1) ^ B + 1)

def model_bound (B : ℕ) : ℕ := (polynomial_size_majorant B + 1) ^ (B + 1)

def cone_polynomial_height_bound (B : ℕ) : ℕ :=
  (2 * (B ^ 2 * polynomial_size_majorant B + 2) ^ (2 * B * polynomial_size_majorant B) * (model_bound B + 1)) ^ 3 ^ model_bound B

def cone_polynomial_complexity_bound (B : ℕ) : ℕ := model_bound B + cone_polynomial_height_bound B * B

def coordinate_power_condition : Prop := ∀ (σ ι S : Type) [Fintype σ] [Fintype ι] [Fintype S] (B : ℕ) (X : System σ ι S B)
  (L : (ι → ℂ) →ₗ[ℂ] (Option (Option σ) → ℂ)), ∃ P : MvPolynomial (Option (Option σ)) ℂ, P ≠ 0 ∧
    P.IsHomogeneous (polynomial_size_majorant B) ∧ ∀ p ∈ X.con_100, eval (L p) P = 0

def exists_homogeneous_relation_on_cone : Prop := ∀ (σ ι S κ : Type) [Fintype σ] [Fintype ι] [Fintype S] [Fintype κ] (B : ℕ)
  (X : System σ ι S B) (y : κ → ι) (f : ι), X.admissible_index_map y → X.Dominates_1 y f →
    ∃ G : MvPolynomial (Option κ) ℂ, G.IsHomogeneous (polynomial_size_majorant B) ∧
      G.coeff (Finsupp.single none (polynomial_size_majorant B)) ≠ 0 ∧ ∀ p ∈ X.con_100, eval (fun o => p (o.elim f y)) G = 0

def cone_coordinate_log_height_comparison : Prop := ∀ (σ ι S κ J : Type) [Fintype σ] [Fintype ι] [Fintype S] [Fintype κ] [Fintype J] (B : ℕ)
  (X : System σ ι S B) (y : κ → ι) (f : J → ι), Fintype.card κ ≤ B → Fintype.card J ≤ B → X.admissible_index_map y →
  (∀ j, X.Dominates_1 y (f j)) → ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (u : J → L) (w : κ → L),
    ∀ p ∈ X.con_100, ∀ α β : ℂ, α ≠ 0 → p ∘ f = α • (i ∘ u) → p ∘ y = β • (i ∘ w) →
      logHeight u ≤ logHeight w + cone_polynomial_complexity_bound B * finrank ℚ L

end ArithmeticAnalysis

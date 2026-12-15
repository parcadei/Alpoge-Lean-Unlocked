import Mathlib

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2

open IntermediateField Module
open scoped NNReal

def eta_100 (x : ℝ≥0) : ℝ := -Real.log x

section Local
variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ}

def valued_family_condition (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0) (e : Fin r → V) : Prop :=
  ∀ a : Fin r → Ω, ν (∑ i, a i • e i) = Finset.univ.sup fun i => b (a i)

def PeriodPairCorrespondence (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0) (W : Submodule Ω V) : Prop :=
  ∃ (r : ℕ) (e : Fin r → V), Submodule.span Ω (Set.range e) = W ∧ valued_family_condition b ν e

variable (Ω) in
def compact_chart_density_gluing (ν : V → ℝ≥0) (e : Fin r → V) : ℝ≥0 := ⨅ g : Matrix.SpecialLinearGroup (Fin r) Ω, ∏ i, ν (∑ j, g.1 i j • e j)

open Classical in
def exists_valuation_adapted_coordinates (W : Submodule Ω V) : Fin (finrank Ω W) → V :=
  if _h : Module.Finite Ω W then fun i => (finBasis Ω W i).1 else 0

def drop (ν ν' : V → ℝ≥0) (W : Submodule Ω V) : ℝ := eta_100 (compact_chart_density_gluing Ω ν (exists_valuation_adapted_coordinates W)) - eta_100 (compact_chart_density_gluing Ω ν' (exists_valuation_adapted_coordinates W))

def exists_factor_cyclic_quotient (ν : V → ℝ≥0) (f : V →ₗ[Ω] V') (W : Submodule Ω V) (y : V') : ℝ≥0 := sInf {s | ∃ v ∈ W, f v = y ∧ ν v = s}

def affine_relation_bifiltration_transfer (b : Valuation Ω ℝ≥0) (A : Set V) (v : V) : ℝ≥0 :=
  sInf {s | ∃ (n : ℕ) (c : Fin n → Ω) (q : Fin n → V), (∀ i, q i ∈ A) ∧ (∀ i, b (c i) ≤ s) ∧ v = ∑ i, c i • q i}

end Local

variable (L : Type) {Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (t : Ω)

structure TrivialPolynomialReduction : Prop where
  char : CharZero L
  is_alg_closed_1 : IsAlgClosed L
  closed : IsAlgClosed Ω
  trans : Transcendental L t
  alg : Algebra.IsAlgebraic L⟮t⟯ Ω

def AbsoluteValueExtensionPoint : Type := {b : Valuation Ω ℝ≥0 // (∀ a : L, a ≠ 0 → b (algebraMap L Ω a) = 1) ∧
  (eta_100 (b t) = -1 ∨ ∃ c : L, eta_100 (b (t - algebraMap L Ω c)) = 1)}

def IterateUpperBound : Type := {N : IntermediateField L⟮t⟯ Ω // FiniteDimensional L⟮t⟯ N}

variable {L t}

def AbsoluteValueExtensionPoint.TranslatedFrame (b : AbsoluteValueExtensionPoint L t) (γ : Ω → Ω) (b' : AbsoluteValueExtensionPoint L t) : Prop := ∀ a, b'.1 a = b.1 (γ a)

def AbsoluteValueExtensionPoint.SamePowerClasses (N : IterateUpperBound L t) (b b' : AbsoluteValueExtensionPoint L t) : Prop := ∀ a ∈ N.1, b.1 a = b'.1 a

def AbsoluteValueExtensionPoint.exists_adjoin_coeffs_of_valuation_cover (N : IterateUpperBound L t) (b : AbsoluteValueExtensionPoint L t) : ℝ := sInf {s | 0 < s ∧ ∃ w ∈ N.1, eta_100 (b.1 w) = s}

def uniform_extension_property (p : AbsoluteValueExtensionPoint L t → Prop) : Prop := ∃ a : Ω, a ≠ 0 ∧ ∀ b : AbsoluteValueExtensionPoint L t, b.1 a = 1 → p b

def Isn_100 (φ : AbsoluteValueExtensionPoint L t → ℝ) : Prop := (∃ N, ∀ b b', AbsoluteValueExtensionPoint.SamePowerClasses N b b' → φ b = φ b') ∧ uniform_extension_property fun b => φ b = 0

open Classical in
structure PositivePlaceFunctional (I : (AbsoluteValueExtensionPoint L t → ℝ) → ℝ) : Prop where
  add : ∀ φ ψ, Isn_100 φ → Isn_100 ψ → I (φ + ψ) = I φ + I ψ
  smul : ∀ (c : ℝ) φ, Isn_100 φ → I (c • φ) = c * I φ
  nonneg : ∀ φ, Isn_100 φ → 0 ≤ φ → 0 ≤ I φ
  place : ∀ (N : IterateUpperBound L t) b, I (fun b' => if AbsoluteValueExtensionPoint.SamePowerClasses N b b' then b.exists_adjoin_coeffs_of_valuation_cover N else 0) = 1 / finrank L⟮t⟯ N.1

def mul_volume_ball_le_lintegral_of_circle_average : (AbsoluteValueExtensionPoint L t → ℝ) → ℝ := Classical.epsilon PositivePlaceFunctional

variable {V : Type} [AddCommGroup V] [Module Ω V] {r : ℕ}

def is_adapted_family (N : IterateUpperBound L t) (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) (e : Fin r → V) : Prop :=
  ∀ (γ : Ω ≃ₐ[N.1] Ω) b b', b.TranslatedFrame γ b' → ∀ a : Fin r → Ω, ν b' (∑ i, a i • e i) = ν b (∑ i, γ (a i) • e i)

def is_bounded_subspace (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) (W : Submodule Ω V) : Prop := (∀ b, PeriodPairCorrespondence b.1 (ν b) W) ∧
  ∃ (N : IterateUpperBound L t) (r : ℕ) (e : Fin r → V), Submodule.span Ω (Set.range e) = W ∧ is_adapted_family N ν e ∧
    uniform_extension_property fun b => valued_family_condition b.1 (ν b) e

def weighted_subspace_height (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) (W : Submodule Ω V) : ℝ := mul_volume_ball_le_lintegral_of_circle_average fun b => eta_100 (compact_chart_density_gluing Ω (ν b) (exists_valuation_adapted_coordinates W))

def bivariate_polynomial_size (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) (v : V) : ℝ := mul_volume_ball_le_lintegral_of_circle_average fun b => eta_100 (ν b v)

def subspace_norm_bound (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) (W : Submodule Ω V) (a : ℝ) : Prop :=
  ∀ W' ≤ W, -(a * (finrank Ω W - finrank Ω W' : ℝ)) ≤ weighted_subspace_height ν W - weighted_subspace_height ν W'

end w_arith.IntermediateFieldIndependence_2

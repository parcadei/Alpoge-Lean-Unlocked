import Mathlib
import P.ExistsRingMapsWithNilpotentImages_M16059

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ContinuousDifferentiability_1.K

open Metric Set Module

noncomputable section

structure ScaledLaurentMonomialData (X : Type) where
  U : Set X
  G : Set (X → ℝ)

inductive GeneratedDegreeBound {X : Type} (C : ScaledLaurentMonomialData X) : ℕ → (X → ℝ) → Prop
  | const (c : ℝ) : GeneratedDegreeBound C 0 (fun _ => c)
  | gen {g : X → ℝ} : g ∈ C.G → GeneratedDegreeBound C 1 g
  | add {d : ℕ} {f g : X → ℝ} : GeneratedDegreeBound C d f → GeneratedDegreeBound C d g → GeneratedDegreeBound C d (fun x => f x + g x)
  | mul {d e : ℕ} {f g : X → ℝ} : GeneratedDegreeBound C d f → GeneratedDegreeBound C e g → GeneratedDegreeBound C (d + e) (fun x => f x * g x)
  | mono {d e : ℕ} {f : X → ℝ} : d ≤ e → GeneratedDegreeBound C d f → GeneratedDegreeBound C e f
  | congr {d : ℕ} {f g : X → ℝ} : (∀ x ∈ C.U, g x = f x) → GeneratedDegreeBound C d f → GeneratedDegreeBound C d g

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def differential_order_condition_1 {X V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (C : ScaledLaurentMonomialData X) (d : ℕ) (F : X → V) : Prop :=
  ∀ l : V →L[ℝ] ℝ, GeneratedDegreeBound C d (fun x => l (F x))
def is_regular_within_at {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (U : Set X) (F : X → V) (x : X) : Prop :=
  x ∈ U ∧ F x = 0 ∧ Function.Bijective (fderiv ℝ F x)
def prime_transform_condition (C : ScaledLaurentMonomialData X) (d b : ℕ) : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (F : X → V),
    differential_order_condition_1 C d F → ∀ Z : Finset X, (∀ x ∈ Z, is_regular_within_at C.U F x) → Z.card ≤ b
def ScaledLaurentMonomialData.ext {X : Type} (C : ScaledLaurentMonomialData X) (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] : ScaledLaurentMonomialData (X × W) :=
  ⟨C.U ×ˢ univ, {h | (∃ g ∈ C.G, h = fun p => g p.1) ∨ ∃ l : W →L[ℝ] ℝ, h = fun p => l p.2}⟩
def differential_valuation_family_bound (C : ScaledLaurentMonomialData X) (b : ℕ → ℕ) : Prop :=
  ∀ (M : ℕ) (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W],
    finrank ℝ X + finrank ℝ W ≤ M → prime_transform_condition (C.ext W) M (b M)
def ScaledLaurentMonomialData.exists_column_choice_for_det_product {X : Type} (C : ScaledLaurentMonomialData X) (g : X → ℝ) : ScaledLaurentMonomialData X :=
  ⟨{x | x ∈ C.U ∧ g x ≠ 0}, insert (fun x => (g x)⁻¹) C.G⟩
def ScaledLaurentMonomialData.exists_spanning_families_of_power_bound {X : Type} (C : ScaledLaurentMonomialData X) (r : X → ℂ) : ScaledLaurentMonomialData X :=
  ⟨C.U, insert (fun x => (r x).re) (insert (fun x => (r x).im) C.G)⟩
def ScaledLaurentMonomialData.witt_filtration_finset_prod {X Y : Type} (C : ScaledLaurentMonomialData X) (D : ScaledLaurentMonomialData Y) : ScaledLaurentMonomialData (X × Y) :=
  ⟨C.U ×ˢ D.U, {h | (∃ g ∈ C.G, h = fun p => g p.1) ∨ ∃ g ∈ D.G, h = fun p => g p.2}⟩
def Smooth_1 (C : ScaledLaurentMonomialData X) : Prop := IsOpen C.U ∧ ∀ g ∈ C.G, ContDiffOn ℝ 1 g C.U
structure ControlledMovingFrame (C : ScaledLaurentMonomialData X) (α : ℕ) (ξ : X → X →L[ℝ] X) : Prop where
  smooth : Smooth_1 C
  bij : ∀ x ∈ C.U, Function.Bijective (ξ x)
  frame : ∀ g ∈ C.G, ∀ e : X, GeneratedDegreeBound C α (fun x => fderiv ℝ g x (ξ x e))
  homogeneous_dehomogenization_bound : ∃ ρ, GeneratedDegreeBound C α ρ ∧ (∀ x ∈ C.U, 0 ≤ ρ x) ∧ ∀ R : ℝ, IsCompact {x | x ∈ C.U ∧ ρ x ≤ R}
  sep : ∀ x ∈ C.U, ∀ ζ : X, ζ ≠ 0 → ∃ g ∈ C.G, fderiv ℝ g x ζ ≠ 0
structure ControlledDifferentialFactorization (C : ScaledLaurentMonomialData X) (α : ℕ) (ξ : X → X →L[ℝ] X) (K : ℕ) (c : X → ℂ) : Prop where
  diff : ContDiffOn ℝ 1 c C.U
  ex : ∃ (μ : X → ℂ) (A : X → X →L[ℝ] ℂ) (k : ℕ) (g : Fin k → X → ℝ), k ≤ α ∧
    DifferentiableOn ℝ μ C.U ∧ (∀ x ∈ C.U, μ x ≠ 0 ∧ ∀ ζ, fderiv ℝ c x ζ = μ x * A x ζ) ∧
    (∀ e : X, differential_order_condition_1 C α (fun x => A x (ξ x e))) ∧ (∀ i, GeneratedDegreeBound C α (g i) ∧ ∀ x ∈ C.U, |g i x| ≤ K) ∧
    ∀ x ∈ C.U, ∀ ζ, |(fderiv ℝ μ x ζ / μ x).im| ≤ ∑ i, |fderiv ℝ (g i) x ζ|
end

def coordinate_field : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : ScaledLaurentMonomialData X),
    (Smooth_1 C → ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (d : ℕ)
      (F : X → V), differential_order_condition_1 C d F → ContDiffOn ℝ 1 F C.U) ∧
    (∀ α ξ d f, ControlledMovingFrame C α ξ → GeneratedDegreeBound C d f → ∀ e, GeneratedDegreeBound C (d + α) (fun x => fderiv ℝ f x (ξ x e))) ∧
    (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (d : ℕ)
      (L : X → X →L[ℝ] V), (∀ e, differential_order_condition_1 C d (fun x => L x e)) →
      (finrank ℝ V = finrank ℝ X → ∃ J, GeneratedDegreeBound C (finrank ℝ X * d) J ∧
        ∀ x, J x ≠ 0 ↔ Function.Bijective (L x)) ∧
      (finrank ℝ V + 1 = finrank ℝ X → ∃ t : X → X, differential_order_condition_1 C (finrank ℝ X * d) t ∧
        ∀ x, L x (t x) = 0 ∧ (Function.Surjective (L x) ↔ t x ≠ 0))) ∧
    (∀ d (f : X → ℂ), differential_order_condition_1 C d f ↔ GeneratedDegreeBound C d (fun x => (f x).re) ∧ GeneratedDegreeBound C d (fun x => (f x).im)) ∧
    (∀ d (f : X → ℝ), differential_order_condition_1 C d f ↔ GeneratedDegreeBound C d f) ∧
    (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (d e : ℕ) (L : X → X →L[ℝ] V) (t : X → X),
      (∀ v, differential_order_condition_1 C d (fun x => L x v)) → differential_order_condition_1 C e t → differential_order_condition_1 C (d + e) (fun x => L x (t x))) ∧
    ∀ d e (f g : X → ℂ), differential_order_condition_1 C d f → differential_order_condition_1 C e g → differential_order_condition_1 C (d + e) (fun x => f x * g x)
def smooth_action_condition_2 : Prop :=
  ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (C : ScaledLaurentMonomialData X) (D : ScaledLaurentMonomialData Y) (b : ℕ → ℕ),
    (∀ (φ : Y → X) (e : ℕ), 1 ≤ e → Smooth_1 C → IsOpen D.U → MapsTo φ D.U C.U → InjOn φ D.U →
      (∀ y ∈ D.U, DifferentiableAt ℝ φ y ∧ Function.Bijective (fderiv ℝ φ y)) →
      (∀ h ∈ D.G, ∃ f, GeneratedDegreeBound C e f ∧ ∀ y ∈ D.U, h y = f (φ y)) → differential_valuation_family_bound C b → differential_valuation_family_bound D (fun M => b (e * M))) ∧
    (Smooth_1 C → differential_valuation_family_bound C b → differential_valuation_family_bound (C.ext Y) b) ∧
    (Smooth_1 C → differential_valuation_family_bound C b → ∀ M, finrank ℝ X ≤ M → prime_transform_condition C M (b M)) ∧
    ∀ (n : ℕ) (O : Fin n → Set X), C.U ⊆ ⋃ i, O i → (∀ i, differential_valuation_family_bound ⟨C.U ∩ O i, C.G⟩ b) →
      differential_valuation_family_bound C (fun M => n * b M)
def differential_order_extension_from_graph : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : ScaledLaurentMonomialData X)
    (b : ℕ → ℕ) (e : ℕ), Smooth_1 C →
    (∀ (r : X → ℂ) (p : X × ℂ → ℂ), ContDiffOn ℝ 1 r C.U → differential_order_condition_1 (C.ext ℂ) e p →
      (∀ x ∈ C.U, p (x, r x) = 0 ∧ Function.Bijective (fderiv ℝ (fun y => p (x, y)) (r x))) →
      differential_valuation_family_bound C b → differential_valuation_family_bound (C.exists_spanning_families_of_power_bound r) (fun M => b (M + e + 2))) ∧
    (∀ g, GeneratedDegreeBound C e g → differential_valuation_family_bound C b → differential_valuation_family_bound (C.exists_column_choice_for_det_product g) (fun M => b (M + e + 3))) ∧
    ∀ (r : X → ℂ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (F : X → V), differential_order_condition_1 (C.exists_spanning_families_of_power_bound r) e F →
      ∃ F' : X × ℂ → V, differential_order_condition_1 (C.ext ℂ) e F' ∧ ∀ x ∈ C.U, F x = F' (x, r x)
def controlled_differential_factorization_prod_map : Prop :=
  ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (C : ScaledLaurentMonomialData X) (α : ℕ)
    (ξ : X → X →L[ℝ] X), 2 ≤ α → ControlledMovingFrame C α ξ →
    (∀ e g, GeneratedDegreeBound C e g → ControlledMovingFrame (C.exists_column_choice_for_det_product g) (α + e + 2) ξ ∧
      ∀ K c, ControlledDifferentialFactorization C α ξ K c → ControlledDifferentialFactorization (C.exists_column_choice_for_det_product g) (α + e + 2) ξ K c) ∧
    ControlledMovingFrame (C.ext Y) α (fun p => (ξ p.1).prodMap (ContinuousLinearMap.id ℝ Y)) ∧
    ∀ (D : ScaledLaurentMonomialData Y) (η : Y → Y →L[ℝ] Y), ControlledMovingFrame D α η →
      ControlledMovingFrame (C.witt_filtration_finset_prod D) α (fun p => (ξ p.1).prodMap (η p.2)) ∧
      ∀ K c, ControlledDifferentialFactorization D α η K c → ControlledDifferentialFactorization (C.witt_filtration_finset_prod D) α (fun p => (ξ p.1).prodMap (η p.2)) K (fun p => c p.2)
def prime_level_subgroup_1 : Prop := differential_valuation_family_bound (⟨univ, ∅⟩ : ScaledLaurentMonomialData (Fin 0 → ℂ)) (fun M => (M + 2) ^ (4 * (M + 1) ^ 2))
def Lift {X V : Type} [NormedAddCommGroup X] [NormedAddCommGroup V] [NormedSpace ℝ V] (U : Set X)
    (H : X → V) (v d : V) (a b : ℝ) (σ : ℝ → X) : Prop :=
  ContinuousOn σ (Icc a b) ∧ ∀ t ∈ Icc a b, σ t ∈ U ∧ H (σ t) = v + t • d
def regular_on {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (U : Set X) (H : X → V) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 1 H U ∧ ∀ x ∈ U, Function.Bijective (fderiv ℝ H x)
def differentiability_condition_46 : Prop :=
  ∀ (X V : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (U : Set X) (H : X → V),
    regular_on U H →
    (∀ (a b : ℝ) (σ σ' : ℝ → X), ContinuousOn σ (Icc a b) → ContinuousOn σ' (Icc a b) →
      (∀ t ∈ Icc a b, σ t ∈ U ∧ σ' t ∈ U ∧ H (σ t) = H (σ' t)) → (∃ t ∈ Icc a b, σ t = σ' t) →
        ∀ t ∈ Icc a b, σ t = σ' t) ∧
    (∀ v d a b σ, Lift U H v d a b σ → ∀ t ∈ Ioo a b, ∃ ζ, HasDerivAt σ ζ t ∧ fderiv ℝ H (σ t) ζ = d) ∧
    ∀ is_admissible_complex_vector : Set X, IsCompact is_admissible_complex_vector → is_admissible_complex_vector ⊆ U → ∃ ε > 0, ∀ x ∈ is_admissible_complex_vector, ∃ s : V → X,
      ContinuousOn s (ball (H x) ε) ∧ s (H x) = x ∧ ∀ v ∈ ball (H x) ε, s v ∈ U ∧ H (s v) = v
def differential_continuity_condition_1 : Prop :=
  ∀ (X V : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (U : Set X) (H : X → V)
    (ρ : X → ℝ) (R₀ : ℝ) (ι : Type) [Fintype ι] (p : ι → X) (d : ι → V), regular_on U H →
    ContDiffOn ℝ 1 ρ U → (∀ R : ℝ, IsCompact {x | x ∈ U ∧ ρ x ≤ R}) →
    (∀ i, p i ∈ U ∧ ρ (p i) ≤ R₀ ∧ d i ≠ 0) →
      ∃ R, R₀ < R ∧ R < R₀ + 1 ∧ ∀ i, ∃ (τ : ℝ) (σ : ℝ → X), 0 < τ ∧ Lift U H (H (p i)) (d i) 0 τ σ ∧
        σ 0 = p i ∧ ρ (σ τ) = R ∧ ∃ ζ, fderiv ℝ H (σ τ) ζ = d i ∧ fderiv ℝ ρ (σ τ) ζ ≠ 0
def EffectiveFiberHypotheses : Prop :=
  ∀ (X V : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (C : ScaledLaurentMonomialData X) (M b : ℕ)
    (ξ : X → X →L[ℝ] X) (F : X → V) (u : X → ℝ) (E : Finset X), ControlledMovingFrame C M ξ → prime_transform_condition C M b →
    differential_order_condition_1 C M F → regular_on C.U (fun x => (F x, u x)) → (∀ x ∈ E, x ∈ C.U ∧ F x = 0) →
      ∃ (n : ℕ) (a a' : Fin n → ℝ) (σ : Fin n → ℝ → X), n ≤ b ∧
        (∀ j, Lift C.U (fun x => (F x, u x)) (0, 0) (0, 1) (a j) (a' j) (σ j)) ∧
        ∀ x ∈ E, ∃ j, ∃ t ∈ Ioo (a j) (a' j), σ j t = x
def continuous_derivative_condition_5 : Prop :=
  ∀ (a b V B ε : ℝ) (G : ℕ) (κ κ' h_arg_14523 : ℝ → ℂ) (Φ Φ' : ℝ → ℝ) (E : Fin G → Finset ℝ), 0 < ε → 0 ≤ V →
    0 ≤ B → (∀ t ∈ Ioo a b, HasDerivAt κ (κ' t) t ∧ HasDerivAt κ' (h_arg_14523 t) t ∧ κ' t ≠ 0 ∧
      HasDerivAt Φ (Φ' t) t ∧ |(h_arg_14523 t / κ' t).im| ≤ Φ' t ∧ |Φ t| ≤ V ∧ ‖κ t‖ ≤ B) →
    (∀ g, ∀ t ∈ E g, t ∈ Ioo a b ∧ (κ t * Complex.exp (-((g : ℝ) / G : ℝ) * Complex.I)).im = 0) →
    (∀ g, ∀ t ∈ E g, ∀ t' ∈ E g, t < t' → ∃ s ∈ Icc t t', ε ≤ ‖κ s - κ t‖) →
      (∑ g, ((E g).card : ℝ)) ≤ (16 * V + 4) * (2 * G + 16 * B / ε + 8)
def dominates_ackermann : Prop :=
  ∀ (X V : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (C : ScaledLaurentMonomialData X) (M K : ℕ) (b : ℕ → ℕ)
    (ξ : X → X →L[ℝ] X) (c : X → ℂ) (F : X → V) (Z : Finset X), 10 ≤ M → 1 ≤ K → finrank ℝ X ≤ M →
    Monotone b → differential_valuation_family_bound C b → ControlledMovingFrame C M ξ → ControlledDifferentialFactorization C M ξ K c → differential_order_condition_1 C M F →
    (∀ x ∈ Z, is_regular_within_at C.U (fun y => (F y, c y)) x) → Z.card ≤ K * M ^ 4 * b (M ^ 10)
def scalar_condition_1 : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : ScaledLaurentMonomialData X) (D : ScaledLaurentMonomialData ℂ)
    (K : ℕ) (b : ℕ → ℕ) (ξ : X → X →L[ℝ] X) (η : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (r : ℂ → ℂ)
    (g : ℂ × ℂ → ℝ) (c : ℂ × ℂ → ℂ), 1 ≤ K → Monotone b → ControlledMovingFrame C 30 ξ → Smooth_1 D →
    ContDiffOn ℝ 1 r D.U → GeneratedDegreeBound (D.ext ℂ) 2 g →
    ControlledMovingFrame ⟨{p | p.1 ∈ D.U ∧ 0 < g p}, ((D.ext ℂ).exists_column_choice_for_det_product g).G⟩ 30 η →
    ControlledDifferentialFactorization ⟨{p | p.1 ∈ D.U ∧ 0 < g p}, ((D.ext ℂ).exists_column_choice_for_det_product g).G⟩ 30 η K c →
    (∀ z ∈ D.U, 0 < g (z, r z) ∧ c (z, r z) = 0 ∧
      Function.Bijective (fderiv ℝ (fun y => c (z, y)) (r z))) →
    differential_valuation_family_bound (C.witt_filtration_finset_prod D) b → differential_valuation_family_bound (C.witt_filtration_finset_prod (D.exists_spanning_families_of_power_bound r)) (fun M => K * (M + 30) ^ 4 * b ((M + 30) ^ 11))
def Base (D : ScaledLaurentMonomialData ℂ) (n : ℕ) : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : ScaledLaurentMonomialData X) (b : ℕ → ℕ),
    Smooth_1 C → Monotone b → differential_valuation_family_bound C b → differential_valuation_family_bound (C.witt_filtration_finset_prod D) (fun M => b (M + n))
def smooth_map_condition_1 : Prop :=
  (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : ScaledLaurentMonomialData X) (α : ℕ)
    (ξ : X → X →L[ℝ] X),
    (∀ α', α ≤ α' → ControlledMovingFrame C α ξ → ControlledMovingFrame C α' ξ) ∧
    (∀ r : X → ℂ, ControlledMovingFrame C α ξ → ContDiffOn ℝ 1 r C.U →
      (∀ e, differential_order_condition_1 (C.exists_spanning_families_of_power_bound r) α (fun x => fderiv ℝ r x (ξ x e))) → ControlledMovingFrame (C.exists_spanning_families_of_power_bound r) α ξ) ∧
    ∀ e g, Smooth_1 C → GeneratedDegreeBound C e g → ControlledMovingFrame (C.exists_column_choice_for_det_product g) α ξ → ControlledMovingFrame ⟨{x | x ∈ C.U ∧ 0 < g x}, (C.exists_column_choice_for_det_product g).G⟩ α ξ) ∧
  (∀ (U : Set ℂ) (x : ℂ → ℂ), IsOpen U → DifferentiableOn ℂ x U → InjOn x U → (∀ z ∈ U, deriv x z ≠ 0) →
    Base ⟨U, {fun z => (x z).re, fun z => (x z).im}⟩ 0) ∧
  ∀ (D : ScaledLaurentMonomialData ℂ) (n e : ℕ), Smooth_1 D → Base D n →
    (∀ n', n ≤ n' → Base D n') ∧
    (∀ (r : ℂ → ℂ) (p : ℂ × ℂ → ℂ), ContDiffOn ℝ 1 r D.U → differential_order_condition_1 (D.ext ℂ) e p →
      (∀ z ∈ D.U, p (z, r z) = 0 ∧ ∃ w ≠ 0, HasDerivAt (fun y => p (z, y)) w (r z)) →
      Base (D.exists_spanning_families_of_power_bound r) (n + e + 2)) ∧
    ∀ g, GeneratedDegreeBound D e g → (∀ z ∈ D.U, g z ≠ 0) → Base ⟨D.U, insert (fun z => (g z)⁻¹) D.G⟩ (n + e + 3)

def component_mul_projection_apply (z : ℂ) : ℂ := EisensteinSeries.E2 (UpperHalfPlane.ofComplex z)
def complex_auxiliary_function_1 (z : ℂ) : ℂ := ModularForm.E₄ (UpperHalfPlane.ofComplex z)
def projection_relations_vanish (z : ℂ) : ℂ := ModularForm.E₆ (UpperHalfPlane.ofComplex z)
def complex_transform (z : ℂ) : ℂ := ModularForm.eta z ^ 4
def prod_ratio_le_of_pointwise_le (z : ℂ) : ℂ := complex_auxiliary_function_1 z / complex_transform z ^ 2
def lift_compatibility_of_intertwining (z : ℂ) : ℂ := projection_relations_vanish z / complex_transform z ^ 3
def commute_or_bounded_common_multiple (z : ℂ) : ℂ := component_mul_projection_apply z / complex_transform z
def complex_normalization_constant : ℂ := 2 * Real.pi * Complex.I
def complex_real_linear_map (z : ℂ) : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (complex_normalization_constant * complex_transform z)⁻¹
def complex_block_matrix : Prop :=
  (∀ z ∈ EllipticFunctionArithmetic.matrix_point_compatibility, complex_transform z ≠ 0 ∧ complex_transform z ^ 6 = bounded_relation_complexity_of_projection z ∧ prod_ratio_le_of_pointwise_le z ^ 3 - lift_compatibility_of_intertwining z ^ 2 = 1728 ∧ EllipticFunctionArithmetic.complex_differential_factor z = prod_ratio_le_of_pointwise_le z ^ 3 ∧
    HasDerivAt complex_transform (complex_normalization_constant * complex_transform z * (complex_transform z * commute_or_bounded_common_multiple z / 6)) z ∧ HasDerivAt prod_ratio_le_of_pointwise_le (complex_normalization_constant * complex_transform z * (-lift_compatibility_of_intertwining z / 3)) z ∧
    HasDerivAt lift_compatibility_of_intertwining (complex_normalization_constant * complex_transform z * (-prod_ratio_le_of_pointwise_le z ^ 2 / 2)) z ∧
    HasDerivAt commute_or_bounded_common_multiple (complex_normalization_constant * complex_transform z * (-(commute_or_bounded_common_multiple z ^ 2 + prod_ratio_le_of_pointwise_le z) / 12)) z ∧
    HasDerivAt component_mul_projection_apply (complex_normalization_constant * (component_mul_projection_apply z ^ 2 - complex_auxiliary_function_1 z) / 12) z ∧ HasDerivAt complex_auxiliary_function_1 (complex_normalization_constant * (component_mul_projection_apply z * complex_auxiliary_function_1 z - projection_relations_vanish z) / 3) z ∧
    HasDerivAt projection_relations_vanish (complex_normalization_constant * (component_mul_projection_apply z * projection_relations_vanish z - complex_auxiliary_function_1 z ^ 2) / 2) z) ∧
  ∀ z : ℂ, 7 / 10 ≤ z.im → ‖component_mul_projection_apply z - 1‖ ≤ 120 * ‖EllipticFunctionArithmetic.eval_product_coeff_relation z‖ ∧ ‖complex_auxiliary_function_1 z - 1‖ ≤ 1200 * ‖EllipticFunctionArithmetic.eval_product_coeff_relation z‖ ∧
    ‖projection_relations_vanish z - 1‖ ≤ 2520 * ‖EllipticFunctionArithmetic.eval_product_coeff_relation z‖ ∧ ‖complex_transform z / EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6) - 1‖ ≤ 10 * ‖EllipticFunctionArithmetic.eval_product_coeff_relation z‖
structure projections_preserve_neg_eigenspace (D : ScaledLaurentMonomialData ℂ) : Prop where
  sub : D.U ⊆ EllipticFunctionArithmetic.matrix_point_compatibility
  base : Base D 100
  nice : ControlledMovingFrame D 10 complex_real_linear_map
  p2 : differential_order_condition_1 D 1 prod_ratio_le_of_pointwise_le
  projection_eq_of_bracket_eq_zero : differential_order_condition_1 D 1 lift_compatibility_of_intertwining
  ex : ∃ (frame_residual lam h_loc_24045 : ℂ → ℂ) (a : ℂ) (g : Fin 3 → ℂ → ℝ), differential_order_condition_1 D 2 frame_residual ∧ differential_order_condition_1 D 2 lam ∧ differential_order_condition_1 D 2 h_loc_24045 ∧
    DifferentiableOn ℂ frame_residual D.U ∧ DifferentiableOn ℂ lam D.U ∧ (∀ i, GeneratedDegreeBound D 2 (g i)) ∧
    ∀ z ∈ D.U, lam z * h_loc_24045 z = 1 ∧ ‖(commute_or_bounded_common_multiple z - frame_residual z) * h_loc_24045 z‖ < 1 ∧ (∀ i, |g i z| ≤ 1) ∧
      ‖(z - a) * complex_transform z * lam z‖ ≤ 1 / 4 ∧ ∀ e : ℂ, |(complex_normalization_constant * component_mul_projection_apply z / 6 * e).im| +
        4 * (‖deriv (fun w => (w - a) * complex_transform w * lam w) z‖ +
          ‖deriv (fun w => (w - a) * complex_transform w * (commute_or_bounded_common_multiple w - frame_residual w)) z‖) * ‖e‖ ≤ ∑ i, |fderiv ℝ (g i) z e|
def complex_sequence_estimate : Prop :=
  ∀ D : ScaledLaurentMonomialData ℂ, projections_preserve_neg_eigenspace D → ∃ D' : ScaledLaurentMonomialData ℂ, D'.U = D.U ∧ ControlledMovingFrame D' 30 complex_real_linear_map ∧ differential_order_condition_1 D' 6 id ∧ differential_order_condition_1 D' 6 component_mul_projection_apply ∧
    differential_order_condition_1 D' 6 complex_auxiliary_function_1 ∧ differential_order_condition_1 D' 6 projection_relations_vanish ∧ differential_order_condition_1 D' 6 (fun z => (bounded_relation_complexity_of_projection z)⁻¹) ∧
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : ScaledLaurentMonomialData X)
      (ξ : X → X →L[ℝ] X) (b : ℕ → ℕ), Monotone b → ControlledMovingFrame C 30 ξ → differential_valuation_family_bound C b →
        differential_valuation_family_bound (C.witt_filtration_finset_prod D') (fun M => (M + 100) ^ 2000 * b ((M + 100) ^ 2000))
def mutual_dependence_and_separation_1 : Prop :=
  ∀ z₀ : ℂ, 3 / 4 ≤ z₀.im → z₀.im ≤ 20 → ∃ D, projections_preserve_neg_eigenspace D ∧ ball z₀ (1 / 10 ^ 224) ⊆ D.U
def continuous_derivative_bound_3 : Prop := ∀ a : ℝ, ∃ D, projections_preserve_neg_eigenspace D ∧ {z : ℂ | |z.re - a| ≤ 1 / 8 ∧ 20 ≤ z.im} ⊆ D.U
def ThetaCoordinateChart (N : ℕ) : ScaledLaurentMonomialData (Fin N → ℂ) :=
  ⟨{z | ∀ i, |(z i).re| < 1 ∧ 3 / 4 < (z i).im},
    {h | ∃ i, ∃ f ∈ ({id, component_mul_projection_apply, complex_auxiliary_function_1, projection_relations_vanish, fun z => (bounded_relation_complexity_of_projection z)⁻¹} : Set (ℂ → ℂ)),
      (h = fun z => (f (z i)).re) ∨ h = fun z => (f (z i)).im}⟩
def theta_chart_differential_valuation_bound : Prop := ∀ N, differential_valuation_family_bound (ThetaCoordinateChart N) (fun M => exists_ring_maps_with_nilpotent_images 6 (M + 16))

end

end ContinuousDifferentiability_1.K

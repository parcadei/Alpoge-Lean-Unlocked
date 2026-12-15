module
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.FieldTheory.TranscendentalSeparable
public import Mathlib.RingTheory.WittVector.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.Perfect

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

section Field

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]

def indexed_family_condition {ι : Type} (x : ι → K) : Prop :=
  IsTranscendenceBasis k x ∧ Algebra.IsSeparable (IntermediateField.adjoin k (Set.range x)) K


def bounded_monomial_sum {R : Type} [CommRing R] (p : ℕ) {g : ℕ} (x : Fin g → R)
    (c : (Fin g → Fin p) → R) : R :=
  ∑ a, c a ^ p * ∏ j, x j ^ (a j : ℕ)

variable (p : ℕ) (K)

structure CartierOperatorLaws (C : Ω[K⁄k] →+ Ω[K⁄k]) : Prop where
  joint_modular_model_smul : ∀ (f : K) (ω : Ω[K⁄k]), C (f ^ p • ω) = f • C ω
  map_exact : ∀ f : K, C (KaehlerDifferential.D k K f) = 0
  cartier_pow_smul_differential : ∀ f : K,
    C (f ^ (p - 1) • KaehlerDifferential.D k K f) = KaehlerDifferential.D k K f

end Field

section NormalizedMomentBounds

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] (σ : Type)

def universal_witt_coordinate_1 (j : σ) : WittVector p (MvPolynomial (σ × Fin 2) k) :=
  WittVector.mk p fun n => if n = 0 then X (j, 0) else if n = 1 then X (j, 1) else 0

variable {σ}

def witt_polynomial_to_paired_variables (F : MvPolynomial σ (WittVector p k)) (n : ℕ) : MvPolynomial (σ × Fin 2) k :=
  (eval₂ (WittVector.map (C : k →+* MvPolynomial (σ × Fin 2) k)) (universal_witt_coordinate_1 p k σ) F).coeff n

def paired_variable_transform (j : σ) (P : MvPolynomial (σ × Fin 2) k) : MvPolynomial (σ × Fin 2) k :=
  pderiv (j, 0) P - X (j, 0) ^ (p - 1) * pderiv (j, 1) P

def constant_degree_atlas (P : MvPolynomial σ k) : MvPolynomial (σ × Fin 2) k :=
  rename (fun j => (j, (0 : Fin 2))) P

def valuation_reduction_in_tower (F : MvPolynomial σ (WittVector p k)) : MvPolynomial σ k :=
  map (WittVector.constantCoeff : WittVector p k →+* k) F

end NormalizedMomentBounds


section Module

variable (p : ℕ) [Fact p.Prime] (k : Type) {K σ κ : Type} [Field k] [Field K] [Algebra k K]

def doubled_coordinates (ξ : σ → K) : σ × Fin 2 → K := fun v => if v.2 = 0 then ξ v.1 else 0

def universal_witt_vector (ξ : σ → K) (F : MvPolynomial σ (WittVector p k)) : K × (σ → K) :=
  (aeval (doubled_coordinates ξ) (witt_polynomial_to_paired_variables p k F 1),
    fun j => aeval (doubled_coordinates ξ) (pderiv (j, 1) (witt_polynomial_to_paired_variables p k F 1)))

def tangent_relation_space (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)) :
    Submodule K (K × (σ → K)) :=
  Submodule.span K (Set.range fun i => universal_witt_vector p k ξ (G i))

abbrev tangent_relation (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)) : Type :=
  (K × (σ → K)) ⧸ tangent_relation_space p k ξ G

def witt_polynomial_scalar_map (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)) :
    K →ₗ[K] tangent_relation p k ξ G :=
  (tangent_relation_space p k ξ G).mkQ ∘ₗ LinearMap.inl K K (σ → K)

def witt_polynomial_representative (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k))
    (F : MvPolynomial σ (WittVector p k)) : tangent_relation p k ξ G :=
  Submodule.Quotient.mk (universal_witt_vector p k ξ F)

abbrev witt_relation_space (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)) : Type :=
  (σ → K) ⧸ (tangent_relation_space p k ξ G).map (LinearMap.snd K K (σ → K))

def witt_relation_linear_map (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)) :
    tangent_relation p k ξ G →ₗ[K] witt_relation_space p k ξ G :=
  Submodule.mapQ _ _ (LinearMap.snd K K (σ → K)) (Submodule.le_comap_map _ _)

def period_coordinate_vector (ξ : σ → K) (F : MvPolynomial σ (WittVector p k)) : σ → K :=
  fun j => aeval ξ (pderiv j (valuation_reduction_in_tower p k F))

def eval_section_at_point (ξ : σ → K) (F : MvPolynomial σ (WittVector p k)) : K :=
  aeval ξ (valuation_reduction_in_tower p k F)

structure IndependentWittRelations [Fintype σ] (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)) :
    Prop where
  local_ratio_and_ne_zero : IntermediateField.adjoin k (Set.range ξ) = ⊤
  frobenius_lift_approximation : ∀ i, eval_section_at_point p k ξ (G i) = 0
  independent : LinearIndependent K fun i => period_coordinate_vector p k ξ (G i)
  relations : ∀ b : σ → K, ∑ j, b j • KaehlerDifferential.D k K (ξ j) = 0 ↔
    b ∈ Submodule.span K (Set.range fun i => period_coordinate_vector p k ξ (G i))

variable [Fintype σ]

def coordinate_differential_pair (ξ : σ → K) (v : K × (σ → K)) : Ω[K⁄k] × (σ → Ω[K⁄k]) :=
  (KaehlerDifferential.D k K v.1 - ∑ j, (v.2 j * ξ j ^ (p - 1)) • KaehlerDifferential.D k K (ξ j),
    fun j => KaehlerDifferential.D k K (v.2 j))

end Module

end w_arith.AbelianHeights_1

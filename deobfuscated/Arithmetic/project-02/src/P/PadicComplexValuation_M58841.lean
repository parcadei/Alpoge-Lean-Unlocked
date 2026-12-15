import Mathlib

noncomputable section

open Polynomial Finset
open scoped Classical

namespace w_arith.respects_degree_bound

structure PadicComplexValuation (K : Type) [Field K] where
  ord : K → ℤ
  π : K
  pi_ne_zero_iff_eventually_ne_zero : π ≠ 0
  ord_uniformizer : ord π = 1
  zero : ord 0 = 0
  mul : ∀ a b, a ≠ 0 → b ≠ 0 → ord (a * b) = ord a + ord b
  add : ∀ a b, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → min (ord a) (ord b) ≤ ord (a + b)
  nat : ∀ n : ℕ, n ≠ 0 → ord (n : K) = 0

variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K]

namespace PadicComplexValuation

variable (v : PadicComplexValuation K)

def domain_vector_condition (n : ℤ) (a : K) : Prop := a = 0 ∨ n ≤ v.ord a

def coordinate_pow_mem_of_homogeneous_system (a : K) : ℤ := max 0 (-v.ord a)

def polynomial_valuation_interval (c : K) (l n : ℤ) (h : K[X]) : Prop := ∀ j : ℕ, v.domain_vector_condition (n - j * l) ((taylor c h).coeff j)

def exists_multiple_of_eigenvalue_mem (I : Finset K) (c : K) (l : ℤ) : Finset K := I.filter fun x => v.domain_vector_condition l (x - c)

def valuation_range (I : Finset K) (ρ σ : ℤ) : Prop := ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ρ ≤ v.ord (x - y) ∧ v.ord (x - y) ≤ σ

def family_weight (I : Finset K) (ρ σ : ℤ) : Finset (ℤ × Finset K) :=
  ((Ioc ρ σ ×ˢ I).image fun p => (p.1, v.exists_multiple_of_eigenvalue_mem I p.2 p.1)).filter fun E => 2 ≤ #E.2

def polynomial_map_pair_and_map_condition (I : Finset K) (ρ : ℤ) (c : K) (l : ℤ) : Prop := c ∈ I ∧ ρ ≤ l ∧ 2 ≤ #(v.exists_multiple_of_eigenvalue_mem I c l)

def up (I : Finset K) (ρ : ℤ) (μ : ℤ × Finset K → ℤ) (c : K) (l : ℤ) : ℤ := ∑ i ∈ Ioc ρ l, μ (i, v.exists_multiple_of_eigenvalue_mem I c i)

def is_unit_of_specialized_block_matrix (I : Finset K) : ℕ := (I ×ˢ I).sup fun p => (v.ord (p.1 - p.2)).natAbs

def T (k : Type) [Field k] [Algebra k K] : Set (Derivation k K K) := {e | ∀ a, v.domain_vector_condition 0 a → v.domain_vector_condition 0 (e a)}

def Over [Algebra K L] (V : ValuationSubring L) : Prop := ∀ a : K, algebraMap K L a ∈ V ↔ v.domain_vector_condition 0 a

end PadicComplexValuation

def wt (c : ℝ) (n j : ℕ) : ℝ := if 2 ≤ j ∧ j < n then j * (n + 1 - j) / n - c else 0

def PadicComplexValuation.F (v : PadicComplexValuation K) (c : ℝ) (I : Finset K) : ℝ := ∑ E ∈ v.family_weight I (-v.is_unit_of_specialized_block_matrix I) (v.is_unit_of_specialized_block_matrix I), wt c #I #E.2

inductive HomogeneousDerivationPolynomial : ℕ → (Derivation k K K → K) → Prop
  | const (a : K) : HomogeneousDerivationPolynomial 0 fun _ => a
  | lin (x : K) : HomogeneousDerivationPolynomial 1 fun e => e x
  | zero (n : ℕ) : HomogeneousDerivationPolynomial n fun _ => 0
  | add {n : ℕ} {f g : Derivation k K K → K} : HomogeneousDerivationPolynomial n f → HomogeneousDerivationPolynomial n g → HomogeneousDerivationPolynomial n fun e => f e + g e
  | mul {m n : ℕ} {f g : Derivation k K K → K} : HomogeneousDerivationPolynomial m f → HomogeneousDerivationPolynomial n g → HomogeneousDerivationPolynomial (m + n) fun e => f e * g e

def RationalMatrixFamilyBounds (k : Type) [Field k] [Algebra k L] (V : ValuationSubring L) : Submodule V Ω[L⁄k] :=
  Submodule.span V (Set.range fun a : L => a⁻¹ • KaehlerDifferential.D k L a)

def padic_complex_valuation_condition : Prop := ∀ (k L Λ : Type) [Field k] [CharZero k] [Field L] [Algebra k L] [Fintype Λ] (τ : Λ → Ω[L⁄k]) (m : ℕ)
  (s : L) (y : Option Λ → L), (⊤ : IntermediateField k L).FG → LinearIndependent L τ → 1 ≤ m → s ≠ 0 →
  (∀ V : ValuationSubring L, (∀ a, algebraMap k L a ∈ V) → ∃ c : Λ → L, (∀ i, c i ≠ 0 ∧ (c i)⁻¹ • τ i ∈ RationalMatrixFamilyBounds k V) ∧
    s * ∏ i, c i ^ m ∈ V ∧ ∀ j, (s * ∏ i, c i ^ m) * y j ∈ V) → ¬ AlgebraicIndependent k y

def PadicComplexValuation.evaluation_at_injective_places (v : PadicComplexValuation K) (Z : Finset K) : ℝ := ∑ z ∈ Z, (v.coordinate_pow_mem_of_homogeneous_system z : ℝ)

variable (k) in
structure Flat (Z : Finset K) (γ : PadicComplexValuation K → ℕ) (𝒱 : Set (PadicComplexValuation K)) : Prop where
  bdd : ∀ a : K, ∃ M : ℤ, ∀ v ∈ 𝒱, |v.ord a| ≤ M
  dual : ∀ v ∈ 𝒱, ∀ w : Ω[K⁄k], (∀ e ∈ v.T k, v.domain_vector_condition 0 (e.liftKaehlerDifferential w)) →
    ∃ (n : ℕ) (a b : Fin n → K), (∀ i, v.domain_vector_condition 0 (a i) ∧ v.domain_vector_condition 0 (b i)) ∧ w = ∑ i, a i • KaehlerDifferential.D k K (b i)
  exists_ring_model_of_product_independence : ∀ (N : ℕ) (Δ : Derivation k K K → K), HomogeneousDerivationPolynomial N Δ → (∃ e, Δ e ≠ 0) → ∀ η : ℝ, 0 < η → ∃ (u : K) (M : ℕ), u ≠ 0 ∧ 1 ≤ M ∧
    ∀ v ∈ 𝒱, ∃ e ∈ v.T k, Δ e ≠ 0 ∧ (v.ord (Δ e) : ℝ) ≤ v.ord u / M + N * γ v + η * v.evaluation_at_injective_places Z
  fib : ∀ S : Finset K, ∃ k' : IntermediateField k K, (∃ z ∈ Z, Transcendental k' z) ∧
    ∀ V : ValuationSubring K, (∀ a ∈ k', a ∈ V) → (∀ a ∈ S, a ∈ V) ∨ ∃ v ∈ 𝒱, v.Over V

end w_arith.respects_degree_bound

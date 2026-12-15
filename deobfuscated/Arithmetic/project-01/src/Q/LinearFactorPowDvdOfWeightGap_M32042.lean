module
public import Q.CoeffZeroMemWeightFiltration_M94296

@[expose] public section

noncomputable section
namespace MultivariatePolynomial_2
open MvPolynomial
open scoped Polynomial ENNReal

def weighted_polynomial_relation_1 {σ R : Type*} [CommSemiring R] (w : σ → ℕ) (N : ℕ) (P : MvPolynomial σ R) : Prop :=
  ∀ a ∈ P.support, Finsupp.weight w a ≤ N

def le_support_weight {σ R : Type*} [CommSemiring R] (w : σ → ℕ) (s : ℕ) (P : MvPolynomial σ R) : Prop :=
  ∀ a ∈ P.support, s ≤ Finsupp.weight w a

structure Mri_100 (S : Type*) [CommRing S] where
  F : ℤ → AddSubgroup S
  one : (1 : S) ∈ F 0
  mul : ∀ {x y : ℤ} {a b : S}, a ∈ F x → b ∈ F y → a * b ∈ F (x + y)

abbrev V (n : ℕ) := Fin n × ℕ

def vector_weight_1 (p : ℕ) {n : ℕ} (v : V n) : ℕ := p ^ v.2
def coordinate_order (p : ℕ) {n : ℕ} (i : Fin n) (v : V n) : ℕ := if v.1 = i then p ^ v.2 else 0
def coordinate_exponent_2 (p : ℕ) {n : ℕ} (i : Fin n) (v : V n) : ℕ := if v.1 = i ∧ v.2 ≠ 0 then p ^ v.2 else 0
def wei_121 {n : ℕ} (i : Fin n) (v : V n) : ℕ := if v = (i, 0) then 1 else 0
def vector_weight (p : ℕ) {n : ℕ} (v : V n) : ℕ := (v.2 + 1) * p ^ v.2
def prime_order (p : ℕ) {n : ℕ} (v : V n) : ℕ := if v.2 = 0 then 1 else v.2 * p ^ v.2
def polynomial_vector_degree {n : ℕ} (v : V n) : ℕ := v.2 * n + v.1

section Witt
variable (p : ℕ) [Fact p.Prime] {n : ℕ}

def witt_coefficient_condition {p : ℕ} {S : Type*} [CommRing S] (Φ : Mri_100 S) (γ : ℤ) (m : ℕ) (a : WittVector p S) : Prop :=
  ∀ j ≤ m, a.coeff j ∈ Φ.F (γ * (p : ℤ) ^ j)

def wit_102 {p : ℕ} {S : Type*} [CommRing S] (Φ : Mri_100 S) (γ : ℤ) (m : ℕ) (a : WittVector p S) : Prop :=
  ∀ j ≤ m, a.coeff j ∈ Φ.F ((γ + j) * (p : ℤ) ^ j)

def exists_universal_support_polynomial (R : Type*) [CommRing R] (i : Fin n) : WittVector p (MvPolynomial (V n) R) :=
  WittVector.mk p fun j => X (i, j)

def ev {p : ℕ} (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (z : Fin n → WittVector p S) : MvPolynomial (V n) k →ₐ[k] S :=
  aeval fun v => (z v.1).coeff v.2

def algebraic_relation_of_cofinite_specializations (k : Type*) [CommRing k] (S : Type*) [CommRing S] [Algebra k S] :
    WittVector p k →+* WittVector p S := WittVector.map (algebraMap k S)

def arithmeticAction_1 {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (B : Matrix (Fin n) (Fin n) (WittVector p k)) (z : Fin n → WittVector p S) :
    Fin n → WittVector p S := (B.map (algebraic_relation_of_cofinite_specializations p k S)).mulVec z

def map_one_intertwine_iff {S : Type*} [CommRing S] (y : ℕ → S) : WittVector p S :=
  WittVector.mk p fun j => if j = 0 then 1 else y j

def exists_chart_for_parameter_fiber {S : Type*} [CommRing S] (e : Fin n → ℕ) (i0 : Fin n) (y : V n → S) (i : Fin n) :
    WittVector p S :=
  WittVector.teichmuller p (y (i, 0)) * map_one_intertwine_iff p (fun j => y (i0, j)) ^ e i *
    (if i = i0 then 1 else map_one_intertwine_iff p fun j => y (i, j))

def trans {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] (z : Fin n → WittVector p k) :
    MvPolynomial (V n) k →ₐ[k] MvPolynomial (V n) k :=
  ev k fun i => algebraic_relation_of_cofinite_specializations p k _ (z i) + exists_universal_support_polynomial p k i

def shift (k : Type*) [CommRing k] (i : Fin n) :
    MvPolynomial (V n) k →ₐ[k] (MvPolynomial (V n) k)[X] :=
  ev k fun i' => WittVector.map Polynomial.C (exists_universal_support_polynomial p k i') +
    if i' = i then WittVector.teichmuller p Polynomial.X else 0

structure WittAuxiliaryPolynomial {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] {β : Type*}
    (B' : β → Matrix (Fin n) (Fin n) (WittVector p k)) (m μ₁ μ₂ T : ℕ)
    (P : MvPolynomial (V n) k) : Prop where
  ne : P ≠ 0
  supp : P ∈ supported k {v : V n | v.2 ≤ m}
  deg : weighted_polynomial_relation_1 (vector_weight_1 p) (n * μ₂) P
  up : ∀ b i, weighted_polynomial_relation_1 (coordinate_order p i) μ₂ (ev k (arithmeticAction_1 (B' b) (exists_universal_support_polynomial p k)) P)
  lo : ∀ b e i0 i, le_support_weight (wei_121 i) μ₁
    (ev k (arithmeticAction_1 (B' b) (exists_chart_for_parameter_fiber p e i0 (X : V n → MvPolynomial (V n) k))) P)
  pole : ∀ b e i0, weighted_polynomial_relation_1 (coordinate_exponent_2 p i0) (μ₂ + 2 * T * ∑ i, e i)
    (ev k (arithmeticAction_1 (B' b) (exists_chart_for_parameter_fiber p e i0 (X : V n → MvPolynomial (V n) k))) P)
end Witt

section Abstract
variable {σ α k : Type*} [CommRing k]

def IndicatorDecomposition (rk : σ → ℕ) (τ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k) : Prop :=
  ∀ v, τ (X v) - X v ∈ supported k {u | rk u < rk v}

structure MatrixNormScaling (w rk : σ → ℕ) (T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]) : Prop where
  weight_pos_1 : ∀ v, 0 < w v
  index_eq_of_minor_eq : Function.Injective rk
  zero : ∀ i P, (T i P).coeff 0 = P
  hom : ∀ i v a, ∀ c ∈ ((T i (X v)).coeff a).support, Finsupp.weight w c + a = w v
  supp : ∀ i v a, (T i (X v)).coeff a ∈ supported k {u | rk u ≤ rk v}
  ker : ∀ F, Irreducible F → ∃ i, (T i F).coeff 1 ≠ 0

def Pai_100 (T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X])
    (τ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k) : Prop :=
  ∀ i P a, τ ((T i P).coeff a) = (T i (τ P)).coeff a
end Abstract

section Count
abbrev Mat_100 (n m : ℕ) := Fin n × Fin (m + 1) → ℕ

def Mat_100.wt {n m : ℕ} (w : V n → ℕ) (a : Mat_100 n m) : ℕ := ∑ v, a v * w (v.1, v.2.val)

open Classical in
def paired_integrals_eq_diagonal {n m : ℕ} (x : ℝ≥0∞) (w : V n → ℕ) (A : Mat_100 n m → Prop) : ℝ≥0∞ :=
  ∑' a : Mat_100 n m, if A a then x ^ a.wt w else 0
end Count

end MultivariatePolynomial_2

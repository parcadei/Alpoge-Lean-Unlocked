import P.ProjectivePointFieldCondition_M65388

noncomputable section
namespace w_arith.witt_homogeneous_certificate
open NumberField Height MvPolynomial Module

section
variable {F : Type} [Field F]

open Classical in
def affine_ratio_height [NumberField F] {ι B : Type} (β : ι → B) (Λ : Set ι) (x : ι → F) : ℝ :=
  ∑ᶠ w : FinitePlace F, if ∃ l ∈ Λ, ∃ l', β l' = β l ∧ w (x l) < w (x l') then
    Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0

def coeffHeight_1 [NumberField F] {ι τ : Type} (f : ι → MvPolynomial τ F) : ℝ :=
  logHeight fun p : Σ i, (f i).support => (f p.1).coeff p.2

def HomogeneousOppositeMap {ι τ L : Type} [Fintype τ] [Field L] [Algebra F L] (ρ : ι → MvPolynomial τ F)
    (x y : τ → L) : Prop :=
  ∀ i, ∑ l, y l * aeval x (pderiv l (ρ i)) = 0

open Classical in
structure CosetPolynomialFamily (F : Type) [Field F] {τ : Type} (Λ : Set τ) where
  m : ℕ
  W : ℕ
  k : ℕ
  N : ℕ
  σ : Fin N × τ → MvPolynomial (τ ⊕ τ) F
  pos : 0 < m
  homogeneous : ∀ p, (σ p).IsWeightedHomogeneous
    (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun l => (if l ∈ Λ then 0 else 1, 1)) (W, m)

open Classical in
def CosetPolynomialFamily.value_1 {τ L : Type} {Λ : Set τ} (s : CosetPolynomialFamily F Λ) [Field L] [Algebra F L]
    (a : Fin s.N) (b : τ)
    (x y : τ → L) : L := aeval (Sum.elim x fun l => if l ∈ Λ then y l / x l else y l) (s.σ (a, b))

structure CosetPolynomialFamily.HomogeneousGluingLaw {ι τ : Type} [Fintype τ] {Λ : Set τ} (s : CosetPolynomialFamily F Λ)
    (ρ : ι → MvPolynomial τ F) (z : τ → F) : Prop where
  glue : ∀ y, HomogeneousOppositeMap ρ z y → ∀ a b c, z c ^ (s.W + s.k) * s.value_1 a b z y =
      z b ^ (s.W + s.k) * s.value_1 a c z y
  split_coordinate_poly : ∀ y, HomogeneousOppositeMap ρ z y → ∀ a b (t : F), s.value_1 a b z (y + t • z) = s.value_1 a b z y
  free : ∀ y : τ → AlgebraicClosure F, HomogeneousOppositeMap ρ (algebraMap F _ ∘ z) y →
    (∀ a b, s.value_1 a b (algebraMap F _ ∘ z) y = 0) → ∃ t : AlgebraicClosure F, y =
        t • (algebraMap F _ ∘ z)

def ternary_polynomial_condition_1 (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) : Prop :=
  ∀ P : Fin 3 → AlgebraicClosure F, P ≠ 0 → aeval P G = 0 → ∃ c, aeval P (pderiv c G) ≠ 0 ∧
      (c ∈ Λ → P c ≠ 0)
end

def evaluation_bound_condition (evaluation_at_injective_places : Prop) (𝒟 : Set ℕ) (A : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (ι τ F : Type) [Fintype ι] [Fintype τ] [Field F] [NumberField F] (Λ : Set τ)
      (ρ : ι → MvPolynomial τ F)
    (s : CosetPolynomialFamily F Λ) (z : τ → F), finrank ℚ F ∈ 𝒟 → evaluation_at_injective_places ∨ Λ = ∅ → Fintype.card ι ≤ n →
        Fintype.card τ ≤ n →
    (∀ i, ∃ δ ≤ n, (ρ i).IsHomogeneous δ) → s.m ≤ n → s.W ≤ n → s.k ≤ n →
    (∀ l ∈ Λ, z l ≠ 0) → (∀ i, eval z (ρ i) = 0) → s.HomogeneousGluingLaw ρ z →
      (s.k / s.m - 1 / (n + 1) : ℝ) * logHeight z ≤ affine_ratio_height (fun _ => ()) Λ z +
        A n * (coeffHeight_1 ρ + coeffHeight_1 s.σ + finrank ℚ F) +
        B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

def effective_evaluation_condition (evaluation_at_injective_places : Prop) (𝒟 : Set ℕ) (A : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n N : ℕ) (F : Type) [Field F] [NumberField F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F)
      (z : Fin 3 → F),
    finrank ℚ F ∈ 𝒟 → evaluation_at_injective_places ∨ Λ = ∅ → N ≤ n → G.IsHomogeneous N → ternary_polynomial_condition_1 Λ G →
        (∀ l ∈ Λ, z l ≠ 0) → eval z G = 0 →
      (N - 3 + Λ.card - 1 / (n + 1) : ℝ) * logHeight z ≤
          affine_ratio_height (fun _ => ()) (Λ : Set (Fin 3)) z +
        A n * (coeffHeight_1 (fun _ : Unit => G) + finrank ℚ F) +
        B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

end w_arith.witt_homogeneous_certificate

end

namespace w_arith.witt_homogeneous_certificate

def scaled_span_pow_mul_mem (e : ℕ → ℕ) (n : ℕ) : ℕ := n + (e n + 1) ^ (e n + 1)
def local_coordinate_height (e : ℕ → ℕ) (n j : ℕ) : ℕ := (scaled_span_pow_mul_mem e)^[j] n
def degree_bound_of_unary_and_binary_functions (e : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (n d : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup fun j => B (local_coordinate_height e n j) d
def fiber_polynomial_size_bound (n : ℕ) : ℕ := (n + 2) ^ (2 * (n + 2) ^ 2)
def unary_polynomial_degree_bound_1 (n : ℕ) : ℕ := (n + 3) * (n + 4) ^ (n + 3) + n + 4
def number_field_degree_bound (q m : ℕ) : ℕ := q * m ^ 2 ^ q + 1
def polynomial_degree_bound_13 (q m : ℕ) : ℕ := (number_field_degree_bound q m + 1) ^ (2 * q)
def finsum_over_fiber_eq_base_add_ite (e : ℕ → ℕ) (n : ℕ) : ℕ :=
  (n + 1) * fiber_polynomial_size_bound (local_coordinate_height e (unary_polynomial_degree_bound_1 n) (unary_polynomial_degree_bound_1 n)) + unary_polynomial_degree_bound_1 n + 1 + 8 *
      (n + 1) ^ 3 +
    polynomial_degree_bound_13 3 (n + 2) * (n + 1)
def lift (e : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (n d : ℕ) : ℕ := degree_bound_of_unary_and_binary_functions e B (unary_polynomial_degree_bound_1 n) d

end w_arith.witt_homogeneous_certificate

noncomputable section
namespace w_arith.witt_homogeneous_certificate
open NumberField Height MvPolynomial Module NumberFieldPolynomials_2

open Classical in
def jacobian_minor {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] (Λ : Set ι) (x : ι → F)
    (v : σ → ι → F)
    (I J : σ → ι) : F := (Matrix.of fun s t => v s (I t)).det * ∏ t,
        if I t ∈ Λ then x (J t) / x (I t) else 1

def uniform_place_evaluation_bound (evaluation_at_injective_places : Prop) (𝒟 : Set ℕ) (e : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (σ ν L : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype L]
      [DecidableEq L]
    (β : σ ⊕ ν → L) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (Λ : Set (σ ⊕ ν)), evaluation_at_injective_places ∨ Λ = ∅ →
        Fintype.card (σ ⊕ ν) ≤ n →
    (∀ i, projective_point_field_condition β n (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), finrank ℚ F ∈ 𝒟 →
      (∀ l ∈ Λ, x l ≠ 0) → (∀ i, aeval x (ρ i) = 0) →
      (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 →
      (∀ s t, v s (.inl t) = if s = t then 1 else 0) →
          (∀ s i, ∑ l, v s l * aeval x (pderiv l (ρ i)) = 0) →
      (∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ projective_point_field_condition (β ∘ .inl) (e n) H ∧ aeval (x ∘ .inl) H = 0) ∨
        logHeight (fun p : {p : (σ → σ ⊕ ν) × (σ → σ ⊕ ν) // β ∘ p.1 = β ∘ .inl ∧ β ∘ p.2 =
            β ∘ .inl} =>
          jacobian_minor Λ x v p.1.1 p.1.2) ≤
          ∑ s, fib_104 β x (β (.inl s)) + (1 / (n + 1) : ℝ) * ∑ b,
              fib_104 β x b + affine_ratio_height β Λ x +
            B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

section State
variable {τ F : Type} [Fintype τ] [DecidableEq τ] [Field F]

end State

end w_arith.witt_homogeneous_certificate

end

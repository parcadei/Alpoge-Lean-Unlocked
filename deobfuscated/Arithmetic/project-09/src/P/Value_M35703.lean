import P.ValuationIntegralityCriterion_M78463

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

def HomogeneousOppositeMap {ι τ L : Type} [Fintype τ] [Field L] [Algebra F L] (ρ : ι → MvPolynomial τ F) (x y : τ → L) : Prop :=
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
def CosetPolynomialFamily.value_1 {τ L : Type} {Λ : Set τ} (s : CosetPolynomialFamily F Λ) [Field L] [Algebra F L] (a : Fin s.N) (b : τ)
    (x y : τ → L) : L := aeval (Sum.elim x fun l => if l ∈ Λ then y l / x l else y l) (s.σ (a, b))

structure CosetPolynomialFamily.HomogeneousGluingLaw {ι τ : Type} [Fintype τ] {Λ : Set τ} (s : CosetPolynomialFamily F Λ)
    (ρ : ι → MvPolynomial τ F) (z : τ → F) : Prop where
  glue : ∀ y, HomogeneousOppositeMap ρ z y → ∀ a b c, z c ^ (s.W + s.k) * s.value_1 a b z y = z b ^ (s.W + s.k) * s.value_1 a c z y
  split_coordinate_poly : ∀ y, HomogeneousOppositeMap ρ z y → ∀ a b (t : F), s.value_1 a b z (y + t • z) = s.value_1 a b z y
  free : ∀ y : τ → AlgebraicClosure F, HomogeneousOppositeMap ρ (algebraMap F _ ∘ z) y →
    (∀ a b, s.value_1 a b (algebraMap F _ ∘ z) y = 0) → ∃ t : AlgebraicClosure F, y = t • (algebraMap F _ ∘ z)

def ternary_polynomial_condition_1 (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) : Prop :=
  ∀ P : Fin 3 → AlgebraicClosure F, P ≠ 0 → aeval P G = 0 → ∃ c, aeval P (pderiv c G) ≠ 0 ∧ (c ∈ Λ → P c ≠ 0)
end

def evaluation_bound_condition (evaluation_at_injective_places : Prop) (𝒟 : Set ℕ) (A : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (ι τ F : Type) [Fintype ι] [Fintype τ] [Field F] [NumberField F] (Λ : Set τ) (ρ : ι → MvPolynomial τ F)
    (s : CosetPolynomialFamily F Λ) (z : τ → F), finrank ℚ F ∈ 𝒟 → evaluation_at_injective_places ∨ Λ = ∅ → Fintype.card ι ≤ n → Fintype.card τ ≤ n →
    (∀ i, ∃ δ ≤ n, (ρ i).IsHomogeneous δ) → s.m ≤ n → s.W ≤ n → s.k ≤ n →
    (∀ l ∈ Λ, z l ≠ 0) → (∀ i, eval z (ρ i) = 0) → s.HomogeneousGluingLaw ρ z →
      (s.k / s.m - 1 / (n + 1) : ℝ) * logHeight z ≤ affine_ratio_height (fun _ => ()) Λ z +
        A n * (coeffHeight_1 ρ + coeffHeight_1 s.σ + finrank ℚ F) +
        B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

def effective_evaluation_condition (evaluation_at_injective_places : Prop) (𝒟 : Set ℕ) (A : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n N : ℕ) (F : Type) [Field F] [NumberField F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) (z : Fin 3 → F),
    finrank ℚ F ∈ 𝒟 → evaluation_at_injective_places ∨ Λ = ∅ → N ≤ n → G.IsHomogeneous N → ternary_polynomial_condition_1 Λ G → (∀ l ∈ Λ, z l ≠ 0) → eval z G = 0 →
      (N - 3 + Λ.card - 1 / (n + 1) : ℝ) * logHeight z ≤ affine_ratio_height (fun _ => ()) (Λ : Set (Fin 3)) z +
        A n * (coeffHeight_1 (fun _ : Unit => G) + finrank ℚ F) +
        B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

def Uniform_1 : Prop := ∃ A C, evaluation_bound_condition True Set.univ A C C ∧ effective_evaluation_condition True Set.univ A C C

def weighted_order_bound : Prop := ∀ d, ∃ A C, evaluation_bound_condition True {d} A (fun _ _ => 1) C ∧ effective_evaluation_condition True {d} A (fun _ _ => 1) C

def residue_model_polynomial_vector_condition : Prop := ∃ A C, Computable A ∧ Computable₂ C ∧
  evaluation_bound_condition False Set.univ A C C ∧ effective_evaluation_condition False Set.univ A C C

def AllDegreesForm_1 : Prop := ∃ (A B : ℕ → ℕ) (C : ℕ → ℕ → ℕ),
  evaluation_bound_condition True Set.univ A (fun n _ => B n) C ∧ effective_evaluation_condition True Set.univ A (fun n _ => B n) C

end w_arith.witt_homogeneous_certificate

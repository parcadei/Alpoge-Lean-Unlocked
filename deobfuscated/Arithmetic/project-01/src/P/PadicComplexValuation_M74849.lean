import Mathlib

namespace EffectiveMordell_1

open NumberField Height MvPolynomial IsDedekindDomain IntermediateField Module
open scoped WithZero

abbrev Alg_100 := AlgebraicClosure ℚ

section
variable (F : Type) [Field F] [Algebra Alg_100 F]

def PadicComplexValuation := {v : Valuation F ℤᵐ⁰ // Function.Surjective v ∧ ∀ a : Alg_100, a ≠ 0 → v (algebraMap Alg_100 F a) = 1}

def Genus_1 (g : ℕ) : Prop := ∃ N : ℤ, ∀ D : PadicComplexValuation F →₀ ℤ, N ≤ D.degree →
  (finrank Alg_100 (Submodule.span Alg_100 {f : F | ∀ v, v.1 f ≤ WithZero.exp (D v)}) : ℤ) + g = D.degree + 1

end

def HasLargeHeight_1 (G : MvPolynomial (Fin 2) Alg_100) : Prop :=
  Irreducible G ∧ (∀ u v : RatFunc Alg_100, aeval ![u, v] G = 0 → ∃ a b, u = RatFunc.C a ∧ v = RatFunc.C b) ∧
    ∃ (F : Type) (_ : Field F) (_ : Algebra Alg_100 F) (x y : F) (g : ℕ),
      Transcendental Alg_100 x ∧ Alg_100⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ g ∧ Genus_1 F g

noncomputable def exists_integral_matrix_of_real_roots {R : Type} [CommRing R] (l : List (List R)) : MvPolynomial (Fin 2) R :=
  ∑ j ∈ Finset.range l.length, ∑ i ∈ Finset.range (l.getD j []).length,
    C ((l.getD j []).getD i 0) * X 0 ^ i * X 1 ^ j

def EtaleSolution (n c : ℕ) : Prop := ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → a.Coprime b →
  (a + b) ^ n ≤ c * (∏ p ∈ (a * b * (a + b)).primeFactors, p) ^ (n + 1)

noncomputable def inv_product_pos_and_le_inv_mul_pow {K : Type} [Field K] [NumberField K] (x : K) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : v.valuation K x ≠ 1 ∨ v.valuation K (x - 1) ≠ 1),
    Real.log (Ideal.absNorm v.asIdeal)

def PolynomialTraceRealization (K : Type) [Field K] [NumberField K] (n c : ℕ) : Prop :=
  ∀ x : K, x ≠ 0 → x ≠ 1 → logHeight₁ x ≤ (1 + 1 / n) * inv_product_pos_and_le_inv_mul_pow x + c

def projective_point_field_condition (n : ℕ) (K : Type) [Field K] [NumberField K] : Prop := finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n

def Num_100 [Primcodable Alg_100] : Prop := (Computable₂ fun a b : Alg_100 => a + b) ∧ Computable₂ fun a b : Alg_100 => a * b

def effective_mordell_condition : Prop :=
  ∃ (E : List (List ℤ) →. ℕ) (B : ℕ → ℕ), Partrec E ∧ Computable B ∧
    ∀ g, HasLargeHeight_1 (map (Int.castRingHom Alg_100) (exists_integral_matrix_of_real_roots g)) → ∃ n ∈ E g, 0 < n ∧ ∀ c, EtaleSolution n c →
      ∀ x y : ℚ, aeval ![x, y] (exists_integral_matrix_of_real_roots g) = 0 → mulHeight₁ x ≤ B (n + c) ∧ mulHeight₁ y ≤ B (n + c)

def LogBoundInduction : Prop :=
  ∀ [Primcodable Alg_100], Num_100 → ∃ (E : List (List Alg_100) →. ℕ) (B : ℕ → ℕ), Partrec E ∧ Computable B ∧
    ∀ l, HasLargeHeight_1 (exists_integral_matrix_of_real_roots l) → ∃ e ∈ E l, ∀ (n c : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* Alg_100),
      e ≤ n → projective_point_field_condition n K → PolynomialTraceRealization K (2 * n + 1) c →
        ∀ x y : K, eval ![i x, i y] (exists_integral_matrix_of_real_roots l) = 0 → mulHeight₁ x ≤ B (n + c) ∧ mulHeight₁ y ≤ B (n + c)

def effective_mordell_height_bound : Prop := ∃ C : ℕ → ℕ, Computable C ∧ ∀ n, 0 < n → EtaleSolution n (C n)

def ExplicitBounds_1 : Prop := ∃ C : ℕ → ℕ, Computable C ∧
  ∀ (n : ℕ) (K : Type) [Field K] [NumberField K], projective_point_field_condition n K → PolynomialTraceRealization K n (C n)

def effective_mordell_uniformity : Prop :=
  ∃ A : List (List ℤ) →. List (ℤ × ℤ × ℤ), Partrec A ∧ ∀ g, HasLargeHeight_1 (map (Int.castRingHom Alg_100) (exists_integral_matrix_of_real_roots g)) →
    ∃ out ∈ A g, ∀ x y : ℚ, aeval ![x, y] (exists_integral_matrix_of_real_roots g) = 0 ↔
      ∃ P ∈ out, P.2.2 ≠ 0 ∧ x = P.1 / P.2.2 ∧ y = P.2.1 / P.2.2

def is_valid_search_procedure : Prop :=
  ∀ [Primcodable Alg_100], Num_100 → ∃ A : Alg_100 × List (List Alg_100) →. List (Alg_100 × Alg_100), Partrec A ∧
    ∀ α l, HasLargeHeight_1 (exists_integral_matrix_of_real_roots l) → ∃ out ∈ A (α, l), ∀ x y,
      (x, y) ∈ out ↔ x ∈ ℚ⟮α⟯ ∧ y ∈ ℚ⟮α⟯ ∧ eval ![x, y] (exists_integral_matrix_of_real_roots l) = 0

def integer_ring_condition : Prop :=
  (∃ _ : Primcodable Alg_100, Num_100) ∧ effective_mordell_condition ∧ LogBoundInduction ∧ (effective_mordell_height_bound → effective_mordell_uniformity) ∧ (ExplicitBounds_1 → is_valid_search_procedure)

end EffectiveMordell_1

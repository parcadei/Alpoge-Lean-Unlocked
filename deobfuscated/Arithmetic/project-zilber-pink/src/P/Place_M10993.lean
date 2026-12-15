import P.EtaleSolution_M71087

noncomputable section
namespace w_arith.PlaneModel_1
open NumberField MvPolynomial IntermediateField Module
open scoped WithZero

abbrev Alg_100 := AlgebraicClosure ℚ

section
variable (Ω : Type) [Field Ω] [Algebra Alg_100 Ω]

def Place_1 := {v : Valuation Ω ℤᵐ⁰ // Function.Surjective v ∧ ∀ a : Alg_100, a ≠ 0 → v (algebraMap Alg_100 Ω a) = 1}

def Genus_1 (g : ℕ) : Prop := ∃ N : ℤ, ∀ D : Place_1 Ω →₀ ℤ, N ≤ D.degree →
  (finrank Alg_100 (Submodule.span Alg_100 {f : Ω | ∀ v, v.1 f ≤ WithZero.exp (D v)}) : ℤ) + g = D.degree + 1
end

def HasLargeHeight_1 (G : MvPolynomial (Fin 2) Alg_100) : Prop :=
  Irreducible G ∧ ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra Alg_100 Ω) (x y : Ω) (g : ℕ),
    Transcendental Alg_100 x ∧ Alg_100⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ g ∧ Genus_1 Ω g

def ExplicitConstantsForm_1 : Prop := ∀ (d δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* Alg_100) (G : MvPolynomial (Fin 2) K)
  (H : ℝ), finrank ℚ K = d → G.totalDegree ≤ δ → HasLargeHeight_1 (map i G) → (∀ m, AbcStatement_1.ht (G.coeff m) ≤ H) →
    ∀ P : Fin 2 → K, eval P G = 0 → ∀ j, AbcStatement_1.ht (P j) ≤
      (15 * δ * d : ℝ) ^ (2 * 10 ^ 14 * d ^ 3) * (H + Real.log |(discr K : ℝ)| + 1) + (15 * δ * d : ℝ) ^ (2 * 10 ^ 39 * d ^ 3)

end w_arith.PlaneModel_1

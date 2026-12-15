import P.Place_M10993
import P.Sized_M61616

noncomputable section
namespace w_arith.IntegralPoints_1
open NumberField MvPolynomial IntermediateField Module PlaneModel_1 IsDedekindDomain

def Type_sym (G : MvPolynomial (Fin 2) Alg_100) (g n : ℕ) : Prop :=
  Irreducible G ∧ ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra Alg_100 Ω) (x y : Ω),
    Transcendental Alg_100 x ∧ Alg_100⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ Genus_1 Ω g ∧
      {v : Place_1 Ω | 1 < v.1 x ∨ 1 < v.1 y}.encard = n

def Siegel_1 : Prop := ∀ (d δ g n : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* Alg_100) (G : MvPolynomial (Fin 2) K)
  (H : ℝ) (S : Finset (HeightOneSpectrum (𝓞 K))), finrank ℚ K = d → G.totalDegree ≤ δ → Type_sym (map i G) g n →
    2 < 2 * g + n → (∀ m, AbcStatement_1.ht (G.coeff m) ≤ H) → ∀ P : Fin 2 → K, eval P G = 0 →
    (∀ v ∉ S, ∀ j, v.valuation K (P j) ≤ 1) → ∀ j,
      AbcStatement_1.ht (P j) ≤ (15 * δ * d : ℝ) ^ (2 * 10 ^ 9 * d) *
          (1 + H + Real.log |(discr K : ℝ)| + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) +
        (15 * δ * d : ℝ) ^ (4 * 10 ^ 16 * d)

def effective_mordell_statement : Prop := ∀ (δ H g n : ℕ) (f : MvPolynomial (Fin 2) ℤ), Sized_1 f δ H →
  Type_sym (map (Int.castRingHom Alg_100) f) g n → 0 < g → ∀ z : Fin 2 → ℤ, eval z f = 0 → ∀ j, |z j| ≤ 2 ^ inp_100 δ H

end w_arith.IntegralPoints_1

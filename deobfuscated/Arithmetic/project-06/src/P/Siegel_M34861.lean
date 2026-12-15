import P.Siegel_M99756

noncomputable section
namespace w_arith.IntegralPoints_1.AllDegrees_1
open NumberField MvPolynomial Module PlaneModel_1 IsDedekindDomain

def fieldTerm_1 (K : Type) [Field K] [NumberField K] : ℝ :=
  Real.log |(discr K : ℝ)| / finrank ℚ K + (1 + Real.log (finrank ℚ K)) ^ 2 ^ 55

def Mordell_1 : Prop := ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* Alg_100) (G : MvPolynomial (Fin 2) K) (H : ℝ),
  G.totalDegree ≤ δ → HasLargeHeight_1 (map i G) → (∀ m, AbcStatement_1.ht (G.coeff m) ≤ H) → ∀ P : Fin 2 → K, eval P G = 0 → ∀ j,
    AbcStatement_1.ht (P j) ≤ (δ : ℝ) ^ 2 ^ 420 * (H + fieldTerm_1 K)

def Siegel_1 : Prop := ∀ (δ g n : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* Alg_100) (G : MvPolynomial (Fin 2) K)
  (H : ℝ) (S : Finset (HeightOneSpectrum (𝓞 K))), G.totalDegree ≤ δ → Type_sym (map i G) g n → 2 < 2 * g + n →
    (∀ m, AbcStatement_1.ht (G.coeff m) ≤ H) → ∀ P : Fin 2 → K, eval P G = 0 → (∀ v ∉ S, ∀ j, v.valuation K (P j) ≤ 1) → ∀ j,
      AbcStatement_1.ht (P j) ≤ (δ : ℝ) ^ 2 ^ 420 *
        (H + (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ K + fieldTerm_1 K)

end w_arith.IntegralPoints_1.AllDegrees_1

import P.ExistsMonicDivisionDegreeBound_M40876
import P.Place_M10993

noncomputable section
namespace w_arith.PowerBound
open NumberField Polynomial D

def weighted_submodule_criterion : Prop := ∀ a N d : ℕ, sharp_mordell_bound_1 a N d ((15 * a * N * d : ℝ) ^ (7 * 10 ^ 15 * d))

def Superelliptic_1 : Prop := ∀ N m d : ℕ, SuperellipticCondition_1 N m →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ f : F[X], Squarefree f → f.natDegree = m → ∀ s t : F, s ^ N = f.eval t →
      AbcStatement_1.ht t ≤ (15 * (m + 1) * d : ℝ) ^ (10 ^ 16 * d) * (1 + hU_1 f + Real.log |(discr F : ℝ)|)

def SmoothPlane_1 : Prop := ∀ N d : ℕ, 4 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ G : MvPolynomial (Fin 3) F, Smooth_1 N G → ∀ P : Fin 3 → F, MvPolynomial.eval P G = 0 → ∀ i j, P i ≠ 0 →
      AbcStatement_1.ht (P j / P i) ≤ (15 * N * d : ℝ) ^ (10 ^ 16 * d) * (1 + hP_1 G + Real.log |(discr F : ℝ)|)

def GaloisEquivariantPlaneData : Prop := ∀ (d δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* PlaneModel_1.Alg_100)
  (G : MvPolynomial (Fin 2) K) (H : ℝ), Module.finrank ℚ K = d → G.totalDegree ≤ δ →
    PlaneModel_1.HasLargeHeight_1 (MvPolynomial.map i G) → (∀ m, AbcStatement_1.ht (G.coeff m) ≤ H) →
    ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j,
      AbcStatement_1.ht (P j) ≤ (15 * δ * d : ℝ) ^ (10 ^ 17 * d) * (1 + H + Real.log |(discr K : ℝ)|)

end w_arith.PowerBound

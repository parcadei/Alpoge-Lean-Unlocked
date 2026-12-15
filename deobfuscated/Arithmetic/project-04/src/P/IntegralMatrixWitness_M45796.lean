import Mathlib
import P.WittCoordinateLift_M28223
import P.ValuationPowDegreeLeOfTotalDegreeLe_M62824

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.Core

open NumberField IsDedekindDomain MvPolynomial

noncomputable section

variable {F : Type*} [Field F] [NumberField F]

abbrev finite_place_absolute_value (w : HeightOneSpectrum (𝓞 F)) (x : F) : ℝ := NumberField.HeightOneSpectrum.adicAbv F w x

def paired_coordinate_vector (y q : Fin 5 → F) : Fin 11 → F :=
  ![1, y 0, y 1, y 2, y 3, y 4, q 0, q 1, q 2, q 3, q 4]

def local_taylor_congruence (w : HeightOneSpectrum (𝓞 F)) (y q : Fin 5 → F) (T : ℕ) : Prop :=
  (∀ i, w.valuation F (y i) ≤ 1) ∧ (∀ i, w.valuation F (q i) ≤ 1) ∧
    finite_place_absolute_value w (q 0 - y 0) < 1 ∧
    ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)),
      finite_place_absolute_value w ((T.factorial : F) * (q i - ∑ j ∈ Finset.range T,
          aeval y ((D ℤ)^[j] (X i)) * (q 0 - y 0) ^ j / (j.factorial : F))) ≤
        finite_place_absolute_value w (q 0 - y 0) ^ T

def IntegralMatrixWitness (y : Fin 5 → F) (M : ℕ) : Prop :=
  ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧ G.totalDegree ≤ M ∧
    ∀ j : ℕ, aeval y ((D ℚ)^[j] (aeval (![X 0, X i] : Fin 2 → analytic_parameter_space_1 ℚ) G)) = 0

def valuation_intertwining_error_le (K : ℕ) : ℕ := K ^ (50000 ^ 11)

def Core : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F), Num_100 y → Num_100 q → q 0 - y 0 ≠ 0 →
    ∀ K : ℕ, 1024 ≤ K →
      affineHeight_1 (y 0) ≤ (valuation_intertwining_error_le K : ℝ) ∨ IntegralMatrixWitness y (valuation_intertwining_error_le K) ∨
        ∀ S : Finset (HeightOneSpectrum (𝓞 F)), (∀ w ∈ S, ∀ T ≤ valuation_intertwining_error_le K, local_taylor_congruence w y q T) →
          ∑ w ∈ S, Real.log (finite_place_absolute_value w (q 0 - y 0))⁻¹ / (Module.finrank ℚ F : ℝ) ≤
            Height.logHeight (paired_coordinate_vector y q) / (Module.finrank ℚ F : ℝ) / (K : ℝ) + (valuation_intertwining_error_le K : ℝ)

end

end residue_matrix_condition_6.Core

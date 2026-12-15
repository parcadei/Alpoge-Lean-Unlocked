import P.PlaceHeightPowMul_M46618
import P.IntermediateFieldPolynomialConditionHo_M17668
import P.WeightedNormMulLe_M19410
import P.EvalWeightedHomogeneousScale_M80816
import P.IndependentTriple_M51990

noncomputable section
namespace w_arith.IndependentTriple
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module AbcStatement_1 V
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

structure AnalyticLocalSection (E F : Type) [Field E] [Field F] [Algebra E F] (d : ℕ) {φ ζ : Type}
    (z : φ → ζ → F) where
  θ : F
  ε : φ → F
  g : Fin d → E
  a : φ × Option ζ → Fin d → E
  root : θ ^ d + ∑ j, g j • θ ^ (j : ℕ) = 0
  local_ratio_and_ne_zero : IntermediateField.adjoin E {θ} = ⊤
  exists_derivation_test_family : ∀ f o, o.elim 1 (z f) * ε f = ∑ j, a (f, o) j • θ ^ (j : ℕ)

namespace AnalyticLocalSection
variable {E F : Type} [Field E] [Field F] [Algebra E F] {d : ℕ} {φ ζ : Type} [Fintype φ]
  {z : φ → ζ → F}
  (κ : AnalyticLocalSection E F d z)
def weighted_norm_mul_le (β : φ → F) (N : ℕ) : F := ∑ f, κ.ε f ^ N / β f
def abelian_height_galois_bound : F := d * κ.θ ^ (d - 1) + ∑ j, κ.g j • ((j : ℕ) * κ.θ ^ ((j : ℕ) - 1))
def local_exponent_sum_sub_correction (β : φ → F) (N M : ℕ) : E := (Algebra.norm E
    (κ.weighted_norm_mul_le β N) * Algebra.norm E κ.abelian_height_galois_bound ^ M)⁻¹
end AnalyticLocalSection

def embedding_approximation : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F = d →
  (∀ (x : 𝓞 F) (m : ℕ), m ≠ 0 → ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
    ht (y : F) ≤ Real.log m + C * (1 + Real.log |(discr F : ℝ)|)) ∧
  ∀ (x : (F →+* ℂ) → ℂ) (L : ℝ), 0 ≤ L →
      (∀ τ, x (ComplexEmbedding.conjugate τ) = star (x τ) ∧ ‖x τ‖ ≤ 1) →
    ∃ y : F, (∀ τ : F →+* ℂ, ‖τ y - x τ‖ ≤ Real.exp (-L)) ∧ ht y ≤
        L + C * (1 + Real.log |(discr F : ℝ)|)

end w_arith.IndependentTriple

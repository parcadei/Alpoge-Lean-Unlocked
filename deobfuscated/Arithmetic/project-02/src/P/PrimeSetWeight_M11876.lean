module
public import P.EtaleSolution_M71087
public import P.IntegralDifferentialBasis_M87205

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open NumberField IsDedekindDomain IntermediateField Module AbcStatement_1

def bounded_extension_condition_2 (F : Type) [Field F] [NumberField F] (K : Type) [Field K] [Algebra F K] (n : ℕ) (B : ℝ) : Prop :=
  ∃ (z : Fin 2 → K) (G : MvPolynomial (Fin 2) F), adjoin F (Set.range z) = ⊤ ∧ Irreducible G ∧
    MvPolynomial.aeval z G = 0 ∧ G.totalDegree ≤ n ∧ ∑ m ∈ G.support, ht (G.coeff m) ≤ B

def prime_set_weight (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) : ℝ :=
  1 + (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal)) / finrank ℚ F + Real.log |(discr F : ℝ)|

def effective_shafarevich_bound (g d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (K L : Type) [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L] [Algebra (AlgebraicClosure F) L]
      [IsScalarTower F K L] [IsScalarTower F (AlgebraicClosure F) L],
      Algebra.IsPushout F K (AlgebraicClosure F) L → has_bounded_polynomial_representation.V.Mie_100 (AlgebraicClosure F) L →
      has_bounded_polynomial_representation.V.prime_matrix_condition_of_siegel_geometry (AlgebraicClosure F) L = g →
      ∀ S : Finset (HeightOneSpectrum (𝓞 F)), (∀ l ∉ S, prime_field_compatibility K (AlgebraicClosure F) L l) →
        bounded_extension_condition_2 F K (8 * g - 8) (A * prime_set_weight F S)

def effective_shafarevich_condition : Prop := ∀ g d : ℕ, 2 ≤ g → ∃ A : ℝ, effective_shafarevich_bound g d A

end w_arith.scalar_extension_condition_1

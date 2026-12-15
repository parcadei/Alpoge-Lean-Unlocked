import P.Core_M96112
import P.UniformSectionFrameBounds_M00167
import P.ThetaCoordinateProducts_M09064

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K w_arith.AbelianHeights_1 MvPolynomial ArithmeticAnalysis

def residue_function_set (g M : ℕ) : Set (Der_100 g M → ℂ) :=
  {p | ∃ τ, Siegel_1 τ ∧ ∃ c : ℂ, c ≠ 0 ∧ p = c • theta_value_at_level M τ}

def polynomial_size_bound_of_two_parameters (g M : ℕ) : ℕ := (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) + 2 * 12 ^ (4 * (g + 1).factorial * g) +
  M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial) + (g + 2) ^ 2

noncomputable def theta_power_series {K : Type} [CommRing K] {g : ℕ} (M : ℕ) (ζ : K) (b : Der_100 g M) :
    MvPowerSeries (Sym2 (Fin g)) K := fun d =>
  ∑ v ∈ Fintype.piFinset fun _ : Fin g => Finset.Icc (-d.degree : ℤ) d.degree with
    (∀ i, (M : ℤ) ∣ v i - (b.1 i : ℕ)) ∧ ∀ i j, d s(i, j) = (v i + v j).natAbs ^ 2,
      ζ ^ ((∑ i, v i * (b.2 i : ℕ)) % M ^ 2).toNat

def polynomial_reduction_condition_4 : Prop := ∀ g M : ℕ, matrix_dimension_bound_1 g ≤ M → 4 ∣ M → ∀ p : Der_100 g M → ℂ, p ∈ residue_function_set g M ↔
  (∃ χ, relation_map_condition χ ∧ ∀ c, p (χ c) ≠ 0) ∧ ∀ G : MvPolynomial _ ℂ, G.IsHomogeneous (polynomial_size_majorant (polynomial_size_bound_of_two_parameters g M)) →
    (∀ q ∈ residue_function_set g M, eval q G = 0) → eval p G = 0

def polynomial_lifting_condition_6 : Prop := ∀ g M : ℕ, matrix_dimension_bound_1 g ≤ M → 4 ∣ M → ∀ (k : ℕ) (G : MvPolynomial (Der_100 g M) ℂ),
  G.IsHomogeneous k → ((∀ q ∈ residue_function_set g M, eval q G = 0) ↔ ∀ d : _ →₀ ℕ, d.degree ≤ polynomial_size_bound_of_two_parameters g M ^ 3 * k →
    MvPowerSeries.coeff d (aeval (theta_power_series M (ex (2 / M ^ 2))) G) = 0)

def polynomial_family_condition_55 : Prop := ∀ g M : ℕ, matrix_dimension_bound_1 g ≤ M → 4 ∣ M → ∀ (K : Type) [Field K] (i s : K →+* ℂ),
  (∃ ζ : K, IsPrimitiveRoot ζ (M ^ 2)) → ∃ (σ : Der_100 g M ≃ Der_100 g M) (ε : Der_100 g M → ℂ),
    (∀ c, ε c ^ M = 1) ∧ ∀ y : Der_100 g M → K, i ∘ y ∈ residue_function_set g M →
      ∃ q ∈ residue_function_set g M, ∀ c, s (y c) = ε c * q (σ c)

def _root_.ArithmeticAnalysis.System.system_label_condition {σ ι S γ : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ}
    (X : System σ ι S B) (χ : γ → ι) : Prop := ∀ s, ∀ δ > (0 : ℝ), ∃ K, IsCompact K ∧ K ⊆ X.domain ∧
  (∀ ξ ∈ K, X.value s ξ ≠ 0) ∧ ∀ ξ ∈ X.reduced, (∀ c, δ * ‖X.value s ξ‖ ≤ ‖X.value s ξ (χ c)‖) → ξ ∈ K

end NumberFieldEmbeddings_1

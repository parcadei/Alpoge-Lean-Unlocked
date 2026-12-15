import P.FilteredRationalSection_M42829
import P.ExistsColumnChoiceForDetProduct_M60624

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.DirectSumDecomposition
open MvPolynomial finite_scale_index
variable {A κ : Type} [Fintype κ] (Y : Set A) (θ : A → κ → ℂ)
def phase_coefficient_condition (b : ℕ) (u : A → ℂ) : Set (κ ⊕ Unit → ℂ) := RationalBoxApproximation.common_zero_iff_of_span_eq (Sum.elim (fun _ => 1) fun _ : Unit => b) (fun x => Sum.elim (θ x) fun _ => u x) Y
def AffineRelationSystem (h : MvPolynomial κ ℂ) (b : ℕ) (u : A → ℂ) : Prop := finite_feature_condition Y θ b u ∧ (vanishingIdeal ℂ (phase_coefficient_condition Y θ b u)).IsPrime ∧
  ∀ z ∈ zeroLocus ℂ (vanishingIdeal ℂ (phase_coefficient_condition Y θ b u)), eval (z ∘ Sum.inl) h ≠ 0 → z ∈ phase_coefficient_condition Y θ b u
variable {Y θ} {b d : ℕ} {u : A → ℂ}
omit [Fintype κ] in
theorem coefficient_condition_iff_scaled {z} : z ∈ phase_coefficient_condition Y θ b u ↔ ∃ s : ℂ, s ≠ 0 ∧ ∃ x ∈ Y, z = Sum.elim (s • θ x) fun _ => s ^ b * u x := by
  simp [phase_coefficient_condition, RationalBoxApproximation.common_zero_iff_of_span_eq, funext_iff]
def polynomial_degree_condition_11 : Prop := ∀ (A κ : Type) [Fintype κ] (Y : Set A) (θ : A → κ → ℂ) b (u : A → ℂ) h Δ p, PolynomialMethods.B.EquivariantFiltrationFamily Y θ Δ → p ∈ Y → eval (θ p) h ≠ 0 → θ p ≠ 0 → 0 < b →
  (∀ c, AffineRelationSystem Y θ h 1 (θ · c)) → (∀ L : MvPolynomial κ ℂ, L.IsHomogeneous b → AffineRelationSystem Y θ h b fun x => u x + eval (θ x) L) → u p ≠ 0 →
    ∃ P, PolynomialMatrix_4.CommonFormallyEtaleHypersurfaceChart Set.univ (Δ * b) P ∧ eval (θ p) P ≠ 0 ∧ ∀ x ∈ Y, u x = 0 → eval (θ x) P = 0
end ArithmeticAlgebra.DirectSumDecomposition

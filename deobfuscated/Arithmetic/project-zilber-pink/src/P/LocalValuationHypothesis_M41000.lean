import P.ComplexFamilyCondition_M01950

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.Z
open finite_scale_index finite_scale_index.Z finite_scale_index.H Matrix MvPolynomial
open SiegelGeometry.scalar_extension_condition_1 (ClosedProjectiveEmbedding Indep)
open is_admissible_matrix.galois_equivariant_correspondence_growth (field_height_constant)
open Module (finrank)
open Height (logHeight logHeight₁)
def local_valuation_hypothesis_2 : Prop := ∀ (k : Equ_100) [NumberField k] (s R a m : ℕ) (ν β : Type) [Fintype ν] [Fintype β] (κ : β → Type) [∀ b, Fintype (κ b)]
  (w : Fin s → k) (y : ν → k) (d : Fin s → ν → k) (Q : ν → MvPolynomial (Option (Fin s)) ℤ) (X : ∀ b, κ b → k) (e : β → ℤ),
  ContainsSpecialLinear_1 R → s + Fintype.card ν + a + m ≤ R →
  (∀ q, ClosedProjectiveEmbedding (Q q) R (2 ^ R) ∧ aeval (fun o : Option _ => o.elim (y q) w) (Q q) = 0 ∧
    aeval (fun o : Option _ => o.elim (y q) w) (pderiv none (Q q)) ≠ 0 ∧
    ∀ c, d c q * aeval (fun o : Option _ => o.elim (y q) w) (pderiv none (Q q)) +
      aeval (fun o : Option _ => o.elim (y q) w) (pderiv (some c) (Q q)) = 0) →
  Indep w (A 4 R) → (∀ b, X b ≠ 0) →
  (∀ (v : AbsoluteValue k ℝ) (t : ℝ), 0 ≤ t → (∀ p q, v (p + q) ≤ Real.exp t * max (v p) (v q)) → ∃ I : Fin s → ν,
    (of fun i j => d i (I j)).det ≠ 0 ∧ ∑ b, e b * Real.log (⨆ i, v (X b i)) ≤
      a * (Real.log (v (of fun i j => d i (I j)).det) - ∑ j, 2 * Real.posLog (v (y (I j)))) + m * t) →
  ∑ b, e b * logHeight (X b) ≤ ∑ c, logHeight₁ (w c) + A 4 R * finrank ℚ k * (field_height_constant k + finrank ℚ k)
def number_field_absolute_value_condition_10 : Prop := differentiable_function_integral_estimate.H.absolute_value_growth_function_condition (PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images 20) → exponential_parameter_transfer → local_valuation_hypothesis_2
end PolynomialMethods.Z

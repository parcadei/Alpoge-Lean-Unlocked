module
public import P.RationalBoxApproximation_M51188
public import P.PadicCoefficientPrecompEquiv_M65327
public import P.RationalMatrixAlgebraConditions_M91135

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.matrix_sequence_bound_1
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

def integer_scale (η : ℝ) : ℤ := ⌈Real.log 1.8 / η⌉

def NumberFieldApproximationData (η : ℝ) {Λ : Type} (f : Λ → ℤ → ℕ) : Prop :=
  ∀ ℓ (k : ℤ), f ℓ k ≠ 0 → 0 ≤ k ∧ Real.exp ((k + 1) * η) ≤ 1.8

def integer_family_growth_condition (c : ℝ) (n : ℕ) (η : ℝ) {Λ : Type} (f : Λ → ℤ → ℕ) : Prop :=
  (∀ ℓ (k : ℤ), 1.4 * (1 - 1 / 400) ≤ Real.exp (k * η) → Real.exp ((k + 1) * η) ≤ 1.4 * (1 + 1 / 400) →
      c * n ≤ f ℓ k) ∧
    ∀ ℓ (k : ℤ), f ℓ k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47

def shifted_multiplicity (m : ℕ) {Λ : Type} (f : Λ → ℤ → ℕ) (α : Λ × Fin (m + 1)) : ℤ → ℕ := fun k => f α.1 k + α.2 - m

def indexed_root_certificate (m : ℕ) {Λ : Type} (f : Λ → ℤ → ℕ) (α : Λ × Fin (m + 1)) : RootEnumerationCertificate := RootEnumerationCertificate.exists_refined_invariant_approximation (shifted_multiplicity m f α)

def indexed_count_weight (h η : ℝ) (m : ℕ) {Λ : Type} (f : Λ → ℤ → ℕ) (α : Λ × Fin (m + 1)) : ℕ → ℝ → ℝ≥0 :=
  (indexed_root_certificate m f α).concatenate_intervals h η

def indexed_exponent (m : ℕ) {Λ : Type} (e : ℕ → ℕ) (α : Λ × Fin (m + 1)) : ℕ := 2 ^ e α.2

instance (m : ℕ) {Λ : Type} (e : ℕ → ℕ) (α : Λ × Fin (m + 1)) : NeZero (indexed_exponent m e α) :=
  ⟨pow_ne_zero _ two_ne_zero⟩

def weighted_count_estimate (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] (f : Λ → ℤ → ℕ) (e : ℕ → ℕ) (E : ℝ) : ℝ :=
  h * ∑ α : Λ × Fin (m + 1), RootEnumerationCertificate.wt (indexed_root_certificate m f α) η m 0 (integer_scale η) * e α.2 * Real.log 2 +
    h * Fintype.card (Λ × Fin (m + 1)) * E

abbrev ultrascale_encoding (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (f : Λ → ℤ → ℕ) (e : ℕ → ℕ) (E ρ o ε : ℝ) : Type :=
  RationalBoxApproximation w sc h η (indexed_root_certificate m f) (indexed_exponent m e) (weighted_count_estimate h η m f e E)
    (ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)))) o ε

abbrev ultrascale_family (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (f : Λ → ℤ → ℕ) (e : ℕ → ℕ) (A : ℝ≥0) (D R o ε : ℝ) : Type :=
  RationalBoxApproximation w sc h η (scale_root_certificates_2 A (indexed_root_certificate m f)) (indexed_exponent m e) D R o ε

def measure_parameter_bounds (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (f : Λ → ℤ → ℕ) (e : ℕ → ℕ) (E ρ o ε lo U δ : ℝ) : Prop :=
  ∃ S : ultrascale_encoding w sc h η m f e E ρ o ε, prime_power_residue_family_condition.siegel_scale_bounds sc (indexed_count_weight h η m f) S.y lo U δ

end ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

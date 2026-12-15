module

public import P.PadicPointProximity_M70871
public import P.ExistsMultipleOfEigenvalueMem_M18644
public import P.IntegerScaleCutoff_M33881

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds

open com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def galois_residue_profile (w : FlatUltrafilterModel L) (P : Nat.Primes) (n : ℕ) {κ : Type} [Fintype κ] {r : ℕ}
    (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (s : (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n))
    (E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n)) : (w.A.res P).M.F :=
  w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (fun (ν : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) => A ν.1.1 ν.1.2)
    fun (ν : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) o => PrimeMeasureTheory.exists_unique_power_series_lift (s ν.2) (fun i => E ((ν.1.1, i), ν.2) o) ν.1.2

open Classical in
def SquareCornerBounds (w : FlatUltrafilterModel L) (ω : indexed_polynomial_family_parameter_condition) (S : ℝ) (n : ℕ) {κ : Type} [Fintype κ] {r : ℕ} (q : ℕ) [NeZero q]
    (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (s : ∀ P : Nat.Primes, (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n))
    (R B e δ : ℝ) : Prop :=
  ∀ Z : κ × Fin (r + 1) → characteristic_locus → mem_of_coordinate_extension w.D q, siegel_uniformization_1 (fun o (ν : κ × Fin (r + 1)) => Z ν o) →
    ∃ y : w.W.M.F, w.IsRat y R B ∧
      ∀ E : (P : Nat.Primes) → (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n),
        (∀ P ∈ ω.S, w.prime_power_approximation_1 P n (local_component_lifting S) (E P) fun ν => w.conjugate_integer_family 1 (Z ν)) →
          PadicPointProximity w ω y (fun P => galois_residue_profile w P n A (s P) (E P)) e δ

def ContainsSpecialLinear_1 (ω : indexed_polynomial_family_parameter_condition) (S : ℝ) (n q : ℕ) : Prop := ∀ P ∈ ω.S, ((P : ℕ) : ℝ) ^ n * S ^ 80 ≤ q

def NumberFieldApproximationData (ω : indexed_polynomial_family_parameter_condition) (n k : ℕ) {N : ℕ} (f : Fin N → ℤ → ℕ) (β₀ h η : ℝ) : Prop :=
  0 < h ∧ 0 < η ∧ 1 ≤ n ∧ k ≤ n ∧ (∀ t, integer_count_condition β₀ η k (f t)) ∧ β₀ ≤ 1 / 100 ∧ 1 ≤ h ∧
    ∀ P ∈ ω.S, 2 * h ≤ ((P : ℕ) : ℝ)

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds

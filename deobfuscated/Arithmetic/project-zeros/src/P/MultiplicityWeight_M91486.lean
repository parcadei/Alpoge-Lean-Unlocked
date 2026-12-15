module
public import P.AdjacentLevelCoordinates_M89985

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.matrix_sequence_bound_1
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

def multiplicity_weight (η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] (f : Λ → ℤ → ℕ) (s : ℕ) : ℝ :=
  ∑ ℓ : Λ, (RootEnumerationCertificate.exists_refined_invariant_approximation fun j => f ℓ j + s - m).wt η m 0 (integer_scale η)

def ultrascale_idempotent_data (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (f : Λ → ℤ → ℕ) (θ : ℝ≥0) (Hn J h_loc_16945 h_loc_13620 lo U h_arg_14128 h_arg_7959 h_arg_12489 h_arg_1311 PrimitiveIdempotentData bounded_linear_family AnalyticMatrixFamilies h_arg_5878 h_loc_20139 h_arg_6206 h_arg_4338 : ℝ) : Prop :=
  ∀ (s : ℕ) (e : ℕ → ℕ) (A : ℝ≥0) (D R o ε Uc : ℝ), s < m → 1 ≤ e s →
    Hn * J * 2 ^ e s ≤ (2 : ℝ) ^ e (s + 1) → (∀ α ≤ m, h_loc_16945 ≤ e α ∧ (e α : ℝ) + 1 ≤ h_loc_13620) →
    1 / 2 + 2 * (θ : ℝ) ≤ A → A ≤ 1 → 0 ≤ D → D + h * multiplicity_weight η m f (s + 1) * Real.log 2 + PrimitiveIdempotentData ≤ h_arg_14128 →
    R + bounded_linear_family ≤ h_arg_7959 → 0 ≤ o → o + AnalyticMatrixFamilies ≤ h_arg_12489 → 0 ≤ ε → ε ≤ h_arg_1311 → Uc ≤ U →
    h_loc_13620 * Real.log 2 + h_arg_4338 ≤ Uc →
    ∀ st : ultrascale_family w sc h η m f e A D R o ε,
      ∃ st' : ultrascale_family w sc h η m f (shifted_index_sequence e s) (A - 2 * θ)
          (D + A * h * (multiplicity_weight η m f (s + 1) - multiplicity_weight η m f s) * Real.log 2 + PrimitiveIdempotentData) (R + bounded_linear_family) (o + AnalyticMatrixFamilies) (ε + h_arg_5878),
        ∀ δ : ℝ, prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η (scale_root_certificates_2 A (indexed_root_certificate m f))) st.y lo Uc δ →
          prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η (scale_root_certificates_2 (A - 2 * θ) (indexed_root_certificate m f))) st'.y lo (Uc - h_loc_20139) (δ + h_arg_6206)

def ultrascale_matrix_condition (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (f : Λ → ℤ → ℕ) (h_loc_16945 h_loc_13620 lo U h_arg_14128 h_arg_7959 h_arg_12489 PrimitiveIdempotentData bounded_linear_family AnalyticMatrixFamilies h_arg_5878 h_loc_20139 h_arg_6206 h_arg_4338 : ℝ) : Prop :=
  ∀ (e₀ : ℕ) (e : ℕ → ℕ) (A : ℝ≥0) (D R o ε Uc : ℝ), (∀ α ≤ m, h_loc_16945 ≤ e α ∧ (e α : ℝ) + 1 ≤ h_loc_13620) →
    h_loc_16945 ≤ e₀ ∧ (e₀ : ℝ) + 1 ≤ h_loc_13620 → A ≤ 1 → 0 ≤ D → D + PrimitiveIdempotentData ≤ h_arg_14128 → R + bounded_linear_family ≤ h_arg_7959 → 0 ≤ o → o + AnalyticMatrixFamilies ≤ h_arg_12489 →
    Uc ≤ U → h_loc_13620 * Real.log 2 + h_arg_4338 ≤ Uc →
    ∀ st : ultrascale_family w sc h η m f e A D R o ε,
      ∃ st' : ultrascale_family w sc h η m f (Function.update e 0 e₀) A (D + PrimitiveIdempotentData) (R + bounded_linear_family) (o + AnalyticMatrixFamilies) (ε + h_arg_5878),
        ∀ δ : ℝ, prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η (scale_root_certificates_2 A (indexed_root_certificate m f))) st.y lo Uc δ →
          prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η (scale_root_certificates_2 A (indexed_root_certificate m f))) st'.y lo (Uc - h_loc_20139) (δ + h_arg_6206)

end ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

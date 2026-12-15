import P.FinrankAdjoinLeCardOfGaloisLabels_M95596

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.N
open MvPolynomial SiegelGeometry.scalar_extension_condition_1
variable {σ L : Type} [Field L] [CharZero L] (T : σ → L)

def witt_matrix_compatibility (𝔪 : Ideal (mem_valuation_subring_of_over T)) (O : ValuationSubring L) : Prop := (∃ π, Prime π ∧ Over (eval_int_mv_polynomial T) π O) ∧
  ∀ a : mem_valuation_subring_of_over T, O.valuation a < 1 → a ∈ 𝔪
def CompatibleTorsionAction (𝔪 : Ideal (mem_valuation_subring_of_over T)) (f : L) : Prop := ∃ a : mem_valuation_subring_of_over T, a ∉ 𝔪 ∧ (a : L) ∈ IntermediateField.adjoin (matrix_submodule T) {f} ∧ a * f ∈ mem_valuation_subring_of_over T
def PeriodIsogenyData (O : ValuationSubring L) (K : IntermediateField (matrix_submodule T) L) : Prop := ∀ ι : K →ₐ[matrix_submodule T] L,
  (∀ b : K, (b : L) ∈ mem_valuation_subring_of_over T → O.valuation (ι b - b) < 1) → ∀ b, ι b = b
def box_parametrization_principle (P : ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L], (σ → L) → Prop) : Prop :=
  ∀ (σ L : Type) [Fintype σ] [Nonempty σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T → P σ L T

def intermediate_field_valuation_condition_13 : Prop := box_parametrization_principle fun _ _ _ _ _ T => ∀ (𝔪 : Ideal (mem_valuation_subring_of_over T)) f, 𝔪.IsPrime → (∀ O, witt_matrix_compatibility T 𝔪 O → f ∈ O) → CompatibleTorsionAction T 𝔪 f
def coordinate_ratio_analyticity_and_matrix_ode : Prop := box_parametrization_principle fun _ L _ _ _ T => ∀ (O : ValuationSubring L) π (K : IntermediateField (matrix_submodule T) L) [FiniteDimensional (matrix_submodule T) K]
  (δ : Derivation ℤ L L), Prime π → Over (eval_int_mv_polynomial T) π O → PeriodIsogenyData T O K → (∀ i, δ (T i) ∈ O) → ∀ b ∈ K, b ∈ O → δ b ∈ O
def valuation_extension_condition_62 : Prop := box_parametrization_principle fun σ L _ _ _ T => ∀ (𝔪 : Ideal (mem_valuation_subring_of_over T)) (K : IntermediateField (matrix_submodule T) L) [FiniteDimensional (matrix_submodule T) K]
  (ι ι' : K →ₐ[matrix_submodule T] L) (η : K) (Q : Polynomial (MvPolynomial σ ℤ)) (ν : σ →₀ ℕ), 𝔪.IsPrime →
  (∀ O, witt_matrix_compatibility T 𝔪 O → PeriodIsogenyData T O ι.fieldRange ∧ PeriodIsogenyData T O ι'.fieldRange) → (η : L) ∈ mem_valuation_subring_of_over T → Q.eval₂ (eval_int_mv_polynomial T) (ι η - ι' η) = 0 →
  ν.degree = (Q.coeff 0).totalDegree → (((∏ i, (ν i).factorial : ℕ) * (Q.coeff 0).coeff ν : ℤ) : mem_valuation_subring_of_over T) ∉ 𝔪 →
    ∃ (b : K) (c : mem_valuation_subring_of_over T), (b : L) ∈ mem_valuation_subring_of_over T ∧ (c : L) = ι b - ι' b ∧ c ∉ 𝔪
def valuation_extension_condition_16 : Prop := box_parametrization_principle fun σ L _ _ _ T => ∀ (i₀ : σ) (E : ℕ) (O : ValuationSubring L) (s : Finset L) (ι : L ≃+* L), 0 < E →
  Over (eval_int_mv_polynomial T) (X i₀) O → (∀ i, ι (T i) = T i) → (∀ b ∈ mem_valuation_subring_of_over T, O.valuation (ι b - b) < 1) → ∃ κ : L ≃+* L,
    κ (T i₀ ^ E) = T i₀ ^ E ∧ (∀ i, i ≠ i₀ → κ (T i) = T i) ∧ (∀ b ∈ mem_valuation_subring_of_over T, O.valuation (κ b - b) < 1) ∧ ∀ b ∈ s, ι b = (κ ^ E) b
def valuation_frame_condition_3 : Prop := box_parametrization_principle fun σ L _ _ _ T => ∀ (i₀ : σ) (𝔪 : Ideal (mem_valuation_subring_of_over T)) (φ : L) (A : ℕ), 𝔪.IsPrime → φ ≠ 0 →
  ((A.factorial : ℕ) : mem_valuation_subring_of_over T) ∉ 𝔪 → (∀ O, witt_matrix_compatibility T 𝔪 O → PeriodIsogenyData T O (IntermediateField.adjoin (matrix_submodule T) {φ})) → CompatibleTorsionAction T 𝔪 φ →
  CompatibleTorsionAction T 𝔪 (T i₀ ^ A / φ) → ∃ a ≤ A, CompatibleTorsionAction T 𝔪 (φ / T i₀ ^ a) ∧ CompatibleTorsionAction T 𝔪 (T i₀ ^ a / φ)
def bounded_finset_enlargement_of_alg_indep : Prop := ∀ (n : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : Fin n → K) (Φ : Finset (mem_valuation_subring_of_over x)),
  IsTranscendenceBasis ℚ x → 0 ∉ Φ → ∃ (Ψ : Finset (mem_valuation_subring_of_over x)) (𝒯 : Finset (Fin n → mem_valuation_subring_of_over x)) (N e : ℕ), 0 ∉ Ψ ∧ Φ ⊆ Ψ ∧ 0 < N ∧ 0 < e ∧
  (∀ t ∈ 𝒯, IsTranscendenceBasis ℚ (fun i => (t i : K)) ∧ (∀ i, t i ∈ Ψ) ∧ ∀ ψ ∈ Ψ, (N * ψ : K) ∈ mem_valuation_subring_of_over fun i => (t i : K)) ∧
  ∀ (W : ValuationSubring ℂ) (p : mem_valuation_subring_of_over x →+* W) (ϖ : W) (a : mem_valuation_subring_of_over x → ℕ) (A E : ℕ), 0 < E → ϖ ≠ 0 → W.valuation ϖ < 1 →
    (∀ ψ ∈ Ψ, a ψ ≤ A ∧ W.valuation (p ψ) = W.valuation ϖ ^ (e * E * a ψ)) → IsUnit ((N * (e * E * A).factorial : ℕ) : W) →
    ∃ t ∈ 𝒯, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Option (Fin n) → L) (j : K →+* L) (q : mem_valuation_subring_of_over T →+* W),
      IsTranscendenceBasis ℚ T → (∀ i, j (t i) = T none ^ (e * E * a (t i)) * T (some i)) → (∀ h, q ⟨T none, h⟩ = ϖ) →
      (∀ (b : mem_valuation_subring_of_over x) h, q ⟨j b, h⟩ = p b) → let 𝔪 := (IsLocalRing.maximalIdeal W).comap q
      ∀ φ ∈ Φ, CompatibleTorsionAction T 𝔪 (j φ / T none ^ (e * E * a φ)) ∧ CompatibleTorsionAction T 𝔪 (T none ^ (e * E * a φ) / j φ) ∧
        ∀ O, witt_matrix_compatibility T 𝔪 O → PeriodIsogenyData T O (IntermediateField.adjoin (matrix_submodule T) {j φ})

def PolynomialExpressionBound (k : IntermediateField ℚ ℂ) (S : Set ℂ) (B : ℝ) : Prop := ∃ d : ℕ, 0 < d ∧ d ≤ B ∧
  ∀ a ∈ S, a ∈ k ∧ IsIntegral ℤ (d * a) ∧ ∀ τ : ℂ ≃+* ℂ, ‖τ a‖ ≤ B
def exists_nonsingular_derivative_matrix {n : ℕ} (φ : Fin n → MvPowerSeries (Fin n) ℂ) (M : ℕ) : Set ℂ :=
  {a | ∃ i ν, ν.degree ≤ M ∧ a = MvPowerSeries.coeff ν (φ i)}
def intermediate_field_elimination_condition_1 : Prop := ∀ (n : ℕ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (φ z : Fin n → MvPowerSeries (Fin n) ℂ)
  (Λ : Fin n → ℂ) (c₀ : ℕ), (∀ M, PolynomialExpressionBound k (exists_nonsingular_derivative_matrix φ M) (2 ^ (M + 2) ^ c₀)) → (∀ i, (φ i).constantCoeff = 0) →
  (∀ i, 2 ≤ (z i - MvPowerSeries.X i).order) → (∀ i, (z i).subst φ = Λ i • z i) →
  (∀ i (ν : Fin n →₀ ℕ), 2 ≤ ν.degree → ν.prod (fun j m => Λ j ^ m) ≠ Λ i) → ∃ c : ℕ,
    ∀ (ψ : Fin n → MvPowerSeries (Fin n) ℂ) (μ : Fin n → ℂ) (H M : ℕ), PolynomialExpressionBound k (Set.range μ) (2 ^ H) →
      (∀ i, (ψ i).constantCoeff = 0) → (∀ i, (z i).subst ψ = μ i • z i) → PolynomialExpressionBound k (exists_nonsingular_derivative_matrix ψ M) (2 ^ (M + H + 2) ^ c)
def analytic_matrix_criterion_2 : Prop := ∀ (n : ℕ) (φ : Fin n → MvPowerSeries (Fin n) ℂ) (k₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k₀],
  (∀ i, ∃ P : Polynomial (MvPolynomial (Fin n) k₀), P ≠ 0 ∧
    P.eval₂ (aeval (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) ℂ)).toRingHom (φ i) = 0) →
  ∃ (k : IntermediateField ℚ ℂ) (c : ℕ), FiniteDimensional ℚ k ∧ ∀ M, PolynomialExpressionBound k (exists_nonsingular_derivative_matrix φ M) (2 ^ (M + 2) ^ c)
end finite_scale_index.N

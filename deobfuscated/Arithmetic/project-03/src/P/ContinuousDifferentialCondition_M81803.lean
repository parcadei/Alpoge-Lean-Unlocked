module
public import P.ExistsEmbeddingTensorRetraction_M16399

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex MvPolynomial

def smooth_map_condition_2 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)), P.IsPrime →
    ∀ h : MvPolynomial ι ℂ, h ∉ P → ∃ (d : ℕ) (𝒢 : SeparatingPolynomialData_1 ι d), 𝒢.BoundedIntegralFrame P h

def nonvanishing_locus_dense_in_zero_locus : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : SeparatingPolynomialData_1 ι d), P.IsPrime → 𝒢.BoundedIntegralFrame P h →
      zeroLocus ℂ P ⊆ closure (zeroLocus ℂ P ∩ {x | eval (𝒢.exists_embedding_tensor_retraction x) 𝒢.scaled_ball_mean_le_integral ≠ 0})

def differentiability_condition_8 : Prop :=
  ∀ (d : ℕ) (D : MvPolynomial (Fin d) ℂ), D ≠ 0 → IsConnected {s : Fin d → ℂ | eval s D ≠ 0}

def smoothness_condition_1 : Prop :=
  ∀ (d : ℕ) (D : MvPolynomial (Fin d) ℂ) (q : (Fin d → ℂ) → ℂ) (e : ℕ) (C : ℝ), D ≠ 0 →
    ContinuousOn q {s | eval s D ≠ 0} →
    (∀ s v : Fin d → ℂ, eval s D ≠ 0 → DifferentiableAt ℂ (fun z : ℂ => q (s + z • v)) 0) →
    (∀ s : Fin d → ℂ, eval s D ≠ 0 → ‖q s‖ ≤ C * (1 + ‖s‖) ^ e) →
      ∃ R : MvPolynomial (Fin d) ℂ, ∀ s : Fin d → ℂ, eval s D ≠ 0 → q s = eval s R

def differential_continuity_condition_26 : Prop :=
  ∀ (d : ℕ) (F : Polynomial (MvPolynomial (Fin d) ℂ)) (D : MvPolynomial (Fin d) ℂ),
    F.Monic → Irreducible F → D ≠ 0 →
    (∀ s : Fin d → ℂ, eval s D ≠ 0 → (F.map (MvPolynomial.eval s)).Separable) →
      IsConnected {p : (Fin d → ℂ) × ℂ | eval p.1 D ≠ 0 ∧ chart_pair_evaluation F p.1 p.2 = 0}

def differential_continuity_of_smoothness_1 : Prop :=
  differentiability_condition_8 → smoothness_condition_1 → differential_continuity_condition_26

def continuous_differential_condition_5 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : SeparatingPolynomialData_1 ι d), 𝒢.BoundedIntegralFrame P h →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E],
      d ≤ Module.finrank ℂ E → ∀ (Φ : E → ι → ℂ) (V : Set E) (w₀ : E), IsOpen V → w₀ ∈ V →
        ContDiffOn ℂ 1 Φ V → Function.Injective (fderiv ℂ Φ w₀) →
        (∀ w ∈ V, Φ w ∈ zeroLocus ℂ P) → eval (𝒢.exists_embedding_tensor_retraction (Φ w₀)) 𝒢.scaled_ball_mean_le_integral ≠ 0 →
          ∃ O ∈ nhds (Φ w₀), zeroLocus ℂ P ∩ O ⊆ Φ '' V

end w_arith.AbelianHeights_1

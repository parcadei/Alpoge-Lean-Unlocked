module
public import P.ConeTangentCoordinates_M52403

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.cone_tangent_specialization_condition
open MvPolynomial w_arith.V.EffectiveForm_1 NumberField Height Module Fintype Matrix

def exists_normalized_homogeneous_opposite_maps : Prop := ∀ G : ℕ → ℕ, Num_100 G → GrowthDualityHypotheses G → ∀ (s e g : ℕ) (𝒞 : Cone) (𝓗 : ConePolynomialSystem 𝒞 g) (E : FinitelyIndexedField)
  [DecidableEq E.τ] (F : Type) [Field F] [CharZero F] (w : 𝒞.θ ⊕ 𝒞.η → E.K) (a₀ : 𝒞.θ) (T : E.τ → 𝒞.θ)
  (aev_100 : E.τ → Derivation ℚ E.K E.K) (x : 𝒞.θ ⊕ 𝒞.η → F) (v : E.τ → 𝒞.θ ⊕ 𝒞.η → F) (E₀ : Fin g → 𝓗.E) (f₀ : 𝒞.Φ),
  𝓗.Sized_1 s → s ≤ e → DifferentialCoordinateSystem e E w (.inl a₀) (.inl ∘ T) aev_100 x v → 𝓗.parameter_solution_condition x → aeval x (𝓗.D E₀) ≠ 0 →
  aeval x (𝒞.W f₀) ≠ 0 → Exceptional_1 (G^[9] e) (x ∘ .inl ∘ T) ∨
    (𝓗.parameter_solution_condition w ∧ aeval w (𝓗.D E₀) ≠ 0 ∧ aeval w (𝒞.W f₀) ≠ 0 ∧
      ∀ t, ConePolynomialSystem.HomogeneousOppositeMap 𝒞 x (v t) ∧ v t (.inl a₀) = 0 ∧ ∀ t', v t (.inl (T t')) = if t = t' then 1 else 0)

def number_field_specialization_condition_9 : Prop := ∀ G : ℕ → ℕ, Num_100 G → GrowthDualityHypotheses G → ∀ (s e g : ℕ) (𝒞 : Cone) (𝓗 : ConePolynomialSystem 𝒞 g) (E : FinitelyIndexedField)
  [DecidableEq E.τ] (F : Type) [Field F] [CharZero F] (w : 𝒞.θ ⊕ 𝒞.η → E.K) (a₀ : 𝒞.θ) (T : E.τ → 𝒞.θ)
  (aev_100 : E.τ → Derivation ℚ E.K E.K) (x : 𝒞.θ ⊕ 𝒞.η → F) (v : E.τ → 𝒞.θ ⊕ 𝒞.η → F),
  𝓗.Sized_1 s → s ≤ e → DifferentialCoordinateSystem e E w (.inl a₀) (.inl ∘ T) aev_100 x v → Exceptional_1 (G^[9] e) (x ∘ .inl ∘ T) ∨
    ∃ (k : ℕ) (col : Fin k → E.τ × 𝓗.E), independent_columns (fun c q => 𝓗.conjugate_dual_list_criterion w a₀ (fun l => aev_100 q.1 (w l)) c q.2) col ∧
      independent_columns (fun c q => 𝓗.conjugate_dual_list_criterion x a₀ (v q.1) c q.2) col

def number_field_polynomial_condition_153 : Prop := ∀ G : ℕ → ℕ, Num_100 G → GrowthDualityHypotheses G → ∀ (e : ℕ) (E : FinitelyIndexedField) (ι F : Type) [Fintype ι]
  [Field F] [NumberField F] (w : ι → E.K) (x : ι → F), IsEmpty E.τ → E.Inv_100 e w → Specialises_1 w x →
    logHeight x ≤ G^[9] e * finrank ℚ F

def twice_x_le_transcendence_data_bound : Prop := ∀ (s extend_matrix_subspace g n k k₁ : ℕ) (m c e d' X BoundedTranscendenceData h_arg_9959 hπ hG hD hW : ℝ),
  k ≤ g → g ≤ s → n ≤ s → 8 * (s + 1) ^ 3 ≤ extend_matrix_subspace → 0 ≤ c → 1 ≤ e → d' ≤ s → 0 ≤ X → 0 ≤ BoundedTranscendenceData →
  2 * hπ + (k * (m - 1) - 1 / (height_margin_inequality g n + 1 : ℝ)) * (e * X) ≤ k * hG + c * d' →
  hD + (g - k) * hW ≤ hπ + (g - k) * (k₁ + 1) * (e * X) + (hπ + e * X + h_arg_9959) / (extend_matrix_subspace + 1) + c →
  hG / e ≤ (m + 1 + 1 / (extend_matrix_subspace + 1 : ℝ)) * X + BoundedTranscendenceData + c →
  (g + 2 - 1 / (height_margin_inequality g n + 1 : ℝ)) * (e * X) ≤ hD + s * d' →
  (k₁ - 1 / (height_margin_inequality g n + 1 : ℝ)) * (e * X) ≤ hW + s * d' →
  h_arg_9959 ≤ s * (BoundedTranscendenceData + X + 1) →
    2 * X ≤ ((g : ℝ) / 2 + 1 / (n + 1 : ℝ)) * BoundedTranscendenceData + 10 * (s + 1) ^ 3 * (c + 1)

end w_arith.AbelianHeights_1.GradedOperatorExpansion.cone_tangent_specialization_condition

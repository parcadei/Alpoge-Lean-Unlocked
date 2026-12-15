module

public import P.ValuationUnitChart_M63323

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.integral_extension_condition_10.integral_polynomial_condition

open MvPolynomial w_arith.V.EffectiveForm_1 Fintype w_arith.number_field_absolute_value_condition_33

def integral_coefficient_condition_9 : Prop := ∀ G, Num_100 G → w_arith.AbelianHeights_1.GradedOperatorExpansion.GrowthDualityHypotheses G → ∀ (E : FinitelyIndexedField) (s : ℕ)
  (F : Polynomial (MvPolynomial E.τ ℤ)) (Y : E.K) (κ : Type) [Fintype κ] (x : κ → E.K),
  card E.τ ≤ s → card κ ≤ s → F.Monic → height_polynomial_bound s F →
  (∀ P : Polynomial (MvPolynomial E.τ ℤ), P.eval₂ (aeval E.y).toRingHom Y = 0 ↔ F ∣ P) →
  (∀ l, x l ∈ gen (fun o : Option E.τ => o.elim Y E.y) ∧
    IsIntegral (rat_adjoin_range fun o : Option E.τ => o.elim Y E.y) (x l) ∧ Alg_102 s E.y (x l)) →
  ∃ (N : ℕ) (P W : κ → Polynomial (MvPolynomial E.τ ℤ)), 0 < N ∧ N ≤ G^[40] s ∧
    F.resultant F.derivative F.natDegree (F.natDegree - 1) ≠ 0 ∧
    ∀ l, height_polynomial_bound (G^[40] s) (P l) ∧ height_polynomial_bound (G^[40] s) (W l) ∧ (W l).Monic ∧
      (P l).eval₂ (aeval E.y).toRingHom Y =
        (N : E.K) * aeval E.y (F.resultant F.derivative F.natDegree (F.natDegree - 1)) * x l ∧
      (W l).eval₂ (aeval E.y).toRingHom ((N : E.K) * x l) = 0

def rat_adjoin_integrally_closed_criterion : Prop := ∀ (K : Type) [Field K] [CharZero K] (ι μ : Type) (w : ι → K) (v : μ → K),
  (∀ l, w l ∈ rat_adjoin_range v) → (∀ k, v k ∈ gen w ∧ IsIntegral (rat_adjoin_range w) (v k)) →
  (∀ x ∈ gen w, IsIntegral (rat_adjoin_range w) x → x ∈ rat_adjoin_range v) → IsIntegrallyClosed (rat_adjoin_range v)

def derivative_resultant_homogeneity_and_bound : Prop := ∀ (σ : Type) (s wt : ℕ) (F : Polynomial (MvPolynomial σ ℤ)), F.Monic →
  height_polynomial_bound s F → (∀ i ≤ F.natDegree, (F.coeff i).IsHomogeneous ((F.natDegree - i) * wt)) →
  (F.resultant F.derivative F.natDegree (F.natDegree - 1)).IsHomogeneous (F.natDegree * (F.natDegree - 1) * wt) ∧
    Bounded_1 (8 * s ^ 2) (F.resultant F.derivative F.natDegree (F.natDegree - 1))

end w_arith.AbelianHeights_1.GradedOperatorExpansion.integral_extension_condition_10.integral_polynomial_condition

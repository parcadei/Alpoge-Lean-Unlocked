module
public import P.ExistsIntegralAdjointSeparator_M34069
public import P.NumberFieldApproximationData_M04769
public import P.AnalyticMatrixBoundsMono_M00916
public import P.SeparatedScaleBounds_M23067
public import P.SiegelUniformizationFstOfProd_M67785

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition

open Classical

variable {w : com_125.FlatUltrafilterModel}

theorem root_scale_bounds_estimate {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {q q₁ : ℕ} [NeZero q]
    [NeZero q₁] {h_loc_23096 : Φ × Fin (r + 1) → RootEnumerationCertificate} {k₀ : ℤ} {D R o ν lo U δ δ₁ S Λ em : ℝ}
    (I : RootScaleBounds w sc h η β r Φ q q₁ h_loc_23096 k₀ D R o ν lo U δ δ₁ S Λ em) {D' R' o' ν' U' δ' h_arg_8699 Λ' em' : ℝ}
    (hD : D ≤ D') (hR : R ≤ R') (ho : o ≤ o') (hν : ν ≤ ν') (hU : U' ≤ U) (hδ : δ ≤ δ') (hδ₁ : δ₁ ≤ h_arg_8699)
    (hΛ : Λ ≤ Λ') (he : em ≤ em') :
    ∃ I' : RootScaleBounds w sc h η β r Φ q q₁ h_loc_23096 k₀ D' R' o' ν' lo U' δ' h_arg_8699 S Λ' em', I'.y = I.y := by
  refine
    ⟨{ le_mul_successive_sub := I.le_mul_successive_sub
       bound_eq := I.bound_eq
       index_compatibility := I.index_compatibility
       index_eq_1 := I.index_eq_1
       y := I.y
       rat := FiniteIndexData.cartier_image_condition_mono I.rat hR hD ho
       exists_uniform_weight_power_bound := I.exists_uniform_weight_power_bound.trans hν
       abv := ?_
       upper := fun ζ₁ hζ => FiniteIndexData.family_le_mono (I.upper ζ₁ hζ)
         (mul_le_mul_of_nonneg_right hδ₁ (Real.sqrt_nonneg _))
       mod := FiniteIndexData.analytic_matrix_bounds_mono I.mod hΛ he
       family_eq := I.family_eq }, rfl⟩
  intro Q _ hQ exh_100 J
  exact FiniteIndexData.family_le_mono (I.abv Q hQ (fun α => ⟨(exh_100 α).1, (exh_100 α).2.trans hU⟩) J)
    (mul_le_mul_of_nonneg_right hδ (Real.sqrt_nonneg _))

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights

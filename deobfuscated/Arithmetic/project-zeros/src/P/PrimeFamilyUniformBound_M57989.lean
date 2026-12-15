module
public import P.PadicPointProximity_M70871
public import P.EvalWeightedHomogeneousScale_M55214

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ArithmeticDistribution_2

open com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem prime_family_uniform_bound {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hst : prime_family_estimate ω S n a) (hω : w.GeneratedFunctionAlgebra ω) {q : σ → ℕ}
    [∀ α, NeZero (q α)] {X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)} (hX : siegel_uniformization_1 fun o α => X α o) {B e : ℝ}
    (h : w.prime_weight_estimate_1 ω S n a (conjugate_coordinates w X) B e) : prime_weight_family_condition w ω S n a q B e := by
  intro X' hX'
  have h_loc_13070 : siegel_uniformization_1 fun o α => X' α o := by convert hX'
  obtain ⟨g, hg⟩ := siegel_uniformization_1.conj hX h_loc_13070
  have hV : ∀ α : σ × (L ≃ₐ[ℚ] L), Loc (conjugate_coordinates w X α) := fun α => by
    obtain ⟨I, hI⟩ := Loc.comp hX.1 fun v => v α.1
    exact ⟨I, fun o o' ho => by
      have h' : X α.1 o = X α.1 o' := hI ho
      show α.2 • exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (X α.1 o) = α.2 • exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (X α.1 o')
      rw [h']⟩
  have key := FlatUltrafilterModel.prime_weight_estimate_1.move hst hω hV h g
  have e : conjugate_coordinates w X' = fun α => prime_power_lift_condition_reindex g (conjugate_coordinates w X α) := by
    funext α
    have hx : X' α.1 = fun o => (prime_power_lift_condition_reindex g fun o α => X α o) o α.1 := by rw [hg]
    unfold conjugate_coordinates
    rw [hx]
    rfl
  rw [e]
  convert key

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ArithmeticDistribution_2

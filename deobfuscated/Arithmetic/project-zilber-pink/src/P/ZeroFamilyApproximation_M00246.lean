module
public import P.InvariantSiegelFamily_M42020
public import P.FoldEqFilterOfZero_M82388
public import P.PolarConeSmulAdd_M19620

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.AdelicIntegration
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

theorem zero_family_approximation {sc : RationalUltrascale} {ν : Type} {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (reindex_coefficients : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ reindex_coefficients, a i = 0)
    (J : ∀ i : reindex_coefficients, w.InvariantPairApproximation sc i.1.2 (Alg_100 i.1.1) (a i.1)) (hc : w.extension_set_of_finset ≤ sc.T) {o : ℝ}
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc.e * sc.T ^ 2 ≤ o) (γ : ν)
    {X : characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)} (hX : siegel_uniformization_1 X) :
    mem_polar_cone_1 (w.invariant_pair_sum reindex_coefficients J γ X) := by
  have hC := w.toMaskedCoefficientBounds.toExt.polar_cone_smul_add
  have h0 : mem_polar_cone_1 (0 : w.W.M.F) := fun p _ => by simp
  have key : ∀ l : List w.W.M.F, (∀ x ∈ l, mem_polar_cone_1 x) → mem_polar_cone_1 (l.foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _; simpa using h0
    | cons y l ih =>
      intro hl
      simp only [List.foldr_cons]
      exact hC.2.1 _ _ (hl y List.mem_cons_self) (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
  unfold FlatUltrafilterModel.invariant_pair_sum prime_power_fiber_scaling_finset_sum
  refine key _ fun x hx => ?_
  obtain ⟨τ', -, rfl⟩ := List.mem_map.1 hx
  split
  next h => exact (J ⟨(γ, τ'), h⟩).preserved_under_nonneg_shift X hX
  next => exact h0

end com_125.Field.Quantitative_1.AdelicIntegration

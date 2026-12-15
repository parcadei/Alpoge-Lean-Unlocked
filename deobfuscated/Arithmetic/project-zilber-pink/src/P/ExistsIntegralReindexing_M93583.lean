module
public import P.InvariantPairApproximation_M30483
public import P.BallCoefficientFormula_M77977

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

namespace FlatUltrafilterModel
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

theorem galois_approximation_condition.exists_integral_reindexing {sc : RationalUltrascale} (hω : w.GeneratedFunctionAlgebra sc.ω) {ν ν' : Type} [Fintype ν] [DecidableEq ν]
    [Fintype ν'] [DecidableEq ν'] (e : ν ≃ ν') {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (hs : ∀ i, nonnegative_function_family_bound sc.n (a i)) {V : ν → characteristic_locus → 𝓞 L} {x : w.W.M.F} (h : w.galois_approximation_condition sc a V x) :
    w.galois_approximation_condition sc (fun i => a (e.symm i.1, i.2)) (fun β => V (e.symm β)) x := by
  classical
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0, h1, indexed_polynomial_family_parameter_condition.hol_101.mono _ h2 le_rfl ?_⟩
  intro P _ hQ E hE
  obtain ⟨h_loc_22855, h_loc_16582⟩ := hE
  let e' : ν' × (L ≃ₐ[ℚ] L) ≃ ν × (L ≃ₐ[ℚ] L) := Equiv.prodCongr e.symm (Equiv.refl _)
  have hle_121 : siegel_uniformization_1 fun o k => E (e'.symm k) o := siegel_uniformization_1.exists_integral_reindexing (by convert h_loc_22855) e'.symm.injective
  have hp' : ∀ α τ', thi_100 (fun o => E (e'.symm (α, τ')) o ≠ w.pow_100 P sc.n (τ' • V α o)) ≤ sc.τ := by
    intro α τ'
    have := h_loc_16582 (e α) τ'
    simpa [e', Equiv.apply_symm_apply] using this
  have hd := hQ (fun k => E (e'.symm k)) ⟨by convert hle_121, hp'⟩
  have hb := com_125.GaloisReduction.prime_power_profile_estimate w.exists_derivation_over_algebraic_extension P sc.n e' hs hle_121
  simp only [Equiv.symm_apply_apply] at hb
  have hb' : (prime_power_fiber_scaling_finset_sum Finset.univ fun i : ν' × (L ≃ₐ[ℚ] L) => w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a (e.symm i.1, i.2)) (E i)) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun k => w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a k) (E (e'.symm k)) := hb
  exact (congrArg (dist (w.dist_le_of_rare_residue_error P x)) hb').le.trans hd

end FlatUltrafilterModel

end com_125.Field.Quantitative_1

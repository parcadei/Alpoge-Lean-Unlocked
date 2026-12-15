module

public import P.WeightFiltrationZero_M91226
import P.ProjectionSumEqZero_M98436

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ExtendedRiemannHypothesis_1.GaloisAction.NumberFieldGalois_6
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
private theorem galois_weight_reindex {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {ν ν' : Type} [Fintype ν] [Fintype ν'] (e : ν → ν') (he : Function.Injective e) {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {a' : ν' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hae : ∀ i τ, a' (e i, τ) = a (i, τ))
    (ha0 : ∀ j, (∀ i, e i ≠ j) → ∀ τ, a' (j, τ) = 0) (hs : ∀ p, nonnegative_function_family_bound sc.n (a' p))
    {V : ν → characteristic_locus → 𝓞 L} {V' : ν' → characteristic_locus → 𝓞 L} (hV : ∀ i, V' (e i) = V i) {x : w.W.M.F}
    (h : w.galois_approximation_condition sc a V x) : w.galois_approximation_condition sc a' V' x := by
  obtain ⟨hm, hA, h_loc_189⟩ := h
  refine ⟨hm, hA, indexed_polynomial_family_parameter_condition.hol_101.mono (ω := sc.ω) h_loc_189 le_rfl fun P _ hP E' hle_121 => ?_⟩
  let e₀ : ν × (L ≃ₐ[ℚ] L) → ν' × (L ≃ₐ[ℚ] L) := fun p => (e p.1, p.2)
  have he₀ : Function.Injective e₀ := he.prodMap Function.injective_id
  have hU : siegel_uniformization_1 fun o p => E' (e₀ p) o := by
    let f : (ν' × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ sc.n)) →+ (ν × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ sc.n)) :=
      { toFun := fun x β => x (e₀ β), map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hf : Function.Surjective f := fun y =>
      ⟨Function.extend e₀ y 0, funext fun β => he₀.extend_apply y 0 β⟩
    exact hle_121.1.comp (prime_condition_of_surjective f hf)
  have hE : w.prime_power_approximation_1 P sc.n sc.τ (fun p => E' (e₀ p)) V := by
    refine ⟨hU, fun α τ' => ?_⟩
    have h1 := hle_121.2 (e α) τ'
    rw [hV α] at h1
    exact h1
  have h_loc_12293 : ∀ β, (∀ p ∈ (Finset.univ : Finset (ν × (L ≃ₐ[ℚ] L))), e₀ p ≠ β) → a' β = 0 := by
    rintro ⟨j, τ⟩ hβ
    refine ha0 j (fun i hi => hβ (i, τ) (Finset.mem_univ _) ?_) τ
    simp only [e₀, hi]
  have hsum : (prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a' i) (E' i)) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun p => w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a p) (E' (e₀ p)) := by
    rw [← w.uniformization_of_coordinate_family P sc.n a' hs E' hle_121.1 Finset.univ e₀ (fun i _ j _ hij => he₀ hij) h_loc_12293]
    refine congrArg (prime_power_fiber_scaling_finset_sum Finset.univ) (funext fun p => ?_)
    obtain ⟨i, τ⟩ := p
    simp only [e₀, hae]
  exact (le_of_eq (congrArg (dist (w.dist_le_of_rare_residue_error P x)) hsum)).trans (hP _ hE)

theorem finite_galois_weight_reindex {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {ν ν' : Type} [Fintype ν] [DecidableEq ν] [Fintype ν']
    [DecidableEq ν'] (e : ν → ν') (he : Function.Injective e) {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {a' : ν' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hae : ∀ i τ, a' (e i, τ) = a (i, τ))
    (ha0 : ∀ j, (∀ i, e i ≠ j) → ∀ τ, a' (j, τ) = 0) (hs : ∀ p, nonnegative_function_family_bound sc.n (a' p))
    {V : ν → characteristic_locus → 𝓞 L} {V' : ν' → characteristic_locus → 𝓞 L} (hV : ∀ i, V' (e i) = V i) {x : w.W.M.F}
    (h : w.galois_approximation_condition sc a V x) : w.galois_approximation_condition sc a' V' x :=
  galois_weight_reindex e he hae ha0 hs hV h

end ExtendedRiemannHypothesis_1.GaloisAction.NumberFieldGalois_6

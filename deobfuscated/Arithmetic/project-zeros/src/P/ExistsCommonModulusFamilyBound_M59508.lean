module

public import P.RationalMatrixAlgebraConditions_M09698
public import P.ExistsCommonModulusErrorBound_M67480
public import P.InvariantFamilyProductAction_M83470

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

theorem exists_common_modulus_family_bound (hH : galois_field_measure_condition) : ∃ C c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ),
      CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter →
    ∀ 𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ), Function.Injective (domain_weight_vector 𝓔 N) →
    ∀ valuation_range : ℝ, (∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) → Real.log valuation_range ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, valuation_range * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : NormalizedWeightCoordinates κ m, w.InvariantPairApproximation sc (Q α.2) (normalized_ball_weight g i₀ kl linear_approximation_filter α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N₁ →
    (∀ (α : NormalizedWeightCoordinates κ m) (Q₂ : ℕ) [NeZero Q₂], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q₂ →
      Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.InvariantPairApproximation sc Q₂ (normalized_ball_weight g i₀ kl linear_approximation_filter α))) →
    ∀ ζ : ∀ α : NormalizedWeightCoordinates κ m, ResidueCellEstimate w sc N₁ (normalized_ball_weight g i₀ kl linear_approximation_filter α), (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) →
      Le (twist_equivariant_map (𝓔 := 𝓔) (N₁ := N₁)) (combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100) (Inv_100.wei_100 fun α => (ζ α).toInv_100) (prime_power_residue_family_condition.neg_mul_error_bound sc 5) := by
  obtain ⟨C, c, hp⟩ := FiniteResidueMeasure.exists_common_modulus_error_bound hH
  refine ⟨C, c, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl linear_approximation_filter hS 𝓔 hinj valuation_range h_mem_1343 h_loc_15062 Q _ h_loc_3705 h_le_3344 J N₁ _ hN₁ hN₁' h_loc_23296 ζ hζ
  have hbij : ∀ D : NormalizedWeightCoordinates κ m → ZMod N₁, Function.Bijective fun x : EquivariantDomainMap 𝓔 N => twist_equivariant_map x D := by
    intro D
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun y => (y.1, fun α => y.2 α - (((D α).val : ℕ) : ZMod N)), fun x => ?_, fun y => ?_⟩
    · refine Prod.ext rfl (funext fun α => ?_)
      simp [twist_equivariant_map, combine_residue_families_1]
    · refine Prod.ext rfl (funext fun α => ?_)
      simp [twist_equivariant_map, combine_residue_families_1]
  exact FiniteResidueMeasure.invariant_family_product_action (h_loc_16278 := fun x D => twist_equivariant_map x D) hbij (fun _ _ => rfl)
    (hp w sc g hE ε Θ r κ m N ϖ i₀ kl linear_approximation_filter hS 𝓔 hinj valuation_range h_mem_1343 h_loc_15062 Q h_loc_3705 h_le_3344 J N₁ hN₁ hN₁' h_loc_23296 ζ hζ)

end ExtendedRiemannHypothesis_1.Filter

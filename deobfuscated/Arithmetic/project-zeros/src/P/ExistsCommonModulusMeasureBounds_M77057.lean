module

public import P.RationalMatrixAlgebraConditions_M09698
public import P.SquareCornerBounds_M08298
public import P.ExistsMaximalIdealOfValuation_M89781
public import P.FinitePolynomialSystemEstimate_M26091

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.ResiduePushforward

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

theorem exists_common_modulus_measure_bounds (hH : galois_field_measure_condition) : ∃ C c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ),
      CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter →
    ∀ 𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ), Function.Injective (domain_weight_vector 𝓔 N) →
    ∀ valuation_range : ℝ, (∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) → Real.log valuation_range ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, valuation_range * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : NormalizedWeightCoordinates κ m, w.InvariantPairApproximation sc (Q α.2) (normalized_ball_weight g i₀ kl linear_approximation_filter α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → (N : ℝ) ≤ 2 * N₁ * sc.T ^ 10 →
    ∀ (X₀ : characteristic_locus → EquivariantDomainMap 𝓔 N) (D : characteristic_locus → (NormalizedWeightCoordinates κ m → ZMod N₁)) (B' : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q),
      siegel_uniformization_1 (fun o => (X₀ o, D o, B' o)) →
      ((combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100).Y fun o => twist_equivariant_map (X₀ o) (D o)).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ mem_polar_cone_1 ((combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100).Y fun o => twist_equivariant_map (X₀ o) (D o)) ∧ bou_100 (exi_114 X₀ D) ((combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100).Y fun o => twist_equivariant_map (X₀ o) (D o)) ∧
      ((Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100).Y
            (fun o => combine_residue_families_1 (Q := fun α : NormalizedWeightCoordinates κ m => Q α.2) (q := fun _ => N₁) (scale_valuation_representation 1 (B' o) (X₀ o)) (D o))).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧
      bou_100 (exi_114 (fun o => scale_valuation_representation 1 (B' o) (X₀ o)) D) ((Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100).Y
            (fun o => combine_residue_families_1 (Q := fun α : NormalizedWeightCoordinates κ m => Q α.2) (q := fun _ => N₁) (scale_valuation_representation 1 (B' o) (X₀ o)) (D o))) := by
  refine ⟨0, 0, ?_⟩
  intro w sc g _ ε Θ r κ m N _ ϖ i₀ kl linear_approximation_filter _ 𝓔 _ valuation_range _ _ Q _ _ _ J N₁ _ _ _ X₀ D B' hU
  have hU' : siegel_uniformization_1 (exi_114 B' (exi_114 X₀ D)) := by
    let e : EquivariantDomainMap 𝓔 N × ((NormalizedWeightCoordinates κ m → ZMod N₁) × has_bounded_valuation_representation (κ := κ) Q) ≃ has_bounded_valuation_representation (κ := κ) Q × (EquivariantDomainMap 𝓔 N × (NormalizedWeightCoordinates κ m → ZMod N₁)) :=
      { toFun := fun p => (p.2.2, p.1, p.2.1), invFun := fun p => (p.2.1, p.2.2, p.1),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact FiniteIndexData.uniformization_comp_1 (precomp_bijective_preserves_fiber_condition e.bijective) _ hU
  obtain ⟨-, hXD, -⟩ := (uniform_pair_iff).1 hU'
  have hf : Function.Bijective (fun p : EquivariantDomainMap 𝓔 N × (NormalizedWeightCoordinates κ m → ZMod N₁) => (twist_equivariant_map p.1 p.2, p.2)) := by
    constructor
    · rintro ⟨x, d⟩ ⟨x', d'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      have h2 : x.2 = x'.2 := by
        funext α
        have h3 := congrFun (congrArg Prod.snd h1) α
        simp only [twist_equivariant_map, combine_residue_families_1] at h3
        exact add_right_cancel h3
      have h_loc_23187 : (twist_equivariant_map x d).1 = (twist_equivariant_map x' d).1 := congrArg Prod.fst h1
      have h0 : x.1 = x'.1 := h_loc_23187
      exact Prod.ext (Prod.ext h0 h2) rfl
    · rintro ⟨z, d⟩
      refine ⟨((z.1, fun α => z.2 α - (((d α).val : ℕ) : ZMod N)), d), ?_⟩
      refine Prod.ext (Prod.ext rfl (funext fun α => ?_)) rfl
      simp only [twist_equivariant_map, combine_residue_families_1]
      exact sub_add_cancel _ _
  have h_loc_20584 : siegel_uniformization_1 (fun o => twist_equivariant_map (X₀ o) (D o)) :=
    FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E := (fun o => twist_equivariant_map (X₀ o) (D o))) (E' := D)
      (siegel_uniformization_1.comp hXD (precomp_bijective_preserves_fiber_condition hf))
  let B'' : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q := fun o => scale_valuation_representation 1 (B' o) (X₀ o)
  have hV : siegel_uniformization_1 (exi_114 B'' (exi_114 X₀ D)) := by
    have h := siegel_uniformization_1.siegel_uniformization_add_right_function hU' (fun p : EquivariantDomainMap 𝓔 N × (NormalizedWeightCoordinates κ m → ZMod N₁) =>
      (fun α => (((1 : ℤ) * domain_weight_vector 𝓔 N p.1 α : ℤ) : ZMod (Q α.2)) : has_bounded_valuation_representation (κ := κ) Q))
    exact h
  obtain ⟨h_arg_5002, h_loc_18125, h_arg_2037⟩ := (uniform_pair_iff).1 hV
  obtain ⟨-, h_loc_14607, -⟩ := (uniform_pair_iff).1 h_loc_18125
  have h_loc_14593 : Indep B'' D := h_arg_2037.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [exi_114, Prod.mk.injEq] at h; exact h.2)
  have h_loc_13297 : siegel_uniformization_1 (exi_114 B'' D) := (uniform_pair_iff).2 ⟨h_arg_5002, h_loc_14607, h_loc_14593⟩
  let F : ∀ α : NormalizedWeightCoordinates κ m, Inv_100 w (ZMod (Q α.2)) := fun α => (J α).toEquivariantApproximation.toInv_100
  let reduction_coefficient : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q := fun o => combine_residue_families_1 (Q := fun α : NormalizedWeightCoordinates κ m => Q α.2) (q := fun _ => N₁) (B'' o) (D o)
  have h_loc_19831 : siegel_uniformization_1 reduction_coefficient := by
    have h := siegel_uniformization_1.siegel_uniformization_add_right_function h_loc_13297 (fun d : NormalizedWeightCoordinates κ m → ZMod N₁ =>
      (fun α => (((d α).val : ℕ) : ZMod (Q α.2)) : has_bounded_valuation_representation (κ := κ) Q))
    exact ((uniform_pair_iff).1 h).1
  refine ⟨(combine_invariant_families (N := N) 𝓔 F).mean _ h_loc_20584, mem_polar_cone_of_action_eq_zero ((combine_invariant_families (N := N) 𝓔 F).mean _ h_loc_20584),
    bou_100.mono ((combine_invariant_families (N := N) 𝓔 F).fix _ h_loc_20584) ?_, (Inv_100.wei_100 F).mean reduction_coefficient h_loc_19831, bou_100.mono ((Inv_100.wei_100 F).fix reduction_coefficient h_loc_19831) ?_⟩
  · intro ω ω' h
    simp only [exi_114, Prod.mk.injEq] at h
    show twist_equivariant_map (X₀ ω) (D ω) = twist_equivariant_map (X₀ ω') (D ω')
    rw [h.1, h.2]
  · intro ω ω' h
    have h_loc_21736 : (exi_114 B'' D ω).1 = (exi_114 B'' D ω').1 := congrArg Prod.fst h
    have h2' : (exi_114 B'' D ω).2 = (exi_114 B'' D ω').2 := congrArg Prod.snd h
    have h1 : B'' ω = B'' ω' := h_loc_21736
    have h2 : D ω = D ω' := h2'
    show combine_residue_families_1 (Q := fun α : NormalizedWeightCoordinates κ m => Q α.2) (q := fun _ => N₁) (B'' ω) (D ω) =
      combine_residue_families_1 (Q := fun α : NormalizedWeightCoordinates κ m => Q α.2) (q := fun _ => N₁) (B'' ω') (D ω')
    rw [h1, h2]

end ExtendedRiemannHypothesis_1.Filter.ResiduePushforward

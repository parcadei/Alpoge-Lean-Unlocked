import P.ResidueLiftingOfMeasureAndPrimeResidue_M64945
import P.UniformCriterionIffCongruent_M26108

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.IntegralZeroSetBounds.InseparableResidueComparison.prime_power_residue_family_condition
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E w_arith.E.SubmoduleLimitModel w_arith.E.IntegralZeroSetBounds

theorem zmod_condition_of_residue_measure (hV : residue_measure_condition_3) : exists_independent_modular_observables := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_arg_9680, -⟩ := hV
  intro σ _ _ q _ V I I' E₀ p h_loc_23300 h_le_57 h_loc_16118
  obtain ⟨⟨J, blo_104⟩, -⟩ := h_loc_16118.1
  obtain ⟨g, K, hK, hex⟩ := PrimeLocalAnalysis.exists_disjoint_translate (J \ I') (I ∪ I')
  have h_loc_25116 := (PrimeLocalAnalysis.residue_index_sets_compatible.renaming hex).1
  have hdisj : Disjoint (J \ I' ∪ K) I' := by
    rw [Finset.disjoint_left] at hK ⊢
    intro x hx hx'
    rcases Finset.mem_union.1 hx with hx | hx
    · exact (Finset.mem_sdiff.1 hx).2 hx'
    · exact hK hx (Finset.mem_union_right _ (Finset.mem_union_right _ hx'))
  have hfix : permute_configuration g V = V := funext fun α => PrimeLocalAnalysis.Renaming.reindex_eq_self_of_depends_on h_loc_25116 hdisj (h_loc_23300 α)
  have h_loc_11213 := h_arg_9680 q V E₀ p h_loc_16118 (fun α => ⟨I', h_loc_23300 α⟩) g
  rw [hfix] at h_loc_11213
  refine ⟨fun α => prime_power_lift_condition_reindex g (E₀ α), h_loc_11213, ?_⟩
  have hJ' : DependsOn (fun ω α => E₀ α ω) (((J ∩ I' ∪ J \ I' : Finset prime_measure_index)) : Set prime_measure_index) := by
    have e : J ∩ I' ∪ J \ I' = J := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [e]; exact blo_104
  have h_loc_12285 : Disjoint (J ∩ I') (J \ I' ∪ K) := by
    rw [Finset.disjoint_left] at hK ⊢
    intro x hx hx'
    have h_loc_13450 := (Finset.mem_inter.1 hx).2
    rcases Finset.mem_union.1 hx' with hx' | hx'
    · exact (Finset.mem_sdiff.1 hx').2 h_loc_13450
    · exact hK hx' (Finset.mem_union_right _ (Finset.mem_union_right _ h_loc_13450))
  have h_linIndep_45 : DependsOn (fun ω α => prime_power_lift_condition_reindex g (E₀ α) ω) (((J ∩ I' ∪ K : Finset prime_measure_index)) : Set prime_measure_index) :=
    PrimeLocalAnalysis.residue_index_sets_compatible.depends_on_residue_reindex hex h_loc_12285 hJ'
  refine PrimeLocalAnalysis.indep_of_disjoint_supports h_linIndep_45 (PrimeLocalAnalysis.FiniteSetMeasure.finite_coordinate_projection_depends_on I) ?_
  rw [Finset.disjoint_left] at hK h_le_57 ⊢
  intro x hx hxI
  rcases Finset.mem_union.1 hx with hx | hx
  · exact h_le_57 hxI (Finset.mem_inter.1 hx).2
  · exact hK hx (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))

theorem finite_bound_of_prime_residue (hW : prime_residue_condition_7) : prime_residue_property_2 := by
  obtain ⟨-, -, -, -, -, -, -, h_loc_13884, hAnd, -⟩ := hW
  intro A d n S σ _ _ I F g y e p m m' hS hF
  refine h_loc_13884 S (m + m') (m + m') _ _ (hAnd S m m' _ _ hS hF) le_rfl ?_
  rintro P - ⟨hSP, E, hE, hind⟩
  obtain ⟨w, hw, hd⟩ := hSP E hE
  refine ⟨σ → ZMod ((P : ℕ) ^ n), fun ω α => prime_power_lift_condition_reindex g⁻¹ (E α) ω, g⁻¹ • w, hind, ?_, ?_⟩
  · intro h hh
    have hT : prime_power_lift_condition_reindex (g * h * g⁻¹) (fun ω α => E α ω) = fun ω α => E α ω := by
      calc prime_power_lift_condition_reindex (g * h * g⁻¹) (fun ω α => E α ω) = prime_power_lift_condition_reindex g (prime_power_lift_condition_reindex h (prime_power_lift_condition_reindex g⁻¹ (fun ω α => E α ω))) := rfl
        _ = prime_power_lift_condition_reindex g (prime_power_lift_condition_reindex g⁻¹ (fun ω α => E α ω)) := congrArg (prime_power_lift_condition_reindex g) hh
        _ = prime_power_lift_condition_reindex (g * g⁻¹) (fun ω α => E α ω) := rfl
        _ = fun ω α => E α ω := by rw [mul_inv_cancel]; rfl
    have hfix : (g * h * g⁻¹) • w = w := hw _ fun α => funext fun ω => congrFun (congrFun hT ω) α
    calc h • g⁻¹ • w = g⁻¹ • ((g * h * g⁻¹) • w) := by rw [mul_smul, mul_smul, inv_smul_smul]
      _ = g⁻¹ • w := by rw [hfix]
  · have hr : A.map_105 P (g⁻¹ • y) = g⁻¹ • A.map_105 P y := DenseRationalPlaceSystem.residue_map_permute P g⁻¹ y
    rw [hr, _root_.dist_smul]
    exact hd

theorem finite_type_of_prime_residue (hW : prime_residue_condition_7) : algebraic_coordinate_condition_mono := by
  obtain ⟨-, -, -, -, -, -, -, h_loc_13884, -⟩ := hW
  intro A d n S σ _ _ F y e p m e' p' m' hS he hp hm
  refine h_loc_13884 S m m' _ _ hS hm ?_
  intro P _ hq E hE
  obtain ⟨w, hw, hd⟩ := hq E ⟨hE.1, hE.2.trans hp⟩
  exact ⟨w, hw, hd.trans he⟩

theorem modular_reduction_criterion : initial_structural_hypothesis := fun hV _ => zmod_condition_of_residue_measure hV
theorem modular_counting_criterion : initial_auxiliary_condition := fun _ hW => finite_bound_of_prime_residue hW
theorem modular_family_criterion : initial_comparison_hypothesis_1 := fun _ hW => finite_type_of_prime_residue hW

end w_arith.E.IntegralZeroSetBounds.InseparableResidueComparison.prime_power_residue_family_condition

import P.AlmostSuperadditiveObservable_M38825
import P.UniformCriterionIffCongruent_M26108
import P.ResidueBound_M62700
import P.AuxiliaryArithmeticConditionHolds_M86999

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.PrimeConfigurations
open Ari_102 Ari_102.number_field_zeta_condition MetricCone

theorem residue_finset_of_base_condition (hV : auxiliary_arithmetic_condition_1) : finite_modular_condition := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_arg_9680, -⟩ := hV
  intro σ _ _ q _ V I I' E₀ p h_loc_23300 h_le_57 h_loc_16118
  obtain ⟨⟨J, blo_104⟩, -⟩ := h_loc_16118.1
  obtain ⟨g, K, hK, hex⟩ := PrimeLocalAnalysis.exists_disjoint_translate (J \ I') (I ∪ I')
  obtain ⟨-, hKI, h_mem_863⟩ : Disjoint K (J \ I') ∧ Disjoint K I ∧ Disjoint K I' := by
    simpa [Finset.disjoint_union_right] using hK
  have hfix : permute_configuration_1 g V = V := funext fun α =>
    PrimeLocalAnalysis.Renaming.reindex_eq_self_of_depends_on (PrimeLocalAnalysis.residue_index_sets_compatible.renaming hex).1
      (Finset.disjoint_union_left.2 ⟨Finset.sdiff_disjoint, h_mem_863⟩) (h_loc_23300 α)
  have h_loc_11213 := h_arg_9680 q V E₀ p h_loc_16118 (fun α => ⟨I', h_loc_23300 α⟩) g
  rw [hfix] at h_loc_11213
  refine ⟨fun α => prime_power_lift_condition_reindex g (E₀ α), h_loc_11213, ?_⟩
  have hJ' : DependsOn (fun ω α => E₀ α ω) ((J ∩ I' ∪ J \ I' : Finset prime_measure_index) : Set prime_measure_index) := by
    rwa [Finset.union_comm, Finset.sdiff_union_inter]
  have h_loc_12285 : Disjoint (J ∩ I') (J \ I' ∪ K) :=
    Finset.disjoint_union_right.2
      ⟨(Finset.disjoint_sdiff_inter J I').symm, (h_mem_863.mono_right Finset.inter_subset_right).symm⟩
  refine PrimeLocalAnalysis.indep_of_disjoint_supports (PrimeLocalAnalysis.residue_index_sets_compatible.depends_on_residue_reindex hex h_loc_12285 hJ')
    (PrimeLocalAnalysis.FiniteSetMeasure.finite_coordinate_projection_depends_on I) ?_
  exact Finset.disjoint_union_left.2
    ⟨h_le_57.symm.mono_left Finset.inter_subset_right, hKI⟩

theorem finite_modular_estimate_of_condition (hW : counting_and_weight_hypotheses) : prime_residue_invariance := by
  obtain ⟨-, -, -, -, -, -, -, h_loc_13884, hAnd, -⟩ := hW
  intro A d n S σ _ _ I F g y e p m m' hS hF
  refine h_loc_13884 S (m + m') (m + m') _ _ (hAnd S m m' _ _ hS hF) le_rfl ?_
  rintro P - ⟨hSP, E, hE, hind⟩
  obtain ⟨w, hw, hd⟩ := hSP E hE
  refine ⟨σ → ZMod ((P : ℕ) ^ n), fun ω α => prime_power_lift_condition_reindex g⁻¹ (E α) ω, g⁻¹ • w, hind, fun h hh => ?_, ?_⟩
  · have hT : prime_power_lift_condition_reindex (g * h * g⁻¹) (fun ω α => E α ω) = fun ω α => E α ω := by
      calc prime_power_lift_condition_reindex (g * h * g⁻¹) (fun ω α => E α ω)
          = prime_power_lift_condition_reindex g (prime_power_lift_condition_reindex h (prime_power_lift_condition_reindex g⁻¹ (fun ω α => E α ω))) := rfl
        _ = prime_power_lift_condition_reindex (g * g⁻¹) (fun ω α => E α ω) := congrArg (prime_power_lift_condition_reindex g) hh
        _ = fun ω α => E α ω := by rw [mul_inv_cancel]; rfl
    calc h • g⁻¹ • w = g⁻¹ • ((g * h * g⁻¹) • w) := by rw [mul_smul, mul_smul, inv_smul_smul]
      _ = g⁻¹ • w := by rw [hw _ fun α => funext fun ω => congrFun (congrFun hT ω) α]
  · have hr : A.map_105 P (g⁻¹ • y) = g⁻¹ • A.map_105 P y := DenseRationalPlaceSystem.residue_map_permute P g⁻¹ y
    rw [hr, _root_.dist_smul]
    exact hd

theorem finite_type_of_prime_residue (hW : counting_and_weight_hypotheses) : algebraic_coordinate_condition_mono := by
  obtain ⟨-, -, -, -, -, -, -, h_loc_13884, -⟩ := hW
  intro A d n S σ _ _ F y e p m e' p' m' hS he hp hm
  refine h_loc_13884 S m m' _ _ hS hm fun P _ hq E hE => ?_
  obtain ⟨w, hw, hd⟩ := hq E ⟨hE.1, hE.2.trans hp⟩
  exact ⟨w, hw, hd.trans he⟩

end ExplicitBounds_1.PrimeConfigurations

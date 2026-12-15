import P.UniformCriterionIffCongruent_M26108
import P.ResidueMeasureTheorem_M77512
import P.PrimePowPos_M84837
import P.WeightedWittMatrixCondition_M49337

noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E
open Ari_102.PrimeLocalAnalysis (exi_114 fin_110)

theorem trace_bound_observable_of_projection {Γ : Type} {E : characteristic_locus → Γ} {I : Finset prime_measure_index} (h : DependsOn E (I : Set prime_measure_index)) : PrimeLocalAnalysis.observable_relation E (fin_110 I) :=
  fun _ _ e => h fun n hn => congrFun e ⟨n, hn⟩

theorem weighted_witt_matrix_condition.reindex_eq_self_of_depends_on {Γ : Type} {E : characteristic_locus → Γ} {I : Finset prime_measure_index} {g : configuration_permutation_subgroup} (k : weighted_witt_matrix_condition I g) (h : DependsOn E (I : Set prime_measure_index)) :
    prime_power_lift_condition_reindex g E = E := funext fun ω => trace_bound_observable_of_projection h _ _ (congrFun k ω)

theorem weighted_witt_matrix_condition.mono {I I' : Finset prime_measure_index} {g : configuration_permutation_subgroup} (k : weighted_witt_matrix_condition I g) (h : I' ⊆ I) : weighted_witt_matrix_condition I' g :=
  k.reindex_eq_self_of_depends_on ((PrimeLocalAnalysis.FiniteMeasureModels.finite_coordinate_projection_depends_on I').mono (Finset.coe_subset.2 h))

theorem weighted_witt_matrix_condition.mul {I : Finset prime_measure_index} {g h : configuration_permutation_subgroup} (k : weighted_witt_matrix_condition I g) (k' : weighted_witt_matrix_condition I h) : weighted_witt_matrix_condition I (g * h) :=
  (congrArg (prime_power_lift_condition_reindex g) k').trans k

theorem weighted_witt_matrix_condition.exi_104 {I : Finset prime_measure_index} {g : configuration_permutation_subgroup} (k : weighted_witt_matrix_condition I g) : weighted_witt_matrix_condition I g⁻¹ :=
  (congrArg (prime_power_lift_condition_reindex g⁻¹) k).symm.trans (funext fun ω => congrArg (fin_110 I) (g.1.symm_apply_apply ω))

theorem finite_field_family_bound_1 : modular_finset_condition_1 := by
  intro Γ E I K K' g hI hK dep exists_coordinate_basis_extension ind
  have generated_algebra_coordinate_derivation := PrimeLocalAnalysis.FiniteMeasureModels.finite_coordinate_projection_depends_on I
  have keep : weighted_witt_matrix_condition I g := PrimeLocalAnalysis.Renaming.reindex_eq_self_of_depends_on (PrimeLocalAnalysis.residue_index_sets_compatible.renaming exists_coordinate_basis_extension).1 hI.symm generated_algebra_coordinate_derivation
  have exists_full_root_presentation : Indep (prime_power_lift_condition_reindex g E) (fin_110 I) := keep ▸ ind.prime_power_lift_condition_reindex g
  have both : DependsOn (exi_114 (prime_power_lift_condition_reindex g E) (fin_110 I)) ((I ∪ K' : Finset prime_measure_index) : Set prime_measure_index) := fun _ _ e =>
    Prod.ext (exists_coordinate_basis_extension.depends_on_residue_reindex hI dep e) (generated_algebra_coordinate_derivation fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_left _ hn)))
  have exists_uniform_weight_relation := PrimeLocalAnalysis.indep_of_disjoint_supports (PrimeLocalAnalysis.FiniteMeasureModels.finite_coordinate_projection_depends_on K) both
    (Finset.disjoint_union_right.2 ⟨(hI.mono_right Finset.subset_union_left).symm, hK.symm⟩)
  refine ⟨keep, (exists_uniform_weight_relation.indep_pair_reassoc exists_full_root_presentation).2.mono (fun _ _ e => e) fun _ _ e => funext fun n => ?_⟩
  rcases Finset.mem_union.1 n.2 with h | h
  exacts [congrFun (congrArg Prod.snd e) ⟨n, h⟩, congrFun (congrArg Prod.fst e) ⟨n, h⟩]

theorem residue_finset_of_base_condition : finite_modular_condition := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_arg_9680, -⟩ := residue_measure_theorem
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
  refine ⟨fun α => prime_power_lift_condition_reindex g (E₀ α), J ∩ I' ∪ K, h_loc_11213, ?_, fun α ω ω' e => congrFun (h_linIndep_45 e) α⟩
  rw [Finset.disjoint_left] at hK h_le_57 ⊢
  intro x hxI hx
  rcases Finset.mem_union.1 hx with hx | hx
  · exact h_le_57 hxI (Finset.mem_inter.1 hx).2
  · exact hK hx (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))

private theorem norm_action_invariant {K : Type} [Field K] (W : NormalizedMeasureAction K) (g : configuration_permutation_subgroup) (z : W.M.F) :
    isi_100 (W.aeval_preserves_congruence g z).exists_maximal_ideal_of_valuation = isi_100 z.exists_maximal_ideal_of_valuation := by
  have e : (W.aeval_preserves_congruence g z).exists_maximal_ideal_of_valuation = W.aeval_preserves_congruence g z.exists_maximal_ideal_of_valuation := by rw [Mri_100.exists_maximal_ideal_of_valuation, W.projection_coloring_invariant]; rfl
  rw [e, MetricCone.isi_100, MetricCone.isi_100, ← (W.isometry_configuration_permutation g).dist_eq z.exists_maximal_ideal_of_valuation 0, W.eventually_bounded_scaled_displacement]

private theorem congruence_norm_le {K : Type} [Field K] (W : NormalizedMeasureAction K) (g : configuration_permutation_subgroup) (z : W.M.F) :
    dist z (W.aeval_preserves_congruence g z) ≤ 2 * isi_100 z.exists_maximal_ideal_of_valuation := by
  have e : dist z (W.aeval_preserves_congruence g z) = dist z.exists_maximal_ideal_of_valuation (W.aeval_preserves_congruence g z.exists_maximal_ideal_of_valuation) := by
    rw [← Mri_100.dist_scalar_action_1 z (W.aeval_preserves_congruence g z) (-z.mul_volume_ball_le_lintegral_of_circle_average)]
    rfl
  have e0 : dist 0 (W.aeval_preserves_congruence g z.exists_maximal_ideal_of_valuation) = isi_100 z.exists_maximal_ideal_of_valuation := by
    rw [← W.eventually_bounded_scaled_displacement g, (W.isometry_configuration_permutation g).dist_eq, dist_comm]
    rfl
  rw [e]
  calc dist z.exists_maximal_ideal_of_valuation (W.aeval_preserves_congruence g z.exists_maximal_ideal_of_valuation) ≤ dist z.exists_maximal_ideal_of_valuation 0 + dist 0 (W.aeval_preserves_congruence g z.exists_maximal_ideal_of_valuation) := dist_triangle _ _ _
    _ = 2 * isi_100 z.exists_maximal_ideal_of_valuation := by rw [e0, two_mul]; rfl

private theorem ideal_norm_eq_1 {A : MaskedCoefficientBounds} (P : A.IntegralFieldRealization) (y : A.M.F) :
    isi_100 (A.map_105 P y).exists_maximal_ideal_of_valuation = isi_100 y.exists_maximal_ideal_of_valuation := by
  change isi_100 ((A.map_105 P y).represents_ultralimit_scalar_action (-(A.map_105 P y).mul_volume_ball_le_lintegral_of_circle_average)) = isi_100 (y.represents_ultralimit_scalar_action (-y.mul_volume_ball_le_lintegral_of_circle_average))
  rw [MaskedCoefficientBounds.residue_map_preserves_invariants, ← MaskedCoefficientBounds.residue_map_commutes_with_scaling, MaskedCoefficientBounds.integrality_test_map_residue]

theorem finite_residue_condition_1 : finite_modular_condition_1 := by
  intro field_condition_of_adjoint_spectrum A n S 𝒜 _ _ F I₀ I g y e p m m' rescaled_level_condition free
  refine (field_condition_of_adjoint_spectrum S).mono ((field_condition_of_adjoint_spectrum S).and rescaled_level_condition free) le_rfl fun P _ ⟨hx, E, hE, Γ, V, hV, fix⟩ => ?_
  obtain ⟨x, hfix, hd⟩ := hx E hE
  have hr : A.map_105 P (g • y) = g • A.map_105 P y := MaskedCoefficientBounds.residue_map_permute P g y
  have hd' : dist (g • A.map_105 P y) (g • x) ≤ e := by rwa [_root_.dist_smul]
  refine ⟨Γ, V, g • x, hV, fun h k e => ?_, fun h _ _ => ?_, hr ▸ hd'⟩
  · have := hfix (g⁻¹ * h * g) fun α =>
      (congrArg (prime_power_lift_condition_reindex g⁻¹) (fix h k e α)).trans (funext fun ω => congrArg (E α) (g.1.symm_apply_apply ω))
    rwa [mul_smul, mul_smul, inv_smul_eq_iff] at this
  · have hz : dist (g • A.map_105 P y) (h • g • A.map_105 P y) ≤ _ := congruence_norm_le (A.exists_residue_specialization P) h (g • A.map_105 P y)
    have hc : isi_100 (g • A.map_105 P y).exists_maximal_ideal_of_valuation = isi_100 y.exists_maximal_ideal_of_valuation := (norm_action_invariant (A.exists_residue_specialization P) g (A.map_105 P y)).trans (ideal_norm_eq_1 P y)
    have h₁ := dist_triangle4 (g • x) (g • A.map_105 P y) (h • g • A.map_105 P y) (h • g • x)
    have h₂ : dist (h • g • A.map_105 P y) (h • g • x) ≤ e := by rwa [_root_.dist_smul]
    rw [dist_comm] at hd'
    linarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets

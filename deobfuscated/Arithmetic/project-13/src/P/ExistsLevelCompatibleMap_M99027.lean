import P.ResidueLiftingOfMeasureAndPrimeResidue_M64945

open scoped BigOperators
noncomputable section
namespace w_arith.E.IntegralZeroSetBounds.InseparableResidueComparison.Indep
open Ari_102 Ari_102.PrimeLocalAnalysis w_arith.E.IntegralZeroSetBounds

def exists_level_compatible_map (I : Finset prime_measure_index) (t : (n : I) → Fin (SizedAtLeastTwo.size (n : prime_measure_index))) (ω : characteristic_locus) : characteristic_locus :=
  fun n => if h : n ∈ I then t ⟨n, h⟩ else ω n

theorem replace_projection_eq_self (I : Finset prime_measure_index) (ω : characteristic_locus) : exists_level_compatible_map I (fin_110 I ω) ω = ω :=
  funext fun n => by
    unfold exists_level_compatible_map
    split_ifs with h
    · rfl
    · rfl

theorem level_map_eq_of_projection {I : Finset prime_measure_index} {t : (n : I) → Fin (SizedAtLeastTwo.size (n : prime_measure_index))} {ω : characteristic_locus}
    (h : fin_110 I ω = t) :
    exists_level_compatible_map I t ω = ω := h ▸ replace_projection_eq_self I ω

theorem depends_on_after_replacement {Γ : Type} {E : characteristic_locus → Γ} {I K : Finset prime_measure_index}
    (hE : DependsOn E ((I ∪ K : Finset prime_measure_index) : Set prime_measure_index))
    (t : (n : I) → Fin (SizedAtLeastTwo.size (n : prime_measure_index))) :
    DependsOn (fun ω => E (exists_level_compatible_map I t ω)) (K : Set prime_measure_index) := by
  intro ω ω' e
  apply hE
  intro n hn
  unfold exists_level_compatible_map
  split_ifs with h
  · rfl
  · exact e n ((Finset.mem_union.1 (Finset.mem_coe.1 hn)).resolve_left h)

theorem projection_fiber_positive (I : Finset prime_measure_index) (t : (n : I) → Fin (SizedAtLeastTwo.size (n : prime_measure_index))) :
    0 < thi_100 (fun ω => fin_110 I ω = t) :=
  FiniteMeasureModels.realization_order_pos ((FiniteMeasureModels.loc_finite_coordinate_projection I).comp (· = t)) (ω := exists_countable_compatible_extension I t)
      (FiniteMeasureModels.projection_extension I t)

theorem finset_bound_holds : residue_lifting_condition_2 := by
  intro Γ E I K K' g h_loc_2580 h_le_7632 h_linIndep_45 hex hind
  classical
  have hIK : Disjoint I K := h_loc_2580.mono_right Finset.subset_union_left
  have h_loc_9987 : prime_power_lift_condition_reindex g (fin_110 I) = fin_110 I :=
    PrimeLocalAnalysis.Renaming.reindex_eq_self_of_depends_on (PrimeLocalAnalysis.residue_index_sets_compatible.renaming hex).1 h_loc_2580.symm
        (FiniteMeasureModels.finite_coordinate_projection_depends_on I)
  have hB : ∀ (b : Γ) (t : (n : I) → Fin (SizedAtLeastTwo.size (n : prime_measure_index))),
      DependsOn (fun ω => E (exists_level_compatible_map I t ω) = b) (K : Set prime_measure_index) := fun b t =>
    FiniteMeasureModels.depends_on_of_observable (depends_on_after_replacement h_linIndep_45 t) (FiniteMeasureModels.observable_relation_comp_1 _ (· = b))
  have h_loc_21411 : ∀ (a : Γ) (t : (n : I) → Fin (SizedAtLeastTwo.size (n : prime_measure_index))),
      DependsOn (prime_power_lift_condition_reindex g fun ω => E (exists_level_compatible_map I t ω) = a) (K' : Set prime_measure_index) := fun a t => by
    have := PrimeLocalAnalysis.residue_index_sets_compatible.depends_on_residue_reindex hex (J := ∅) (Finset.disjoint_empty_left _)
      (Z := fun ω => E (exists_level_compatible_map I t ω) = a) (by rw [Finset.empty_union]; exact hB a t)
    rw [Finset.empty_union] at this
    exact this
  have h_loc_4551 : ∀ t : (n : I) → Fin (SizedAtLeastTwo.size (n : prime_measure_index)),
      DependsOn (fun ω => fin_110 I ω = t) (I : Set prime_measure_index) := fun t =>
    FiniteMeasureModels.depends_on_of_observable (FiniteMeasureModels.finite_coordinate_projection_depends_on I)
        (FiniteMeasureModels.observable_relation_comp_1 _ (· = t))
  have pB : ∀ (b : Γ) (t : (n : I) → Fin (SizedAtLeastTwo.size (n : prime_measure_index))),
      thi_100 (fun ω => E (exists_level_compatible_map I t ω) = b) = thi_100 (fun ω => E ω = b) := fun b t => by
    have h1 : thi_100 (fun ω => E ω = b ∧ fin_110 I ω = t) =
        thi_100 (fun ω => E ω = b) * thi_100 (fun ω => fin_110 I ω = t) :=
      hind.2.2 b t
    have h2 : thi_100 (fun ω => E ω = b ∧ fin_110 I ω = t) =
        thi_100 (fun ω => fin_110 I ω = t) * thi_100 (fun ω => E (exists_level_compatible_map I t ω) = b) := by
      rw [← FiniteMeasureModels.independent_intersection_product (h_loc_4551 t) (hB b t) hIK]
      exact FiniteMeasureModels.frame_matrix_congr fun ω => ⟨fun ⟨e, x⟩ => ⟨x, by rw [level_map_eq_of_projection x]; exact e⟩,
        fun ⟨x, e⟩ => ⟨by rw [level_map_eq_of_projection x] at e; exact e, x⟩⟩
    exact mul_left_cancel₀ (projection_fiber_positive I t).ne' (h2.symm.trans (h1.trans (mul_comm _ _)))
  have triple : ∀ (a b : Γ) (t : (n : I) → Fin (SizedAtLeastTwo.size (n : prime_measure_index))),
      thi_100 (fun ω => fin_110 I ω = t ∧ (prime_power_lift_condition_reindex g E ω = a ∧ E ω = b)) =
        thi_100 (fun ω => fin_110 I ω = t) * (thi_100 (fun ω => E ω = a) * thi_100 (fun ω => E ω = b)) :=
                 fun a b t => by
    have h_loc_11097 : DependsOn (fun ω => E (exists_level_compatible_map I t ω) = b ∧ prime_power_lift_condition_reindex g (fun ω => E (exists_level_compatible_map I t ω) = a) ω)
        ((K ∪ K' : Finset prime_measure_index) : Set prime_measure_index) := fun ω ω' e =>
      congrArg₂ And (hB b t fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_left _ hn)))
        (h_loc_21411 a t fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_right _ hn)))
    have e1 : thi_100 (fun ω => fin_110 I ω = t ∧ (prime_power_lift_condition_reindex g E ω = a ∧ E ω = b)) =
        thi_100 (fun ω => fin_110 I ω = t ∧ (E (exists_level_compatible_map I t ω) = b ∧ prime_power_lift_condition_reindex g (fun ω => E (exists_level_compatible_map I t ω) = a) ω)) := by
      refine FiniteMeasureModels.frame_matrix_congr fun ω => and_congr_right fun x => ?_
      have x' : fin_110 I (g.1.symm ω) = t := (congrFun h_loc_9987 ω).trans x
      have s1 : (prime_power_lift_condition_reindex g E ω = a) ↔ prime_power_lift_condition_reindex g (fun ω => E (exists_level_compatible_map I t ω) = a) ω := by
        show E (g.1.symm ω) = a ↔ E (exists_level_compatible_map I t (g.1.symm ω)) = a
        rw [level_map_eq_of_projection x']
      rw [s1, level_map_eq_of_projection x, and_comm]
    rw [e1, FiniteMeasureModels.independent_intersection_product (h_loc_4551 t) h_loc_11097 h_loc_2580,
      FiniteMeasureModels.independent_intersection_product (hB b t) (h_loc_21411 a t) h_le_7632.symm,
      frame_matrix_reindex_eq g ⟨K, hB a t⟩, pB a t, pB b t, mul_comm (thi_100 fun ω => E ω = b)]
  have h_loc_20694 : ∀ a b : Γ, Loc (fun ω => prime_power_lift_condition_reindex g E ω = a ∧ E ω = b) := fun a b =>
    ((hind.1.prime_power_lift_condition_reindex g).exi_114 hind.1).comp fun x => x.1 = a ∧ x.2 = b
  have mem_and_valuation_lt_one_of_specialization : ∀ a b : Γ, thi_100 (fun ω => prime_power_lift_condition_reindex g E ω = a ∧ E ω = b) =
      thi_100 (fun ω => E ω = a) * thi_100 (fun ω => E ω = b) := fun a b => by
    rw [← FiniteMeasureModels.sum_fiber_measure_eq (FiniteMeasureModels.loc_finite_coordinate_projection I) (h_loc_20694 a b)
        (s := Finset.univ) fun _ _ => Finset.mem_univ _,
      Finset.sum_congr rfl fun t _ => triple a b t, ← Finset.sum_mul,
      FiniteMeasureModels.sum_fiber_measures_eq_one (FiniteMeasureModels.loc_finite_coordinate_projection I) fun _ => Finset.mem_univ _, one_mul]
  have function_subring_on : ∀ a : Γ, thi_100 (fun ω => prime_power_lift_condition_reindex g E ω = a) = thi_100 (fun ω => E ω = a) := fun a =>
    frame_matrix_reindex_eq g (hind.1.comp (· = a))
  refine ⟨⟨hind.1.prime_power_lift_condition_reindex g, hind.1, fun a b => by rw [mem_and_valuation_lt_one_of_specialization, function_subring_on]⟩,
    (hind.1.prime_power_lift_condition_reindex g).exi_114 hind.1, FiniteMeasureModels.loc_finite_coordinate_projection I, fun c t => ?_⟩
  obtain ⟨a, b⟩ := c
  have e2 : thi_100 (fun ω => PrimeLocalAnalysis.exi_114 (prime_power_lift_condition_reindex g E) E ω = (a, b) ∧ fin_110 I ω = t) =
      thi_100 (fun ω => fin_110 I ω = t ∧ (prime_power_lift_condition_reindex g E ω = a ∧ E ω = b)) :=
    FiniteMeasureModels.frame_matrix_congr fun ω => by rw [Prod.ext_iff, and_comm]
  have spe_100 : thi_100 (fun ω => PrimeLocalAnalysis.exi_114 (prime_power_lift_condition_reindex g E) E ω = (a, b)) =
      thi_100 (fun ω => prime_power_lift_condition_reindex g E ω = a ∧ E ω = b) :=
    FiniteMeasureModels.frame_matrix_congr fun ω => Prod.ext_iff
  rw [e2, spe_100, triple, mem_and_valuation_lt_one_of_specialization, mul_comm]

theorem metric_estimate : prime_place_residue_matrix_condition := by
  intro X _ _ _ Γ E w g g' hfix h1 h2
  have l : residue_families_compatible (prime_power_lift_condition_reindex g E) (prime_power_lift_condition_reindex g' E) := fun c =>
    (FiniteMeasureModels.residue_compatible_of_local h1.2.1 g c).trans (FiniteMeasureModels.residue_compatible_of_local h1.2.1 g' c).symm
  obtain ⟨γ, h_loc_14981, h_loc_22332⟩ := FiniteMeasureModels.weight_three_modular_form_comparison (h1.1.exi_114 h1.2.1) (h2.1.exi_114 h2.2.1)
    (FiniteMeasureModels.joint_law_eq_of_uniform_indep h1 h2 l fun _ => rfl)
  have hw : γ • w = w := hfix γ h_loc_22332
  have hk : prime_power_lift_condition_reindex (g'⁻¹ * γ * g) E = E := by
    funext ω
    have := congrFun h_loc_14981 (g'.1 ω)
    show E (g.1.symm (γ.1.symm (g'.1 ω))) = E ω
    refine this.trans ?_
    show E (g'.1.symm (g'.1 ω)) = E ω
    rw [Equiv.symm_apply_apply]
  have hk' : (g'⁻¹ * γ * g) • w = w := hfix _ hk
  have h_le_1456 : γ • (g • w) = g' • w := by
    have := congrArg (g' • ·) hk'
    simpa [mul_smul] using this
  calc dist w (g • w) = dist (γ • w) (γ • (g • w)) := (dist_smul γ w (g • w)).symm
    _ = dist w (g' • w) := by rw [hw, h_le_1456]

theorem residue_lifting_of_measure_and_prime_conditions : residue_lifting_of_measure_and_prime_residue := fun _ _ => finset_bound_holds

theorem finite_family_property_2 : residue_matrix_of_measure_and_prime_residue := fun _ _ => metric_estimate

end w_arith.E.IntegralZeroSetBounds.InseparableResidueComparison.Indep

import P.AlmostSuperadditiveObservable_M38825

noncomputable section
namespace ExplicitBounds_1.PrimeConfigurations
open Ari_102 Ari_102.PrimeLocalAnalysis

private def translate_characteristic_locus (I : Finset prime_measure_index) (t : (n : I) → Fin (SizedAtLeastTwo.size (n : prime_measure_index))) (ω : characteristic_locus) :
    characteristic_locus :=
  fun n => if h : n ∈ I then t ⟨n, h⟩ else ω n

private theorem replace_projection_eq_self_1 {I : Finset prime_measure_index} {t : (n : I) → Fin (SizedAtLeastTwo.size (n : prime_measure_index))}
    {ω : characteristic_locus} (h : fin_110 I ω = t) : translate_characteristic_locus I t ω = ω := by
  subst h
  funext n
  unfold translate_characteristic_locus
  split_ifs <;> rfl

private theorem depends_on_fixed_coordinates {Γ : Type} {E : characteristic_locus → Γ} {I K : Finset prime_measure_index}
    (hE : DependsOn E ((I ∪ K : Finset prime_measure_index) : Set prime_measure_index))
    (t : (n : I) → Fin (SizedAtLeastTwo.size (n : prime_measure_index))) :
    DependsOn (fun ω => E (translate_characteristic_locus I t ω)) (K : Set prime_measure_index) := by
  intro ω ω' e
  apply hE
  intro n hn
  unfold translate_characteristic_locus
  split_ifs with h
  · rfl
  · exact e n ((Finset.mem_union.1 (Finset.mem_coe.1 hn)).resolve_left h)

private theorem projection_fiber_measure_pos (I : Finset prime_measure_index) (t : (n : I) → Fin (SizedAtLeastTwo.size (n : prime_measure_index))) :
    0 < thi_100 (fun ω => fin_110 I ω = t) :=
  FiniteMeasureModels.realization_order_pos ((FiniteMeasureModels.loc_finite_coordinate_projection I).comp (· = t)) (ω := exists_countable_compatible_extension I t)
    (FiniteMeasureModels.projection_extension I t)

theorem finite_index_set_bound : residue_permutation_condition := by
  intro Γ E I K K' g h_loc_2580 h_le_7632 h_linIndep_45 hex hind
  classical
  have hIK : Disjoint I K := h_loc_2580.mono_right Finset.subset_union_left
  have h_loc_6318 : prime_power_lift_condition_reindex g (fin_110 I) = fin_110 I :=
    Renaming.reindex_eq_self_of_depends_on (residue_index_sets_compatible.renaming hex).1 h_loc_2580.symm (FiniteMeasureModels.finite_coordinate_projection_depends_on I)
  have hB : ∀ (b : Γ) (t : (n : I) → Fin (SizedAtLeastTwo.size (n : prime_measure_index))),
      DependsOn (fun ω => E (translate_characteristic_locus I t ω) = b) (K : Set prime_measure_index) := fun b t =>
    FiniteMeasureModels.depends_on_of_observable (depends_on_fixed_coordinates h_linIndep_45 t)
      (FiniteMeasureModels.observable_relation_comp_1 _ (· = b))
  have hgB : ∀ (a : Γ) (t : (n : I) → Fin (SizedAtLeastTwo.size (n : prime_measure_index))),
      DependsOn (prime_power_lift_condition_reindex g fun ω => E (translate_characteristic_locus I t ω) = a) (K' : Set prime_measure_index) := fun a t => by
    simpa using residue_index_sets_compatible.depends_on_residue_reindex hex (J := ∅) (Finset.disjoint_empty_left _)
      (Z := fun ω => E (translate_characteristic_locus I t ω) = a) (by simpa using hB a t)
  have hT : ∀ t : (n : I) → Fin (SizedAtLeastTwo.size (n : prime_measure_index)),
      DependsOn (fun ω => fin_110 I ω = t) (I : Set prime_measure_index) := fun t =>
    FiniteMeasureModels.depends_on_of_observable (FiniteMeasureModels.finite_coordinate_projection_depends_on I)
      (FiniteMeasureModels.observable_relation_comp_1 _ (· = t))
  have pB : ∀ (b : Γ) (t : (n : I) → Fin (SizedAtLeastTwo.size (n : prime_measure_index))),
      thi_100 (fun ω => E (translate_characteristic_locus I t ω) = b) = thi_100 (fun ω => E ω = b) := fun b t => by
    have h : thi_100 (fun ω => E ω = b ∧ fin_110 I ω = t) =
        thi_100 (fun ω => fin_110 I ω = t) * thi_100 (fun ω => E (translate_characteristic_locus I t ω) = b) := by
      rw [← FiniteMeasureModels.independent_intersection_product (hT t) (hB b t) hIK]
      exact FiniteMeasureModels.frame_matrix_congr fun ω =>
        ⟨fun ⟨e, x⟩ => ⟨x, by rwa [replace_projection_eq_self_1 x]⟩,
          fun ⟨x, e⟩ => ⟨by rwa [replace_projection_eq_self_1 x] at e, x⟩⟩
    exact mul_left_cancel₀ (projection_fiber_measure_pos I t).ne'
      (h.symm.trans ((hind.2.2 b t).trans (mul_comm _ _)))
  have triple : ∀ (a b : Γ) (t : (n : I) → Fin (SizedAtLeastTwo.size (n : prime_measure_index))),
      thi_100 (fun ω => fin_110 I ω = t ∧ (prime_power_lift_condition_reindex g E ω = a ∧ E ω = b)) =
        thi_100 (fun ω => fin_110 I ω = t) * (thi_100 (fun ω => E ω = a) * thi_100 (fun ω => E ω = b)) :=
      fun a b t => by
    have hKK' : DependsOn (fun ω => E (translate_characteristic_locus I t ω) = b ∧
        prime_power_lift_condition_reindex g (fun ω => E (translate_characteristic_locus I t ω) = a) ω) ((K ∪ K' : Finset prime_measure_index) : Set prime_measure_index) :=
      fun ω ω' e =>
        congrArg₂ And (hB b t fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_left _ hn)))
          (hgB a t fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_right _ hn)))
    have partial_specialization : thi_100 (fun ω => fin_110 I ω = t ∧ (prime_power_lift_condition_reindex g E ω = a ∧ E ω = b)) =
        thi_100 (fun ω => fin_110 I ω = t ∧
          (E (translate_characteristic_locus I t ω) = b ∧ prime_power_lift_condition_reindex g (fun ω => E (translate_characteristic_locus I t ω) = a) ω)) := by
      refine FiniteMeasureModels.frame_matrix_congr fun ω => and_congr_right fun x => ?_
      have x' : fin_110 I (g.1.symm ω) = t := (congrFun h_loc_6318 ω).trans x
      have hg : (prime_power_lift_condition_reindex g E ω = a) ↔ prime_power_lift_condition_reindex g (fun ω => E (translate_characteristic_locus I t ω) = a) ω := by
        change E (g.1.symm ω) = a ↔ E (translate_characteristic_locus I t (g.1.symm ω)) = a
        rw [replace_projection_eq_self_1 x']
      rw [hg, replace_projection_eq_self_1 x, and_comm]
    rw [partial_specialization, FiniteMeasureModels.independent_intersection_product (hT t) hKK' h_loc_2580,
      FiniteMeasureModels.independent_intersection_product (hB b t) (hgB a t) h_le_7632.symm,
      frame_matrix_reindex_eq g ⟨K, hB a t⟩, pB a t, pB b t, mul_comm (thi_100 fun ω => E ω = b)]
  have mem_and_valuation_lt_one_of_specialization : ∀ a b : Γ, thi_100 (fun ω => prime_power_lift_condition_reindex g E ω = a ∧ E ω = b) =
      thi_100 (fun ω => E ω = a) * thi_100 (fun ω => E ω = b) := fun a b => by
    have h_loc_20694 : Loc (fun ω => prime_power_lift_condition_reindex g E ω = a ∧ E ω = b) :=
      ((hind.1.prime_power_lift_condition_reindex g).exi_114 hind.1).comp fun x => x.1 = a ∧ x.2 = b
    rw [← FiniteMeasureModels.sum_fiber_measure_eq (FiniteMeasureModels.loc_finite_coordinate_projection I) h_loc_20694 (s := Finset.univ)
        fun _ _ => Finset.mem_univ _,
      Finset.sum_congr rfl fun t _ => triple a b t, ← Finset.sum_mul,
      FiniteMeasureModels.sum_fiber_measures_eq_one (FiniteMeasureModels.loc_finite_coordinate_projection I) fun _ => Finset.mem_univ _, one_mul]
  have law : ∀ a : Γ, thi_100 (fun ω => prime_power_lift_condition_reindex g E ω = a) = thi_100 (fun ω => E ω = a) := fun a =>
    frame_matrix_reindex_eq g (hind.1.comp (· = a))
  refine ⟨⟨hind.1.prime_power_lift_condition_reindex g, hind.1, fun a b => by rw [mem_and_valuation_lt_one_of_specialization, law]⟩,
    (hind.1.prime_power_lift_condition_reindex g).exi_114 hind.1, FiniteMeasureModels.loc_finite_coordinate_projection I, fun ⟨a, b⟩ t => ?_⟩
  have h_loc_7251 : thi_100 (fun ω => exi_114 (prime_power_lift_condition_reindex g E) E ω = (a, b) ∧ fin_110 I ω = t) =
      thi_100 (fun ω => fin_110 I ω = t ∧ (prime_power_lift_condition_reindex g E ω = a ∧ E ω = b)) :=
    FiniteMeasureModels.frame_matrix_congr fun ω => by rw [Prod.ext_iff, and_comm]
  have h_le_5631 : thi_100 (fun ω => exi_114 (prime_power_lift_condition_reindex g E) E ω = (a, b)) =
      thi_100 (fun ω => prime_power_lift_condition_reindex g E ω = a ∧ E ω = b) :=
    FiniteMeasureModels.frame_matrix_congr fun ω => Prod.ext_iff
  rw [h_loc_7251, h_le_5631, triple, mem_and_valuation_lt_one_of_specialization, mul_comm]

theorem finite_metric_estimate : residue_mass_condition_1 := by
  intro X _ _ _ Γ E w g g' hfix h1 h2
  have law : residue_families_compatible (prime_power_lift_condition_reindex g E) (prime_power_lift_condition_reindex g' E) := fun c =>
    (FiniteMeasureModels.residue_compatible_of_local h1.2.1 g c).trans (FiniteMeasureModels.residue_compatible_of_local h1.2.1 g' c).symm
  obtain ⟨γ, hγ, h_loc_11785⟩ := FiniteMeasureModels.weight_three_modular_form_comparison (h1.1.exi_114 h1.2.1) (h2.1.exi_114 h2.2.1)
    (FiniteMeasureModels.joint_law_eq_of_uniform_indep h1 h2 law fun _ => rfl)
  have hk : prime_power_lift_condition_reindex (g'⁻¹ * γ * g) E = E := by
    funext ω
    change E (g.1.symm (γ.1.symm (g'.1 ω))) = E ω
    refine (congrFun hγ (g'.1 ω)).trans ?_
    change E (g'.1.symm (g'.1 ω)) = E ω
    rw [Equiv.symm_apply_apply]
  have h_le_1456 : γ • g • w = g' • w := by
    simpa [mul_smul] using congrArg (g' • ·) (hfix _ hk)
  rw [← dist_smul γ w (g • w), hfix γ h_loc_11785, h_le_1456]

end ExplicitBounds_1.PrimeConfigurations

import Mathlib
import P.AdjointRelationOfLocalCoordinates_M22227

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1.GL.PolynomialIdentities_2

noncomputable section

open Filter Topology AnalyticFieldExtensions_1.F AnalyticFieldExtensions_1.GL

theorem eventually_nonempty_special_linear {α : Type} {T : ℕ → ℝ} {S : analytic_index_family α} (hT : cross_ratios_in_subfield T) (hB : ContainsSpecialLinear_1 T S) :
    ∀ᶠ m in IrreducibleChartCriterion, (S m).Nonempty := by
  obtain ⟨η, -, h⟩ := hB
  refine h.mono fun m hm => ?_
  have h1 : 0 < T m ^ η := Real.rpow_pos_of_pos (by linarith [hT.2 m]) η
  have h2 : (0 : ℝ) < ((S m).card : ℝ) := lt_of_lt_of_le h1 hm
  exact Finset.card_pos.mp (by exact_mod_cast h2)

theorem presentation_compatibility_trans {α : Type} {S₁ S₂ S₃ : analytic_index_family α} (h₁ : presentation_transform_compatible S₁ S₂) (h₂ : presentation_transform_compatible S₂ S₃) :
    presentation_transform_compatible S₁ S₃ :=
  fun m => (h₁ m).trans (h₂ m)

theorem specialization_growth_of_compatible {D : ModularDivisibilityData} {T : ℕ → ℝ} {N : ℕ → Fin D.n → ℕ} {S S' : UltrafilterSpecialization D.n 0} {g : projective_image_data D.n}
    (h : specialization_growth_condition_1 D T N S g) (hs : presentation_transform_compatible S' S) : specialization_growth_condition_1 D T N S' g :=
  power_series_condition_restrict h hs

theorem polynomial_bound_of_compatible {n δ : ℕ} {S S' : UltrafilterSpecialization n 0} {g : projective_image_data n} {J : Finset (complex_function_condition_2 n)}
    (h : projective_specialization_condition_2 δ S g J) (hs : presentation_transform_compatible S' S) : projective_specialization_condition_2 δ S' g J :=
  h.mono fun m ⟨G, h1, h2, h3, h4⟩ => ⟨G, h1, h2, h3, fun x hx => h4 x (hs m hx)⟩

theorem projective_specialization_mono {n δ δ' : ℕ} {S : UltrafilterSpecialization n 0} {g : projective_image_data n} {J : Finset (complex_function_condition_2 n)}
    (h : projective_specialization_condition_2 δ S g J) (hd : δ ≤ δ') : projective_specialization_condition_2 δ' S g J :=
  h.mono fun _ ⟨G, h1, h2, h3, h4⟩ => ⟨G, h1, h2, h3.trans hd, h4⟩

theorem finite_property_of_compatible_presentation {n : ℕ} {S S' : UltrafilterSpecialization n 0} {g : projective_image_data n} {J : Finset (complex_function_condition_2 n)}
    (h : finite_specialization_condition_1 S g J) (hs : presentation_transform_compatible S' S) : finite_specialization_condition_1 S' g J := by
  obtain ⟨δ, hδ⟩ := h
  exact ⟨δ, polynomial_bound_of_compatible hδ hs⟩

theorem index_condition_of_compatible {n k : ℕ} {S S' : UltrafilterSpecialization n 0} {g : projective_image_data n} (h : projective_specialization_condition_3 S g k)
    (hs : presentation_transform_compatible S' S) : projective_specialization_condition_3 S' g k := by
  obtain ⟨δ, hδ, blo_104⟩ := h
  exact ⟨δ, hδ, fun J h_mem_999 => polynomial_bound_of_compatible (blo_104 J h_mem_999) hs⟩

theorem polynomial_condition_of_compatible {n : ℕ} {S S' : UltrafilterSpecialization n 0} {g : projective_image_data n}
    {Pm : complex_function_condition_2 n → ℕ → MvPolynomial (complex_function_condition_2 n) ℂ} {complex_block_matrix : Finset (complex_function_condition_2 n)} (h : finite_specialization_condition S g Pm complex_block_matrix)
    (hs : presentation_transform_compatible S' S) : finite_specialization_condition S' g Pm complex_block_matrix :=
  fun j hj => (h j hj).mono fun m hm => ⟨hm.1, fun x hx => hm.2 x (hs m hx)⟩

theorem wronskian_product_bounds_of_compatible {D : ModularDivisibilityData} {T : ℕ → ℝ} {S S' : UltrafilterSpecialization D.n 0} {g : projective_image_data D.n} {I : Finset (Fin D.n)}
    {directional_valuation_bounds exists_continuous_polynomial_divided_difference : ℕ → Fin D.n → ℤ} (h : Wro_100 D T S g I directional_valuation_bounds exists_continuous_polynomial_divided_difference) (hs : presentation_transform_compatible S' S) :
    Wro_100 D T S' g I directional_valuation_bounds exists_continuous_polynomial_divided_difference :=
  ⟨h.1, h.2.1, power_series_condition_restrict h.2.2 hs⟩

theorem not_empty_index_condition {n : ℕ} {T : ℕ → ℝ} {S : UltrafilterSpecialization n 0} {g : projective_image_data n} (hT : cross_ratios_in_subfield T) (hB : ContainsSpecialLinear_1 T S)
    (h : finite_specialization_condition_1 S g ∅) : False := by
  obtain ⟨δ, hδ⟩ := h
  obtain ⟨m, ⟨G, hne_106, h_loc_10308, -, h_loc_3456⟩, ⟨x, hx⟩⟩ := (hδ.and (eventually_nonempty_special_linear hT hB)).exists
  have hC : G = MvPolynomial.C (G.coeff 0) :=
    MvPolynomial.vars_eq_empty_iff_eq_C.mp (Finset.subset_empty.mp h_loc_10308)
  have hz := h_loc_3456 x hx
  rw [hC, MvPolynomial.eval_C] at hz
  apply hne_106
  rw [hC, hz, map_zero]

theorem analytic_family_polynomial_criterion : AnalyticFieldExtensions_1.GL.projective_growth_of_affine_relations := by
  intro exists_ring_maps_with_nilpotent_images polynomial_bound_of_joint_filtration pf pc h_arg_8983 h_arg_11989 h_arg_10726 h_arg_12843 n1 polynomial_bound_by_sixth_power lift_compatibility_of_intertwining h_arg_11662 h_arg_8321 level_subgroup_of_matrix_and_polynomial h_le_1435 h_arg_11917 h_le_1320 h_loc_17596 h_arg_10708 D T N S g k complex_block_matrix hT hR hB hK hk
  subst hk
  classical
  obtain ⟨S1, hs1, hB1, hc1⟩ := h_le_1320 pf D T N S g complex_block_matrix.card complex_block_matrix hT hR hB hK rfl
  have hR1 := specialization_growth_of_compatible hR hs1
  rcases hc1 with hrel | ⟨Pm, δ, hδ, exists_weighted_homogeneous_monic_relation, h_mem_816, hlc⟩
  · refine ⟨S1, hs1, hB1, ?_, Or.inl hrel⟩
    rcases Nat.eq_zero_or_pos complex_block_matrix.card with h0 | h0
    · exfalso
      rw [Finset.card_eq_zero] at h0
      subst h0
      exact not_empty_index_condition hT hB1 hrel
    · exact h0
  obtain ⟨paired_coordinate_locus_1, Ti, det_eq_weight_two_minor, submodule_independence, hTi, h_arg_10152⟩ := h_arg_11989 pf D T N S1 g hT hR1 hB1
  have h_le_389 := specialization_growth_of_compatible hR1 det_eq_weight_two_minor
  have nor_101 := h_arg_10726 D T N paired_coordinate_locus_1 g Ti hT h_le_389 hTi h_arg_10152
  obtain ⟨I, hI⟩ : ∃ I : Finset (Fin D.n), ∀ i, i ∈ I ↔ D.a i ∈ Ti :=
    ⟨Finset.univ.filter (fun i => D.a i ∈ Ti), fun i => by simp⟩
  have hI2 : power_series_evaluation_condition paired_coordinate_locus_1 (fun m x => ∀ i ∈ I,
      g m x i 1 0 = 0 ∧ g m x i 0 0 * g m x i 1 1 = (N m i : ℤ)) :=
    power_series_evaluation_condition_mono nor_101 fun m x hx i hi => (hx i).1 ((hI i).mp hi)
  obtain ⟨TypeARootRelations, directional_valuation_bounds, exists_continuous_polynomial_divided_difference, h_le_7763, finite_module_eq, h_arg_9272⟩ := h_arg_12843 pf pc h_arg_8983 D T N paired_coordinate_locus_1 g I hT h_le_389 submodule_independence hI2
  have h_loc_21996 := specialization_growth_of_compatible h_le_389 h_le_7763
  have h_loc_6908 : Wro_100 D T TypeARootRelations g I directional_valuation_bounds exists_continuous_polynomial_divided_difference := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rw [hI, hI, D.idempotent_1 i]
    · rw [Finset.disjoint_left]
      intro i h_loc_22587 lie_filtration_index
      have h_mem_2404 : D.a i ∈ adjoint_relation_of_local_coordinates D := hTi ((hI i).mp h_loc_22587)
      obtain ⟨m, hm, ⟨x, hx⟩⟩ := (h_le_389.and (eventually_nonempty_special_linear hT submodule_independence)).exists
      have hz := (hm x hx).1.2.2.2 i
      have hai : D.a i = i := (hz.2.2.2.2.2 lie_filtration_index).1
      have hn := (Finset.mem_filter.mp h_mem_2404).2.2
      rw [hai] at hn
      exact hn lie_filtration_index
    · refine ((power_series_condition_restrict nor_101 h_le_7763).and h_arg_9272).mono fun m hm x hx i => ⟨fun hi => ?_, fun hi => ?_⟩
      · exact ⟨((hm.1 x hx i).1 ((hI i).mp hi)).1, (hm.2 x hx i hi).1, (hm.2 x hx i hi).2⟩
      · exact (hm.1 x hx i).2 (fun h => hi ((hI i).mpr h))
  obtain ⟨binary_relation_polynomials, h_le_1065, finsupp_identity, h_le_5598⟩ := n1 D.n T TypeARootRelations finite_module_eq
  have h_le_7490 := specialization_growth_of_compatible h_loc_21996 h_le_1065
  obtain ⟨obs_100, h_le_6222, matrix_submodule_bound, trace_nondegenerate⟩ := polynomial_bound_by_sixth_power pf D T N binary_relation_polynomials g hT h_le_7490 finsupp_identity h_le_5598
  have h_loc_20317 := specialization_growth_of_compatible h_le_7490 h_le_6222
  have h_loc_17350 : analytic_scale_condition T obs_100 := analytic_condition_of_special_linear h_le_5598 h_le_6222 matrix_submodule_bound
  have h_loc_3131 : Loc T obs_100 = Loc T binary_relation_polynomials := h_le_5598 obs_100 h_le_6222 matrix_submodule_bound
  have h_loc_19666 := wronskian_product_bounds_of_compatible h_loc_6908 (presentation_compatibility_trans h_le_6222 h_le_1065)
  have h_loc_23166 : presentation_transform_compatible obs_100 S1 := presentation_compatibility_trans h_le_6222 (presentation_compatibility_trans h_le_1065 (presentation_compatibility_trans h_le_7763 det_eq_weight_two_minor))
  obtain ⟨DominatesAckermann, DifferentialGeneratingSystem, h_lt_1280, h_loc_13110, hF⟩ := lift_compatibility_of_intertwining pf pc D T N obs_100 g I directional_valuation_bounds exists_continuous_polynomial_divided_difference hT h_loc_20317 matrix_submodule_bound h_loc_19666
    (fun j hj => trace_nondegenerate j (by rwa [h_loc_3131] at hj)) Pm δ exists_weighted_homogeneous_monic_relation (fun e => power_series_condition_restrict (h_mem_816 e) h_loc_23166)
  have h_loc_13756 := specialization_growth_of_compatible h_loc_20317 h_lt_1280
  have h_loc_25104 : presentation_transform_compatible DominatesAckermann S1 := presentation_compatibility_trans h_lt_1280 h_loc_23166
  have h_loc_20564 : presentation_transform_compatible DominatesAckermann S := presentation_compatibility_trans h_loc_25104 hs1
  let h_loc_19206 : Fin complex_block_matrix.card → complex_function_condition_2 D.n := fun i => ((complex_block_matrix.equivFin.symm i : complex_block_matrix) : complex_function_condition_2 D.n)
  have hJi : Function.Injective h_loc_19206 := Subtype.val_injective.comp complex_block_matrix.equivFin.symm.injective
  have h_loc_14788 : Finset.univ.image h_loc_19206 = complex_block_matrix := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (complex_block_matrix.equivFin.symm i).2
    · intro he
      exact ⟨complex_block_matrix.equivFin ⟨e, he⟩, by simp [h_loc_19206]⟩
  have h_loc_24886 : finite_specialization_condition DominatesAckermann g Pm (Finset.univ.image h_loc_19206) := by
    rw [h_loc_14788]
    exact polynomial_condition_of_compatible hlc h_loc_25104
  obtain ⟨h_loc_11024, hInt, positive_matrix_family_data⟩ := h_arg_11662 D T N DominatesAckermann g (Loc T obs_100) Pm DifferentialGeneratingSystem hT hF
  obtain ⟨S', hs', hB', hex⟩ := exists_ring_maps_with_nilpotent_images DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ DifferentialGeneratingSystem.nonarchimedean_sum_le_one_mul DifferentialGeneratingSystem.order_1 complex_block_matrix.card T hT.1 (DifferentialGeneratingSystem.induced_specialization DominatesAckermann) (h_loc_11024 h_loc_13110)
    hF.base DifferentialGeneratingSystem.f hF.analytic_generator_condition_1 hF.zero_locus_evaluation DifferentialGeneratingSystem.h hF.length_lower_bound (DifferentialGeneratingSystem.eg ∘ h_loc_19206) (hF.generator_injective.comp hJi)
    (hInt complex_block_matrix.card h_loc_19206)
  obtain ⟨hps, h_monic_25⟩ := positive_matrix_family_data S' hs' hB'
  have hpS : presentation_transform_compatible (DifferentialGeneratingSystem.pull DominatesAckermann S') S := presentation_compatibility_trans hps h_loc_20564
  have hmax : ∀ v, v ∈ Loc T (DifferentialGeneratingSystem.pull DominatesAckermann S') → v ∉ Loc T obs_100 → False := by
    intro v wed_100 h_loc_21870
    rw [h_loc_17350 _ (presentation_compatibility_trans hps h_lt_1280) h_monic_25] at wed_100
    exact h_loc_21870 wed_100
  rcases hex with hw | ⟨val_151, hrel⟩ | ⟨hlo_200, level_ne_one, nonvanishing_on_closed_ball_of_frequently⟩ | h4 | ⟨val_151, h5⟩
  ·
    obtain ⟨v, h_loc_21870, wed_100⟩ := h_arg_8321 D T N DominatesAckermann g (Loc T obs_100) Pm DifferentialGeneratingSystem hT hF S' hs' hw
    exact (hmax v wed_100 h_loc_21870).elim
  ·
    refine ⟨DifferentialGeneratingSystem.pull DominatesAckermann S', hpS, h_monic_25, val_151, Or.inl ?_⟩
    have h2 := h_loc_17596 D T N DominatesAckermann g (Loc T obs_100) Pm DifferentialGeneratingSystem hT hF complex_block_matrix.card h_loc_19206 hJi S' hs' hrel
    rwa [h_loc_14788] at h2
  ·
    obtain ⟨v, h_loc_21870, wed_100⟩ := h_arg_10708 D T N DominatesAckermann g (Loc T obs_100) Pm DifferentialGeneratingSystem hT hF level_ne_one.symm hlo_200 S' hs' nonvanishing_on_closed_ball_of_frequently
    exact (hmax v wed_100 h_loc_21870).elim
  ·
    exact (h_le_1435 level_subgroup_of_matrix_and_polynomial D T N DominatesAckermann g (Loc T obs_100) Pm DifferentialGeneratingSystem complex_block_matrix.card h_loc_19206 hT h_loc_13756 hF h_loc_24886 S' hs' hB' h4).elim
  ·
    obtain ⟨S'', g', hs'', h_le_8646, hR'', hC''⟩ := h_arg_11917 polynomial_bound_of_joint_filtration level_subgroup_of_matrix_and_polynomial pf D T N DominatesAckermann g (Loc T obs_100) Pm DifferentialGeneratingSystem complex_block_matrix.card
      h_loc_19206 δ val_151 hJi hT h_loc_13756 hF h_loc_24886 hδ exists_weighted_homogeneous_monic_relation S' hs' hB' h5
    exact ⟨S'', presentation_compatibility_trans hs'' hpS, h_le_8646, val_151, Or.inr ⟨g', hR'', hC''⟩⟩

theorem general_linear_analytic_polynomial : AnalyticFieldExtensions_1.GL.projective_growth_of_affine_relations := analytic_family_polynomial_criterion

theorem exponential_coordinate_list_holds : AnalyticFieldExtensions_1.GL.exponential_coordinate_list := by
  intro hL D T N S g hT hR hB
  classical
  have h0 : ∀ (S : UltrafilterSpecialization D.n 0) (g : projective_image_data D.n), specialization_growth_condition_1 D T N S g → ContainsSpecialLinear_1 T S → projective_specialization_condition_3 S g 0 → False := by
    intro S g hR hB hK
    obtain ⟨_, _, _, h1, _⟩ := hL D T N S g 0 ∅ hT hR hB hK Finset.card_empty
    omega
  have key : ∀ (k : ℕ) (S : UltrafilterSpecialization D.n 0) (g : projective_image_data D.n), specialization_growth_condition_1 D T N S g → ContainsSpecialLinear_1 T S →
      projective_specialization_condition_3 S g k → False := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      intro S g hR hB hK
      have step : ∀ 𝒥 : Finset (Finset (complex_function_condition_2 D.n)), (∀ J ∈ 𝒥, J.card = k + 1) →
          ∃ (S' : UltrafilterSpecialization D.n 0) (δ : ℕ), presentation_transform_compatible S' S ∧ ContainsSpecialLinear_1 T S' ∧ 1 ≤ δ ∧
            ∀ J ∈ 𝒥, projective_specialization_condition_2 δ S' g J := by
        intro 𝒥
        refine Finset.induction_on 𝒥 ?_ ?_
        · intro _
          exact ⟨S, 1, presentation_transform_compatible_refl S, hB, le_rfl, by simp⟩
        · intro J h_arg_12912 _ ih2 hc
          obtain ⟨S1, h_le_8259, hs1, hB1, hδ1, hr1⟩ :=
            ih2 (fun J' hJ' => hc J' (Finset.mem_insert_of_mem hJ'))
          obtain ⟨paired_coordinate_locus_1, det_eq_weight_two_minor, submodule_independence, -, exists_linear_derivation_matrix⟩ := hL D T N S1 g (k + 1) J hT (specialization_growth_of_compatible hR hs1) hB1
            (index_condition_of_compatible hK hs1) (hc J (Finset.mem_insert_self J h_arg_12912))
          rcases exists_linear_derivation_matrix with ⟨directional_and_weierstrass_derivations, hrel⟩ | ⟨g', hR', hC'⟩
          · refine ⟨paired_coordinate_locus_1, max h_le_8259 directional_and_weierstrass_derivations, presentation_compatibility_trans det_eq_weight_two_minor hs1, submodule_independence, le_max_of_le_left hδ1, ?_⟩
            intro J' hJ'
            rcases Finset.mem_insert.mp hJ' with rfl | hJ'
            · exact projective_specialization_mono hrel (le_max_right _ _)
            · exact projective_specialization_mono (polynomial_bound_of_compatible (hr1 J' hJ') det_eq_weight_two_minor) (le_max_left _ _)
          · exact (h0 paired_coordinate_locus_1 g' hR' submodule_independence (analytic_continuity_criterion_1 _ paired_coordinate_locus_1 g' hC')).elim
      obtain ⟨S', δ, hs', hB', hδ, hr⟩ := step (Finset.univ.powersetCard (k + 1))
        (fun J blo_104 => (Finset.mem_powersetCard.mp blo_104).2)
      exact ih S' g (specialization_growth_of_compatible hR hs') hB'
        ⟨δ, hδ, fun J blo_104 => hr J (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, blo_104⟩)⟩
  exact key (4 * D.n) S g hR hB (projective_image_card_condition S g)

end

end AnalyticFieldExtensions_1.GL.PolynomialIdentities_2

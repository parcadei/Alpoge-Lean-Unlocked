import Mathlib
import P.ExistsIntermediateFieldWithIndepGenera_M07519
import P.IsAlgebraicOfSubset_M12003

set_option autoImplicit false

namespace SiegelGeometry.F

open MvPolynomial SiegelGeometry.CountableSubfields

private theorem complex_point_set_mono_2 {A κ : Type} (θ : A → κ → ℂ) {K K' : Set ℂ} (h : K ⊆ K') :
    complex_point_set θ K ⊆ complex_point_set θ K' := by
  rintro f ⟨k, P, hP, hc, rfl⟩
  exact ⟨k, P, hP, fun m => h (hc m), rfl⟩

private theorem closed_mono_coefficients {A : Type} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)} (h : 𝓕 ⊆ 𝓕') {W : Set A}
    (hW : Closed_1 X 𝓕 W) : Closed_1 X 𝓕' W := by
  obtain ⟨T, hT, rfl⟩ := hW
  exact ⟨T, hT.trans h, rfl⟩

private theorem closed_subset_domain {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {W : Set A}
    (h : Closed_1 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun τ hτ => hτ.1

private theorem closed_coordinate_ratio_locus {A κ : Type} (X : Set A) (θ : A → κ → ℂ) (E : Subfield ℂ) {V : Set A}
    (hV : Closed_1 X (complex_point_set θ E) V) (c₀ : κ) {w : ℕ} (j : Fin w → κ) (t : Fin w → ℂ)
    (ht : ∀ i, t i ∈ E) : Closed_1 X (complex_point_set θ E) {τ ∈ V | ∀ i, θ τ (j i) = t i * θ τ c₀} := by
  classical
  obtain ⟨T, hT, rfl⟩ := hV
  refine ⟨T ∪ Set.range (fun i τ => eval (θ τ) (MvPolynomial.X (j i) - C (t i) * MvPolynomial.X c₀)), ?_, ?_⟩
  · rintro f (hf | ⟨i, rfl⟩)
    · exact hT hf
    · refine ⟨1, MvPolynomial.X (j i) - C (t i) * MvPolynomial.X c₀, (isHomogeneous_X ℂ _).sub (isHomogeneous_C_mul_X _ _),
        fun m => ?_, rfl⟩
      rw [coeff_sub, coeff_C_mul, coeff_X, coeff_X]
      refine E.sub_mem ?_ (E.mul_mem (ht i) ?_) <;> split_ifs
      all_goals first | exact E.one_mem | exact E.zero_mem
  · ext τ
    constructor
    · rintro ⟨⟨hX, hf⟩, hj⟩
      refine ⟨hX, ?_⟩
      rintro f (h_loc_21738 | ⟨i, rfl⟩)
      · exact hf f h_loc_21738
      · simp [hj i]
    · rintro ⟨hX, hf⟩
      refine ⟨⟨hX, fun f h_loc_21738 => hf f (Or.inl h_loc_21738)⟩, fun i => ?_⟩
      have h := hf _ (Or.inr ⟨i, rfl⟩)
      simpa [sub_eq_zero] using h

end SiegelGeometry.F

open SiegelGeometry.F SiegelGeometry.CountableSubfields in
theorem SiegelGeometry.F.exists_embedding_of_height_bounds : SiegelGeometry.F.zilber_pink_height_bound_13 → SiegelGeometry.F.complex_automorphism_orbit_laws → SiegelGeometry.F.exists_symplectic_action_with_shift → SiegelGeometry.F.coordinate_field → SiegelGeometry.F.projective_image_homogenization_principle → SiegelGeometry.F.zilber_pink_height_conjecture → SiegelGeometry.F.prime_level_subgroup_1 → SiegelGeometry.F.BinaryPolynomial_1 → SiegelGeometry.F.finite_place_chordal_distance_properties → SiegelGeometry.F.height_condition_finitely_generated_subfield → SiegelGeometry.F.exists_embedding_of_dvd_discr → SiegelGeometry.F.is_admissible_complex_tuple → SiegelGeometry.F.zilber_pink_height_condition := by
  intro h_loc_3911 h_loc_103 hN1 _ _ h_loc_5254 h_loc_1336 hP2 h_loc_4302 h_le_3288 h_loc_11658 h_loc_6995 A κ _ X θ 𝒯 is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ hM hSp h_loc_16694 h_loc_12139 V hV
  classical
  have hN := hN1 A X (exists_valuation_comparison_family θ) (h_loc_5254 A κ X θ 𝒯 hM).1
  have h_loc_5102 : ideal_locus_condition θ Alg_100 X := (hSp.sub X hSp.top).2
  obtain ⟨s, h_le_1103⟩ := ((h_loc_1336 A κ X θ).1 V hV.1).1
  set E₀ : Subfield ℂ := Subfield.closure ((insert ζ s : Finset ℂ) : Set ℂ) with h_loc_16118
  have : Countable E₀ := countable_subfield_closure_finset _
  set K : Subfield ℂ := (algebraicClosure E₀ ℂ).toSubfield with h_loc_10744
  have hKc : Countable K := countable_algebraic_closure_1 E₀
  have h_loc_24177 : IsAlgClosed K := is_alg_closed_relative_closure_1 E₀
  have h_mem_2000 : ∀ k ∈ K, IsAlgebraic E₀ k := fun k hk => mem_algebraicClosure_iff.1 hk
  have h_loc_2483 : (E₀ : Set ℂ) ⊆ K := fun x hx =>
    mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, hx⟩ : E₀))
  have h_loc_2543 : (Subfield.closure (s : Set ℂ) : Set ℂ) ⊆ E₀ :=
    Subfield.closure_mono (Finset.coe_subset.2 (Finset.subset_insert _ _))
  have h_mem_989 : ζ ∈ K := h_loc_2483 (Subfield.subset_closure (by simp))
  have h_loc_11317 : ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ K, σ y = y) → σ ζ = ζ := fun σ h => h ζ h_mem_989
  have hVK : Closed_1 X (complex_point_set θ K) V := closed_mono_coefficients (complex_point_set_mono_2 θ (h_loc_2543.trans h_loc_2483)) h_le_1103
  have h_loc_22766 : (K : Set ℂ).Countable := Set.countable_coe_iff.mp hKc
  have h_loc_10715 := fun p hp => (h_loc_4302 A κ X θ 𝒯 is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ hM hSp).2.1 K h_loc_24177 p hp
  have h_loc_16505 := (hP2 A κ X θ 𝒯 hM).2 h_loc_5102 K h_loc_24177
  have h_mem_1415 : ∀ p ∈ X, p ∈ exists_column_choice_for_det_product X θ K p := fun p hp => ⟨hp, fun _ _ h => h⟩
  have h_subset_77 : ∀ p ∈ V, exists_column_choice_for_det_product X θ K p ⊆ V := by
    intro p hp τ hτ
    obtain ⟨T, hT, h_mem_1980⟩ := hVK
    rw [h_mem_1980] at hp ⊢
    exact ⟨hτ.1, fun f hf => hτ.2 f (hT hf) (hp.2 f hf)⟩
  have hloc : ∀ W, domain_pair_condition X (exists_valuation_comparison_family θ) is_subalgebra_orbit_image V W → ∃ p ∈ W, exists_column_choice_for_det_product X θ K p = W := by
    intro W hW
    obtain ⟨p, hpW, h_loc_20003⟩ := (hP2 A κ X θ 𝒯 hM).1 W K hW.1 h_loc_22766
    have hpX : p ∈ X := closed_subset_domain hW.1.1 hpW
    refine ⟨p, hpW, ?_⟩
    by_contra eva_108
    have hlt : W ⊂ exists_column_choice_for_det_product X θ K p := lt_of_le_of_ne h_loc_20003 (Ne.symm eva_108)
    have h1 := hW.2.2 _ (h_loc_16505 p hpX).1 hlt (h_subset_77 p (hW.2.1 hpW))
    have h2 := (h_loc_10715 p hpX).2 W hpW h_loc_20003
    have h3 := (h_loc_10715 p hpX).2 _ (h_mem_1415 p hpX) subset_rfl
    have h4 := (hN.2.2.2.2 W hW.1).2 _ (h_loc_16505 p hpX).1 hlt
    rw [h2, h3] at h1
    omega
  choose tt h_loc_16547 using (h_loc_3911 K hKc).2
  let adjoin_complex_parameters : ℕ → Subfield ℂ := fun w =>
    Subfield.closure ((insert ζ s ∪ Finset.univ.image (tt w) : Finset ℂ) : Set ℂ)
  have h_le_7535 : ∀ w, E₀ ≤ adjoin_complex_parameters w := fun w =>
    Subfield.closure_mono (Finset.coe_subset.2 Finset.subset_union_left)
  have h_mem_1265 : ∀ w i, tt w i ∈ adjoin_complex_parameters w := fun w i => Subfield.subset_closure (by simp)
  let linear_projection_condition : (w : ℕ) → κ → (Fin w → κ) → Set A := fun w c₀ j =>
    {τ ∈ V | ∀ i, θ τ (j i) = tt w i * θ τ c₀}
  let Fs : (w : ℕ) → κ → (Fin w → κ) → Set (Set A) := fun w c₀ j =>
    {S | ∃ p ∈ linear_projection_condition w c₀ j, (∀ c₀ c, IsAlgebraic (adjoin_complex_parameters w) (exists_intermediate_field_with_indep_generators θ c₀ p c)) ∧
      ¬ theta_locus_at X θ sp (linear_projection_condition w c₀ j) p ∧ S = sp p}
  let 𝒬 : Set (Set A) := ⋃ w ∈ Set.Iic (dim X (exists_valuation_comparison_family θ) X), ⋃ c₀ : κ, ⋃ j : Fin w → κ,
    ⋃ S ∈ Fs w c₀ j, {Y | Maximal (fun Y => matrix_domain_condition X (exists_valuation_comparison_family θ) Y ∧ Y ⊆ V ∩ S) Y}
  have hfin : 𝒬.Finite := by
    refine (Set.finite_Iic _).biUnion fun w _ => ?_
    refine Set.finite_iUnion fun c₀ => Set.finite_iUnion fun j => ?_
    refine Set.Finite.biUnion ?_ fun S hS => ?_
    · exact h_loc_11658 A κ X θ 𝒯 is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ hM hSp h_loc_12139 (adjoin_complex_parameters w) (countable_subfield_closure_finset _)
        (Subfield.subset_closure (by simp)) (h_le_3288 A κ X θ 𝒯 is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ hM hSp h_loc_16694 _) (linear_projection_condition w c₀ j)
        (closed_coordinate_ratio_locus X θ (adjoin_complex_parameters w) (closed_mono_coefficients (complex_point_set_mono_2 θ (h_loc_2543.trans (h_le_7535 w))) h_le_1103) c₀ j
          (tt w) (h_mem_1265 w))
    · obtain ⟨p, hp, -, -, rfl⟩ := hS
      have hpX : p ∈ X := closed_subset_domain hV.1 hp.1
      exact (hN.2.1 _ (hN.1 _ _ hV.1 (hSp.sub _ (hSp.least p hpX).1.1).1.1)).1
  refine hfin.subset fun W hW => ?_
  obtain ⟨p, hpW, h_loc_22661⟩ := hloc W hW
  have hpX : p ∈ X := closed_subset_domain hW.1.1 hpW
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, θ p c₀ ≠ 0 := by
    by_contra h
    exact hM.ne p hpX (funext fun c => not_not.1 fun hc => h ⟨c, hc⟩)
  obtain ⟨j, hj⟩ := ((h_loc_16505 p hpX).2 c₀ hc₀).2 (dim X (exists_valuation_comparison_family θ) W) |>.1 (by rw [h_loc_22661])
  obtain ⟨σ, h_loc_20373, h_loc_20095⟩ := (h_loc_103 K hKc).1 _ (exists_intermediate_field_with_indep_generators θ c₀ p ∘ j) (tt _) hj (h_loc_16547 _)
  obtain ⟨p', hconj, -⟩ := hSp.exists_independent_descent σ (h_loc_11317 σ h_loc_20373) p hpX
  have h_mem_1206 : p' ∈ X := hconj.2.1
  obtain ⟨a, ha, to_homogeneous_elimination_data⟩ := hconj.2.2
  have hθ : ∀ c, θ p' c = a * σ (θ p c) := fun c => by simpa using congrFun to_homogeneous_elimination_data c
  have h_loc_17017 : θ p' c₀ ≠ 0 := by rw [hθ]; exact mul_ne_zero ha ((map_ne_zero σ).2 hc₀)
  have log_height_rat_cast_le_1 : ∀ c, exists_intermediate_field_with_indep_generators θ c₀ p' c = σ (exists_intermediate_field_with_indep_generators θ c₀ p c) := fun c => by
    simp only [exists_intermediate_field_with_indep_generators, hθ, map_div₀]
    exact mul_div_mul_left _ _ ha
  have hti : ∀ i, exists_intermediate_field_with_indep_generators θ c₀ p' (j i) = tt (dim X (exists_valuation_comparison_family θ) W) i := fun i => by
    rw [log_height_rat_cast_le_1]; exact h_loc_20095 i
  have h_loc_614 : exists_column_choice_for_det_product X θ K p' = W := by
    rw [((h_loc_4302 A κ X θ 𝒯 is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ hM hSp).2.2 σ (h_loc_11317 σ h_loc_20373)).2 p p' hconj |>.2 K h_loc_20373 |>.1, h_loc_22661]
  have h_mem_7 : p' ∈ W := h_loc_614 ▸ h_mem_1415 p' h_mem_1206
  have h_loc_18270 : ∀ W' : Set A, exists_column_choice_for_det_product X θ K p' = W' → domain_pair_condition X (exists_valuation_comparison_family θ) is_subalgebra_orbit_image V W' →
      ∀ j' : Fin (dim X (exists_valuation_comparison_family θ) W') → κ, AlgebraicIndependent K (exists_intermediate_field_with_indep_generators θ c₀ p' ∘ j') →
      ¬ theta_locus_at X θ sp {τ ∈ V | ∀ i, θ τ (j' i) = exists_intermediate_field_with_indep_generators θ c₀ p' (j' i) * θ τ c₀} p' := by
    rintro W' rfl h_loc_20420 j' hj'
    exact h_loc_6995 A κ X θ 𝒯 is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ hM hSp K hKc h_loc_24177 V hVK p' h_mem_1206 h_loc_20420 c₀ j' h_loc_17017 hj'
  have hind : AlgebraicIndependent K (exists_intermediate_field_with_indep_generators θ c₀ p' ∘ j) := by
    have : exists_intermediate_field_with_indep_generators θ c₀ p' ∘ j = tt _ := funext hti
    rw [this]; exact h_loc_16547 _
  have hnj := h_loc_18270 W h_loc_614 hW j hind
  simp only [hti] at hnj
  have h_mem_954 : ∀ c, exists_intermediate_field_with_indep_generators θ c₀ p' c ∈ algebraicClosure (adjoin_complex_parameters (dim X (exists_valuation_comparison_family θ) W)) ℂ := by
    intro c
    refine mem_algebraic_closure_of_dependent (tt _)
      (fun k hk => is_algebraic_of_subset (h_le_7535 _) (h_mem_2000 k hk)) (h_mem_1265 _) (h_loc_16547 _) _ fun hi => ?_
    have hle := ((h_loc_16505 p' h_mem_1206).2 c₀ h_loc_17017).2 (dim X (exists_valuation_comparison_family θ) W + 1) |>.2
      ⟨Fin.cons c j, by rw [Fin.comp_cons, show exists_intermediate_field_with_indep_generators θ c₀ p' ∘ j = tt _ from funext hti]; exact hi⟩
    rw [h_loc_614] at hle
    omega
  have halg : ∀ c₁ c, IsAlgebraic (adjoin_complex_parameters (dim X (exists_valuation_comparison_family θ) W)) (exists_intermediate_field_with_indep_generators θ c₁ p' c) := by
    intro c₁ c
    have : exists_intermediate_field_with_indep_generators θ c₁ p' c = exists_intermediate_field_with_indep_generators θ c₀ p' c / exists_intermediate_field_with_indep_generators θ c₀ p' c₁ :=
      (div_div_div_cancel_right₀ h_loc_17017 _ _).symm
    rw [this]
    exact mem_algebraicClosure_iff.1 (div_mem (h_mem_954 c) (h_mem_954 c₁))
  have h_mem_849 : p' ∈ linear_projection_condition (dim X (exists_valuation_comparison_family θ) W) c₀ j := by
    refine ⟨hW.2.1 h_mem_7, fun i => ?_⟩
    rw [← hti i]
    exact (div_mul_cancel₀ _ h_loc_17017).symm
  have h_mem_1565 : sp p' ∈ Fs (dim X (exists_valuation_comparison_family θ) W) c₀ j := ⟨p', h_mem_849, halg, hnj, rfl⟩
  have h_loc_8291 : W ⊆ sp p' := by rw [← h_loc_614]; exact (h_loc_10715 p' h_mem_1206).1
  have h_loc_7759 := (h_loc_10715 p' h_mem_1206).2 W h_mem_7 (by rw [h_loc_614])
  have hmax : Maximal (fun Y => matrix_domain_condition X (exists_valuation_comparison_family θ) Y ∧ Y ⊆ V ∩ sp p') W := by
    refine ⟨⟨hW.1, Set.subset_inter hW.2.1 h_loc_8291⟩, fun Y hY hWY => ?_⟩
    by_contra hYW
    have hlt : W ⊂ Y := lt_of_le_of_ne hWY (fun h => hYW (h ▸ le_rfl))
    have h1 := hW.2.2 Y hY.1 hlt (hY.2.trans Set.inter_subset_left)
    have h2 : sInf {n | ∃ S, is_subalgebra_orbit_image S ∧ Y ⊆ S ∧ dim X (exists_valuation_comparison_family θ) S = n} ≤ dim X (exists_valuation_comparison_family θ) (sp p') :=
      Nat.sInf_le ⟨sp p', (hSp.least p' h_mem_1206).1.1, hY.2.trans Set.inter_subset_right, rfl⟩
    have h4 := (hN.2.2.2.2 W hW.1).2 Y hY.1 hlt
    rw [h_loc_7759] at h1
    unfold local_derivation_defect at h1
    omega
  have h_le_6000 : dim X (exists_valuation_comparison_family θ) W ≤ dim X (exists_valuation_comparison_family θ) X := hN.2.2.2.1 W X (closed_subset_domain hW.1.1)
  exact Set.mem_biUnion (x := dim X (exists_valuation_comparison_family θ) W) h_le_6000
    (Set.mem_iUnion.2 ⟨c₀, Set.mem_iUnion.2 ⟨j, Set.mem_biUnion h_mem_1565 hmax⟩⟩)

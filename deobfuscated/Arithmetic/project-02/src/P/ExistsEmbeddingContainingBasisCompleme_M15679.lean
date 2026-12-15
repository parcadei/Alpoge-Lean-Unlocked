import P.ResidueBasisLifts_M35447
import P.ResidueCongrMul_M50120

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle

namespace IntermediateFieldSubmodule_1

open Module IntermediateField Cardinal

theorem trdeg_equiv_base {R S A : Type} [Field R] [Field S] [Field A] [Algebra S A]
    (e : R ≃+* S) :
    @Algebra.trdeg R A _ _ ((algebraMap S A).comp e.toRingHom).toAlgebra = Algebra.trdeg S A := by
  let _ : Algebra R A := ((algebraMap S A).comp e.toRingHom).toAlgebra
  have key : ∀ s : Set A,
      AlgebraicIndependent R ((↑) : s → A) ↔ AlgebraicIndependent S ((↑) : s → A) :=
    fun s =>
    (algebraicIndependent_ringHom_iff_of_comp_eq (x := ((↑) : s → A)) e (RingHom.id A)
      Function.injective_id rfl).symm
  apply le_antisymm
  · exact ciSup_le' fun s => ((key s.1).1 s.2).cardinalMk_le_trdeg
  · exact ciSup_le' fun s => ((key s.1).2 s.2).cardinalMk_le_trdeg

theorem exists_embedding_containing_basis_complement {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra ℂ Ω] {ι : Type}
    [Finite ι] {b : ι → Ω} (hb : IsTranscendenceBasis ℂ b) (J : Set ι) :
    ∃ ψ : ℂ →+* Ω, (∀ c, algebraMap ℂ Ω c ∈ Set.range ψ) ∧
      (∀ i ∉ J, b i ∈ Set.range ψ) ∧
      @Algebra.trdeg ℂ Ω _ _ ψ.toAlgebra = #J := by
  classical
  let L : IntermediateField ℂ Ω := IntermediateField.adjoin ℂ (b '' Jᶜ)
  let K : IntermediateField L Ω := algebraicClosure L Ω
  have mem_iff_height_zero : ∀ x ∈ L, x ∈ K := fun x hx => K.algebraMap_mem (⟨x, hx⟩ : L)
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed L
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℂ Ω).injective
  have : CharZero K := RingHom.charZero (algebraMap K Ω)
  have hcont : ℵ₀ < #ℂ := by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  have h_mem_2487 : #Ω ≤ #ℂ := by
    have h1 := IsAlgClosed.cardinal_le_max_transcendence_basis' b hb
    have h2 : #ι ≤ #ℂ := (Cardinal.lt_aleph0_of_finite ι).le.trans hcont.le
    calc #Ω ≤ max (max #ℂ #ι) ℵ₀ := h1
      _ = #ℂ := by rw [max_eq_left h2, max_eq_left hcont.le]
  have h_subset_14 : #K ≤ #Ω := Cardinal.mk_le_of_injective Subtype.val_injective
  have h_le_7498 : #ℂ ≤ #K :=
    Cardinal.mk_le_of_injective
      (f := fun c : ℂ => (⟨algebraMap ℂ Ω c, mem_iff_height_zero _ (L.algebraMap_mem c)⟩ : K))
      fun c c' h => (algebraMap ℂ Ω).injective (congrArg Subtype.val h)
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := ℂ) (L := K) hcont
    (Cardinal.eq.mp (le_antisymm h_le_7498 (h_subset_14.trans h_mem_2487)))
  have hrange : ∀ x ∈ K, x ∈ Set.range ((algebraMap K Ω).comp e.toRingHom) := fun x hx =>
    ⟨e.symm ⟨x, hx⟩, by simp⟩
  refine ⟨(algebraMap K Ω).comp e.toRingHom, fun c => hrange _ (mem_iff_height_zero _ (L.algebraMap_mem c)),
    fun i hi => hrange _ (mem_iff_height_zero _ (IntermediateField.subset_adjoin ℂ _ ⟨i, hi, rfl⟩)), ?_⟩
  rw [trdeg_equiv_base]
  have hKL : Algebra.trdeg K Ω = Algebra.trdeg L Ω := by
    have : FaithfulSMul L K :=
      (faithfulSMul_iff_algebraMap_injective L K).mpr (algebraMap L K).injective
    have : FaithfulSMul K Ω :=
      (faithfulSMul_iff_algebraMap_injective K Ω).mpr (algebraMap K Ω).injective
    have h := trdeg_add_eq L K (A := Ω)
    rwa [trdeg_eq_zero, zero_add] at h
  have h_le_3987 : Algebra.trdeg ℂ L + Algebra.trdeg L Ω = #J + #(Jᶜ : Set ι) := by
    have : FaithfulSMul ℂ L :=
      (faithfulSMul_iff_algebraMap_injective ℂ L).mpr (algebraMap ℂ L).injective
    have : FaithfulSMul L Ω :=
      (faithfulSMul_iff_algebraMap_injective L Ω).mpr (algebraMap L Ω).injective
    rw [trdeg_add_eq ℂ L (A := Ω), ← hb.cardinalMk_eq_trdeg, Cardinal.mk_sum_compl]
  have h_le_3549 : #(Jᶜ : Set ι) ≤ Algebra.trdeg ℂ L := by
    have hi : AlgebraicIndependent ℂ
        (fun i : (Jᶜ : Set ι) =>
          (⟨b i, IntermediateField.subset_adjoin ℂ _ ⟨i, i.2, rfl⟩⟩ : L)) :=
      AlgebraicIndependent.of_comp L.val (hb.1.comp _ Subtype.val_injective)
    exact hi.cardinalMk_le_trdeg
  have h_loc_10168 : #J ≤ Algebra.trdeg L Ω := by
    have h := ((AlgebraicIndependent.iff_adjoin_image_compl J).mp hb.1).2
    have h' : AlgebraicIndependent L (fun j : J => b j) := by
      open scoped algebraAdjoinAdjoin in
      exact IntermediateField.algebraicIndependent_adjoin_iff.mpr h
    exact h'.cardinalMk_le_trdeg
  have hfin : #J + #(Jᶜ : Set ι) < ℵ₀ := by
    rw [Cardinal.mk_sum_compl]; exact Cardinal.lt_aleph0_of_finite ι
  obtain ⟨n1, h1⟩ := Cardinal.lt_aleph0.mp ((self_le_add_right _ _).trans_lt (h_le_3987 ▸ hfin))
  obtain ⟨power_growth_estimate_of_le_pow, h2⟩ := Cardinal.lt_aleph0.mp ((self_le_add_left _ _).trans_lt (h_le_3987 ▸ hfin))
  obtain ⟨polynomial_bound_by_sixth_power, h3⟩ := Cardinal.lt_aleph0.mp (Cardinal.lt_aleph0_of_finite J)
  obtain ⟨eight_mul_sq_le_add_three_cube, h4⟩ := Cardinal.lt_aleph0.mp (Cardinal.lt_aleph0_of_finite (Jᶜ : Set ι))
  rw [hKL, h2, h3]
  rw [h1, h2, h3, h4] at h_le_3987
  rw [h1, h4] at h_le_3549
  rw [h2, h3] at h_loc_10168
  norm_cast at h_le_3987 h_le_3549 h_loc_10168 ⊢
  omega

theorem exists_dual_coordinate_derivations_1 (hD : ideal_bound_condition_2) {Ω : Type} [Field Ω] [Algebra ℂ Ω] {ι : Type}
    [Fintype ι] [DecidableEq ι] {b : ι → Ω} (hb : IsTranscendenceBasis ℂ b) :
    ∃ p : ι → Derivation ℤ Ω Ω,
      ∀ d : Derivation ℤ Ω Ω, (∀ c, d (algebraMap ℂ Ω c) = 0) →
        d = ∑ i, d (b i) • p i := by
  have hU := (hD ℂ Ω).1 ι b hb 0
  choose p hp using fun i => (hU (fun j => if j = i then 1 else 0)).exists
  refine ⟨p, fun d hd => ?_⟩
  have h_loc_15359 : ∀ x, (∑ i, d (b i) • p i) x = ∑ i, d (b i) * p i x := fun x => by
    change Derivation.coeFnAddMonoidHom (∑ i, d (b i) • p i) x = _
    rw [map_sum, Finset.sum_apply]
    rfl
  apply (hU fun j => d (b j)).unique
  · exact ⟨fun c => by simpa using hd c, fun j => rfl⟩
  · refine ⟨fun c => ?_, fun j => ?_⟩
    · rw [h_loc_15359]
      simp [(hp _).1 c]
    · rw [h_loc_15359]
      simp [(hp _).2 j]

theorem finrank_quadratic_differentials (hL : Bou_101) {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]
    [IsCurveFunctionField Ω F] (X : Frame Ω F) (hg : 2 ≤ prime_matrix_condition_of_siegel_geometry Ω F) :
    finrank Ω (X.R 2 0) = 3 * prime_matrix_condition_of_siegel_geometry Ω F - 3 := by
  have exists_weighted_homogeneous_monic_relation : ((2 : ℤ) • X.K + 0 : CartierDivisor Ω F).finrank_adjoin_le_card_of_galois_labels = 2 * (2 * (prime_matrix_condition_of_siegel_geometry Ω F : ℤ) - 2) := by
    rw [add_zero, CartierDivisor.integral_relation_over_fraction_field, hL.algebraic_extension_condition_2 Ω F X]
  have h := hL.field_algebra_condition_16 Ω F ((2 : ℤ) • X.K + 0) (by rw [exists_weighted_homogeneous_monic_relation]; omega)
  rw [exists_weighted_homogeneous_monic_relation] at h
  have h' : (finrank Ω (X.R 2 0) : ℤ) = 3 * prime_matrix_condition_of_siegel_geometry Ω F - 3 := by
    unfold Frame.R
    rw [h]
    ring
  omega

theorem frame_bound_of_trdeg (hL : Bou_101) (hP : binary_polynomial_value_condition) (hD : ideal_bound_condition_2) {Ω F : Type} [Field Ω]
    [Field F] [Algebra ℂ Ω] [Algebra Ω F] [hc : IsCurveFunctionField Ω F] (X : Frame Ω F)
    (hg : 2 ≤ prime_matrix_condition_of_siegel_geometry Ω F) (s : ℕ) (hs : Algebra.trdeg ℂ Ω = s)
    (wed_100 : ∀ q ∈ X.R 2 0,
      (∀ (d : Derivation ℤ Ω Ω) a, ParameterIdentities d → CompatibleReductionLift d a → translated_coordinate_estimate X a q = 0) → q = 0) :
    ∃ ψ : ℂ →+* Ω, @Algebra.trdeg ℂ Ω _ _ ψ.toAlgebra = (3 * prime_matrix_condition_of_siegel_geometry Ω F - 3 : ℕ) ∧
      ∀ d : Derivation ℤ Ω Ω, (∀ c, d (ψ c) = 0) → Flat F d → d = 0 := by
  classical
  have : IsAlgClosed Ω := hc.is_alg_closed
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis ℂ Ω
  have : Finite B := by
    have h := hB.cardinalMk_eq_trdeg
    rw [hs] at h
    exact Cardinal.lt_aleph0_iff_finite.mp (h ▸ Cardinal.natCast_lt_aleph0)
  have : Fintype B := Fintype.ofFinite B
  let b : B → Ω := (↑)
  obtain ⟨p, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩ := exists_dual_coordinate_derivations_1 hD hB
  obtain ⟨-, θ, galois_compatibility_of_surjective_hom, exists_chain_preimage, -⟩ := hP Ω F X
  let pro_100 : B → Module.Dual Ω (X.R 2 0) := fun i => θ (p i)
  have h_loc_20070 : ∀ d : Derivation ℤ Ω Ω, (∀ c, d (algebraMap ℂ Ω c) = 0) →
      θ d = ∑ i, d (b i) • pro_100 i := by
    intro d hd
    conv_lhs => rw [parabolic_lie_automorphism_exp_of_nilpotent_ad d hd]
    rw [map_sum]
    simp only [map_smul]
    rfl
  let W : Submodule Ω (Module.Dual Ω (X.R 2 0)) := Submodule.span Ω (Set.range pro_100)
  have co_mul_vec_eq_map_of_real_mul_vec : W.dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro q hq
    rw [Submodule.mem_dualCoannihilator] at hq
    have hq' : ∀ i, pro_100 i q = 0 := fun i => hq _ (Submodule.subset_span ⟨i, rfl⟩)
    have h0 := wed_100 q.1 q.2 fun d a hd ha => by
      rw [galois_compatibility_of_surjective_hom d a ha q, h_loc_20070 d hd]
      simp [hq']
    exact (Submodule.mem_bot Ω).mpr (Subtype.ext h0)
  have : FiniteDimensional Ω (X.R 2 0) := hL.field_algebra_condition_18 Ω F _
  have hW : finrank Ω W = 3 * prime_matrix_condition_of_siegel_geometry Ω F - 3 := by
    have h := Subspace.finrank_add_finrank_dualCoannihilator_eq W
    rw [co_mul_vec_eq_map_of_real_mul_vec, finrank_bot, add_zero, finrank_quadratic_differentials hL X hg] at h
    exact h
  obtain ⟨κ, a, ha, hlo_136, hli⟩ := exists_linearIndependent' Ω pro_100
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = 3 * prime_matrix_condition_of_siegel_geometry Ω F - 3 := by
    rw [← hW, ← finrank_span_eq_card hli, hlo_136]
  obtain ⟨ψ, h_arg_12678, h_mem_479, trace_bound_of_entry_bounds⟩ := exists_embedding_containing_basis_complement hB (Set.range a)
  refine ⟨ψ, ?_, fun d hd hfl => ?_⟩
  · rw [trace_bound_of_entry_bounds, Cardinal.mk_range_eq a ha, Cardinal.mk_fintype, hcard]
  have hdψ : ∀ x ∈ Set.range ψ, d x = 0 := by
    rintro _ ⟨c, rfl⟩
    exact hd c
  have h_loc_22247 : ∀ c, d (algebraMap ℂ Ω c) = 0 := fun c => hdψ _ (h_arg_12678 c)
  have hout : ∀ i ∉ Set.range a, d (b i) = 0 := fun i hi => hdψ _ (h_mem_479 i hi)
  have h_ne_zero_1249 : θ d = 0 := (exists_chain_preimage d).2 hfl
  have hsum : ∑ k, d (b (a k)) • (pro_100 ∘ a) k = 0 := by
    rw [← h_ne_zero_1249, h_loc_20070 d h_loc_22247]
    exact Fintype.sum_of_injective a ha _ _ (fun i hi => by simp [hout i hi]) fun k => rfl
  have szp_100 : ∀ i, d (b i) = 0 := by
    intro i
    by_cases hi : i ∈ Set.range a
    · obtain ⟨k, rfl⟩ := hi
      exact Fintype.linearIndependent_iff.mp hli _ hsum k
    · exact hout i hi
  calc d = ∑ i, d (b i) • p i := parabolic_lie_automorphism_exp_of_nilpotent_ad d h_loc_22247
    _ = 0 := by simp only [szp_100, zero_smul, Finset.sum_const_zero]

end IntermediateFieldSubmodule_1

open IntermediateFieldSubmodule_1 in
theorem intermediate_field_polynomial_relation_6 : polynomial_embedding_condition_1 := by
  intro hL hP hD _ hV g hg
  obtain ⟨Ω, F, _, _, _, _, _, X, s, hgen, hs, wed_100⟩ := hV g hg
  subst hgen
  obtain ⟨ψ, trace_bound_of_entry_bounds, hfl⟩ := frame_bound_of_trdeg hL hP hD X hg s hs wed_100
  exact ⟨Ω, F, _, _, ψ.toAlgebra, _, inferInstance, rfl, trace_bound_of_entry_bounds, hfl⟩

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle

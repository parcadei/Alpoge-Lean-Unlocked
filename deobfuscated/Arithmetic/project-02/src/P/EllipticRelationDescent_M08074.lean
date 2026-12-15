import P.ResidueBasisLifts_M35447
import P.ResidueCongrMul_M50120

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.IntermediateFieldIndependence_1

open w_arith.IntermediateFieldIndependence_2 IntermediateField Module Cardinal

variable {Ω F : Type} [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [IsCurveFunctionField Ω F]

omit [Algebra ℂ Ω] in
theorem exists_transcendental_coordinate : ∃ x : F, Transcendental Ω x := by
  obtain ⟨x, hx, -⟩ := IsCurveFunctionField.group_scheme_of_fiber_conditions (k := Ω) (F := F)
  exact ⟨x, hx⟩

omit [Algebra ℂ Ω] in
theorem generating_base_change_of_equiv (i : Ω →+* Ω) (j : F ≃+* F)
    (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (i c)) : GeneratingFieldBaseChange i j.toRingHom := by
  obtain ⟨x, hx⟩ := exists_transcendental_coordinate (Ω := Ω) (F := F)
  refine ⟨hj, ?_, ⟨j.symm x, by simpa using hx⟩⟩
  exact eq_top_iff.2 fun y _ => subset_adjoin _ _ ⟨j.symm y, by simp⟩

theorem automorphism_fixes_residue_parameter {μ : Ω} (hμ : μ ∈ derivation_vanishes_on_generated_field Ω F) (σ : Ω ≃ₐ[ℂ] Ω) (hσ : ResidueBasisLifts F (σ : Ω → Ω)) :
    σ μ = μ := by
  have := IsCurveFunctionField.is_alg_closed (k := Ω) (F := F)
  obtain ⟨j, hj⟩ := hσ
  exact (hμ Ω F (AlgHom.id ℂ Ω) σ.toAlgHom (RingEquiv.refl F).toRingHom j.toRingHom
    (generating_base_change_of_equiv _ (RingEquiv.refl F) fun _ => rfl) (generating_base_change_of_equiv _ j hj)).symm

theorem exists_local_integral_chart (h_arg_1447 : point_preserves_bounded_nonvanishing) (hS : intermediate_field_fg_and_fixed_point_laws) :
    ∃ s : Finset Ω, derivation_vanishes_on_generated_field Ω F ≤ adjoin ℂ (s : Set Ω) := by
  have := IsCurveFunctionField.is_alg_closed (k := Ω) (F := F)
  obtain ⟨s, hs⟩ := h_arg_1447 Ω F 0
  refine ⟨s, fun μ hμ => (hS ℂ Ω (derivation_vanishes_on_generated_field Ω F) (adjoin ℂ (s : Set Ω))).2 inferInstance μ fun σ => ?_⟩
  obtain ⟨j, hj, -⟩ := hs σ.toRingEquiv fun c hc => σ.commutes ⟨c, subset_adjoin _ _ hc⟩
  exact automorphism_fixes_residue_parameter hμ (σ.restrictScalars ℂ) ⟨j, hj⟩

omit [Algebra ℂ Ω] in
theorem linear_independent_of_local_matrix (hL : Bou_101) : Nonempty (Frame Ω F) := by
  obtain ⟨x, hx⟩ := exists_transcendental_coordinate (Ω := Ω) (F := F)
  obtain ⟨D, hD⟩ := hL.continuous_polynomial_eq Ω F x fun c hc => hx (hc ▸ isAlgebraic_algebraMap c)
  exact ⟨⟨x, D, hD⟩⟩

omit [Algebra ℂ Ω] in
theorem finrank_quadratic_differentials (hL : Bou_101) (X : Frame Ω F) (hg : 2 ≤ prime_matrix_condition_of_siegel_geometry Ω F) :
    FiniteDimensional Ω (X.R 2 0) ∧ finrank Ω (X.R 2 0) = 3 * prime_matrix_condition_of_siegel_geometry Ω F - 3 := by
  have exists_weighted_homogeneous_monic_relation : ((2 : ℤ) • X.K + 0 : CartierDivisor Ω F).finrank_adjoin_le_card_of_galois_labels = 2 * (2 * (prime_matrix_condition_of_siegel_geometry Ω F : ℤ) - 2) := by
    rw [add_zero, CartierDivisor.integral_relation_over_fraction_field, hL.algebraic_extension_condition_2 Ω F X]
  refine ⟨hL.field_algebra_condition_18 Ω F _, ?_⟩
  have h := hL.field_algebra_condition_16 Ω F ((2 : ℤ) • X.K + 0) (by rw [exists_weighted_homogeneous_monic_relation]; omega)
  rw [exists_weighted_homogeneous_monic_relation] at h
  change finrank Ω (galois_double_theta_translate Ω ((2 : ℤ) • X.K + 0)) = _
  omega

theorem exists_integral_trace_denominator (hD : ideal_bound_condition_2) {n : ℕ} (μ : Fin n → Ω) (hμ : AlgebraicIndependent ℂ μ) :
    ∃ d : Fin n → Derivation ℤ Ω Ω, (∀ i, ParameterIdentities (d i)) ∧
      ∀ i j, d i (μ j) = if j = i then 1 else 0 := by
  obtain ⟨t, hst, ht⟩ := exists_isTranscendenceBasis_superset (R := ℂ) hμ.to_subtype_range
  classical
  have key : ∀ i, ∃ d' : Derivation ℤ Ω Ω, ParameterIdentities d' ∧ ∀ j, d' (μ j) = if j = i then 1 else 0 := by
    intro i
    obtain ⟨d', ⟨h0, h1⟩, -⟩ := (hD ℂ Ω).1 t (↑) ht 0 fun b => if (b : Ω) = μ i then 1 else 0
    refine ⟨d', fun c => by simpa using h0 c, fun j => ?_⟩
    rw [show μ j = ((⟨μ j, hst ⟨j, rfl⟩⟩ : t) : Ω) from rfl, h1]
    simp [hμ.injective.eq_iff, eq_comm]
  choose d hd using key
  exact ⟨d, fun i => (hd i).1, fun i j => (hd i).2 j⟩

theorem elliptic_relation_descent (hL : Bou_101) (hP : binary_polynomial_value_condition) (hD : ideal_bound_condition_2) (h_loc_24619 : TranslatedFrame) (hg : 2 ≤ prime_matrix_condition_of_siegel_geometry Ω F)
    {n : ℕ} (μ : Fin n → Ω) (hμ : AlgebraicIndependent ℂ μ) (hM : ∀ i, μ i ∈ derivation_vanishes_on_generated_field Ω F) :
    n ≤ 3 * prime_matrix_condition_of_siegel_geometry Ω F - 3 := by
  obtain ⟨X⟩ := linear_independent_of_local_matrix (Ω := Ω) (F := F) hL
  obtain ⟨hfin, hrank⟩ := finrank_quadratic_differentials hL X hg
  obtain ⟨-, θ, -, hθ, -, -⟩ := hP Ω F X
  obtain ⟨d, coefficient_linear_map_3, h_loc_16134⟩ := exists_integral_trace_denominator hD μ hμ
  by_contra hn
  have hli : ¬ LinearIndependent Ω (fun i => θ (d i)) := by
    intro h
    have := h.fintype_card_le_finrank
    rw [Module.finrank_linearMap, hrank, finrank_self] at this
    simp at this
    omega
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hli
  have exists_chain_preimage : Flat F (∑ j, c j • d j) := (hθ _).1 (by simpa [map_sum, map_smul] using hc)
  have h_loc_205 : ParameterIdentities (∑ j, c j • d j) := fun z => by
    simp [coefficient_linear_map_3 _ z]
  have := h_loc_24619 Ω F hg _ h_loc_205 exists_chain_preimage (μ i) (hM i)
  simp [h_loc_16134] at this
  exact hi this

theorem quotient_trdeg_le (hL : Bou_101) (hP : binary_polynomial_value_condition) (hD : ideal_bound_condition_2) (h_loc_24619 : TranslatedFrame) (hg : 2 ≤ prime_matrix_condition_of_siegel_geometry Ω F) :
    Algebra.trdeg ℂ (derivation_vanishes_on_generated_field Ω F) ≤ (3 * prime_matrix_condition_of_siegel_geometry Ω F - 3 : ℕ) := by
  have : FaithfulSMul ℂ (derivation_vanishes_on_generated_field Ω F) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap ℂ _).injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℂ (derivation_vanishes_on_generated_field Ω F)
  rw [← hs.cardinalMk_eq_trdeg]
  by_contra h
  have h' : #(Fin (3 * prime_matrix_condition_of_siegel_geometry Ω F - 3 + 1)) ≤ #s := by
    rw [mk_fin, Nat.cast_succ, ← succ_natCast]
    exact Order.succ_le_of_lt (not_le.1 h)
  obtain ⟨e⟩ := (le_def _ _).1 h'
  have hind := (hs.1.comp e e.injective).map' (f := (derivation_vanishes_on_generated_field Ω F).val) Subtype.val_injective
  have := elliptic_relation_descent hL hP hD h_loc_24619 hg _ hind fun i => (e i : derivation_vanishes_on_generated_field Ω F).2
  omega

end IntermediateFieldIndependence_1

theorem intermediate_field_form_independence : polynomial_field_comparison := by
  intro hL hP hD h_arg_1447 _ h_loc_24619 hS Ω F _ _ _ _ _ hg
  obtain ⟨s, hs⟩ := IntermediateFieldIndependence_1.exists_local_integral_chart (Ω := Ω) (F := F) h_arg_1447 hS
  exact ⟨(hS ℂ Ω _ _).1 hs ⟨s, rfl⟩, IntermediateFieldIndependence_1.quotient_trdeg_le hL hP hD h_loc_24619 hg⟩

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle

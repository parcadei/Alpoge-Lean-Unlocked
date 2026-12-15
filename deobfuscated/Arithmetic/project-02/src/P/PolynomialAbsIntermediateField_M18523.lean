import P.ValMapRingHom_M20105
noncomputable section
namespace w_arith.EffectiveForm_1
open MvPolynomial V.SchemeSetting_1 SearchHeights_1 Encodable MvPolynomialEvalHom
open scoped Classical

theorem polynomial_abs_intermediate_field : intermediate_field_absolute_value_condition := by
  intro T iterated_bound_of_le ideal_polynomial_condition intermediate_field_matrix_condition_8 PB bounded_presentation_embedding ZeroSeparation E r m x hP hL
  rcases PB r m x hL with hpos | h_loc_9509
  · obtain ⟨n, N, h⟩ := hpos
    exact ⟨n, N, Or.inl h⟩
  simp only [field_extension_element_predicate_principle, not_forall, not_le] at h_loc_9509
  obtain ⟨L, Ω, iL, h_arg_9176, iA, τ, hB, x', hS, hlt⟩ := h_loc_9509
  have := hB.char
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  have h_le_2334 : ∀ j, mat_100 r x j = 0 ↔ x' j = 0 := fun j => by simpa using hS (X j)
  have hL' : IndexedFunctionCompatibility r x' := by
    obtain ⟨⟨i, hi, h1⟩, ⟨j, hj, h2⟩⟩ := hL
    refine ⟨⟨i, hi, fun h => h1 ?_⟩, ⟨j, hj, fun h => h2 ?_⟩⟩
    · have := (h_le_2334 (2 * i)).2 h
      simpa [mat_100, show 2 * i < 2 * r by omega] using this
    · have := (h_le_2334 (2 * j + 1)).2 h
      simpa [mat_100, show 2 * j + 1 < 2 * r by omega] using this
  obtain ⟨n, N, γ, f, hf, hneg⟩ := bounded_presentation_embedding L Ω τ hB r x' hL' hlt
  obtain ⟨w', hw'⟩ := iterated_bound_of_le.embed (ℕ ⊕ ℕ ⊕ Bool) Ω
    (Sum.elim x' (Sum.elim (fun i => algebraMap L Ω (γ i)) fun b => cond b τ f))
  obtain ⟨K0, _, φ, ψ, g, hφ, hψ⟩ := exists_common_field_model _ w' hw'
  have ha : φ ∘ (fun i => g (.inl i)) = x' := funext fun i => congrFun hφ (.inl i)
  have hg : φ ∘ (fun i => g (.inr (.inl i))) = fun i => algebraMap L Ω (γ i) :=
    funext fun i => congrFun hφ (.inr (.inl i))
  have ht : φ (g (.inr (.inr true))) = τ := congrFun hφ (.inr (.inr true))
  have eq_zero_of_rat_mul_integral : φ (g (.inr (.inr false))) = f := congrFun hφ (.inr (.inr false))
  have hB0 : polynomial_jet_condition r n N (fun i => g (.inl i)) (fun i => g (.inr (.inl i))) (g (.inr (.inr true)))
      (g (.inr (.inr false))) := by
    rw [← polynomial_jet_condition_map_iff intermediate_field_matrix_condition_8 φ, ha, hg, ht, eq_zero_of_rat_mul_integral]
    exact hneg
  have h_loc_11817 : coefficient_sequence_condition r (ψ ∘ fun i => g (.inl i)) n N (ψ ∘ fun i => g (.inr (.inl i))) (ψ (g (.inr (.inr true)))) := by
    refine ⟨ψ (g (.inr (.inr false))), fun h => hf ?_, (polynomial_jet_condition_map_iff intermediate_field_matrix_condition_8 ψ _ _ _ _ _ _ _).2 hB0⟩
    rw [← eq_zero_of_rat_mul_integral, (map_eq_zero ψ).1 h, map_zero]
  have hz : ∀ j, (ψ ∘ fun i => g (.inl i)) j = 0 ↔ x' j = 0 := fun j => by
    rw [← ha]
    simp only [Function.comp_apply, map_eq_zero]
  have hS'' : SamePowerClasses (mat_100 r x) (ψ ∘ fun i => g (.inl i)) := fun q => by
    rw [hS q, ← ha, aeval_map_equiv, aeval_map_equiv, map_eq_zero φ, map_eq_zero ψ]
  obtain ⟨idempotent_component_hom, -, h_loc_5202⟩ := ZeroSeparation.proj
  have hP'' : Proj E r (ψ ∘ fun i => g (.inl i)) := by
    have h1 : siegel_scale_estimate (idempotent_component_hom (E, r)) (mat_100 r x) := (h_loc_5202 (E, r) _).1 ((projective_condition_iff E r x).2 hP)
    exact (h_loc_5202 (E, r) _).2 (iterated_bound_of_le.shadow _ _ _ hS'' h1)
  have h_loc_9724 : IndexedFunctionCompatibility r (ψ ∘ fun i => g (.inl i)) := by
    obtain ⟨⟨i, hi, h1⟩, ⟨j, hj, h2⟩⟩ := hL'
    exact ⟨⟨i, hi, fun h => h1 ((hz _).1 h)⟩, ⟨j, hj, fun h => h2 ((hz _).1 h)⟩⟩
  obtain ⟨EN, -, h_loc_13491⟩ := ZeroSeparation.neg
  obtain ⟨W, -, hW⟩ := ideal_polynomial_condition
  obtain ⟨p, hpW, ⟨t0, exc_101⟩, h_mem_2233⟩ := hW (EN (E, r, n, N)) (ψ ∘ fun i => g (.inr (.inl i)))
  have combine_arithmetic_bounds : siegel_scale_estimate (EN (E, r, n, N)) (bound_of_adjoint_spectral_condition (ψ (g (.inr (.inr true)))) (ψ ∘ fun i => g (.inr (.inl i)))) :=
    (h_loc_13491 (E, r, n, N) _).1 ⟨_, hP'', h_loc_9724, h_loc_11817⟩
  have eva_108 : p.val (bound_of_adjoint_spectral_condition (ψ (g (.inr (.inr true)))) (ψ ∘ fun i => g (.inr (.inl i)))) ≠ 0 := by
    intro h0
    have e1 : p.val (bound_of_adjoint_spectral_condition (g (.inr (.inr true))) fun i => g (.inr (.inl i))) = 0 := by
      apply (map_eq_zero ψ).1
      rw [val_map_ring_hom, map_inverse_spectral_bound]
      exact h0
    have e2 : (Polynomial.aeval τ).toRingHom (p.val (bound_of_adjoint_spectral_condition Polynomial.X fun i => Polynomial.C (γ i))) = 0 := by
      have e : (Polynomial.aeval τ).toRingHom (p.val (bound_of_adjoint_spectral_condition Polynomial.X fun i => Polynomial.C (γ i))) =
          φ (p.val (bound_of_adjoint_spectral_condition (g (.inr (.inr true))) fun i => g (.inr (.inl i)))) := by
        rw [val_map_ring_hom, val_map_ring_hom, map_inverse_spectral_bound, map_inverse_spectral_bound, ht, hg]
        congr 2
        · simp
        · funext i
          simp
      rw [e, e1, map_zero]
    have spe_100 : p.val (bound_of_adjoint_spectral_condition Polynomial.X fun i => Polynomial.C (γ i)) = 0 := by
      by_contra hP0
      exact hB.trans ⟨_, hP0, e2⟩
    have finite_prime_condition_of_max_valuation_diff : p.val (bound_of_adjoint_spectral_condition Polynomial.X fun i => Polynomial.C (g (.inr (.inl i)))) = 0 := by
      have e : Polynomial.mapRingHom φ (p.val (bound_of_adjoint_spectral_condition Polynomial.X fun i => Polynomial.C (g (.inr (.inl i))))) =
          Polynomial.mapRingHom (algebraMap L Ω) (p.val (bound_of_adjoint_spectral_condition Polynomial.X fun i => Polynomial.C (γ i))) := by
        rw [val_map_ring_hom, val_map_ring_hom, map_inverse_spectral_bound, map_inverse_spectral_bound]
        congr 2
        · simp
        · funext i
          simp only [Function.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C]
          exact congrArg Polynomial.C (congrFun hg i)
      rw [spe_100, map_zero, Polynomial.coe_mapRingHom, Polynomial.map_eq_zero_iff φ.injective] at e
      exact e
    apply exc_101
    have integral_polynomial_hypothesis_of_aux_conditions : ((Polynomial.evalRingHom t0).comp (Polynomial.mapRingHom ψ))
        (p.val (bound_of_adjoint_spectral_condition Polynomial.X fun i => Polynomial.C (g (.inr (.inl i))))) =
          p.val (bound_of_adjoint_spectral_condition t0 (ψ ∘ fun i => g (.inr (.inl i)))) := by
      rw [val_map_ring_hom, map_inverse_spectral_bound]
      congr 2
      · simp
      · funext i
        simp
    rw [← integral_polynomial_hypothesis_of_aux_conditions, finite_prime_condition_of_max_valuation_diff, map_zero]
  rcases h_mem_2233 with hA | hB'
  · exact absurd (hA _ combine_arithmetic_bounds) eva_108
  refine ⟨n, max N (W (encode (EN (E, r, n, N)))), Or.inr ⟨ψ ∘ fun i => g (.inr (.inl i)), p,
    le_max_of_le_right hpW, ⟨t0, exc_101⟩, fun s hs => ?_⟩⟩
  have h_loc_20222 : siegel_scale_estimate (EN (E, r, n, N)) (bound_of_adjoint_spectral_condition s (ψ ∘ fun i => g (.inr (.inl i)))) := by
    by_contra hc
    exact hs (hB' s hc)
  obtain ⟨cubic_parameter_bound, h1, h2, h3⟩ := (h_loc_13491 (E, r, n, N) _).2 h_loc_20222
  exact ⟨cubic_parameter_bound, h1, h2, effective_bound_mono intermediate_field_matrix_condition_8 (le_max_left _ _) h3⟩

end w_arith.EffectiveForm_1

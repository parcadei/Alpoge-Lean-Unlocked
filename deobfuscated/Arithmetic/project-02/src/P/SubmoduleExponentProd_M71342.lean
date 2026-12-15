import P.ExistsRationalShiftDiagonal_M83051

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

section Transport

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E] [FiniteDimensional F E] [IsCurveFunctionField k F] [IsCurveFunctionField k E]

omit [IsCurveFunctionField k E] in
private theorem siegel_estimate_restrict_scalars (Q : Place_1 k E) (σ : E ≃ₐ[F] E) :
    (Q.eventually_siegel_family_estimate (SemilinearFieldEquiv.restrict_scalar_automorphism (k := k) σ)).rank_preserving_evaluation_bound F = Q.rank_preserving_evaluation_bound F := by
  apply Place_1.function_ext
  ext a
  simp [Place_1.rank_preserving_evaluation_bound, Place_1.eventually_siegel_family_estimate, SemilinearFieldEquiv.restrict_scalar_automorphism, ValuationSubring.mem_comap]

omit [FiniteDimensional F E] [IsCurveFunctionField k F] in
private theorem siegel_estimate_restrict_automorphism (Q : Place_1 k E) (σ : E ≃ₐ[F] E) :
    (Q.eventually_siegel_family_estimate (SemilinearFieldEquiv.restrict_scalar_automorphism (k := k) σ.symm)).eventually_siegel_family_estimate (SemilinearFieldEquiv.restrict_scalar_automorphism σ) = Q := by
  apply Place_1.function_ext
  ext a
  simp [Place_1.eventually_siegel_family_estimate, SemilinearFieldEquiv.restrict_scalar_automorphism, ValuationSubring.mem_comap]

omit [Algebra k F] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [IsCurveFunctionField k F] in
private theorem submodule_exponent_prod (hM : intermediate_field_polynomial_condition_52) (Q : Place_1 k E) {ι : Type} (s : Finset ι) (g : ι → E)
    (hg : ∀ i ∈ s, g i ≠ 0) : Q.valuation_pow_degree_le_of_total_degree_le (∏ i ∈ s, g i) = ∑ i ∈ s, Q.valuation_pow_degree_le_of_total_degree_le (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [Q.neighborhood_condition_prod hM]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj,
      hM k E Q _ _ (hg j (Finset.mem_insert_self j s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

end Transport

theorem finite_set_valuation_condition_1 : local_extension_condition_1 := by
  intro h_loc_2605 h_arg_9639 h_arg_8728 h_loc_8922 h_loc_23042 hM hA _ h_mem_862 k F E _ _ _ _ _ _ _ _ _ _ _ Q Q' hQ
  by_contra eva_108
  simp only [not_exists] at eva_108
  let mem_of_iterate_smul_relation : Finset (Place_1 k E) :=
    Finset.univ.image fun σ : E ≃ₐ[F] E => Q.eventually_siegel_family_estimate (SemilinearFieldEquiv.restrict_scalar_automorphism σ)
  have hmem : ∀ σ : E ≃ₐ[F] E, Q.eventually_siegel_family_estimate (SemilinearFieldEquiv.restrict_scalar_automorphism σ) ∈ mem_of_iterate_smul_relation :=
    fun σ => Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩
  have hbelow : ∀ R ∈ mem_of_iterate_smul_relation, R.rank_preserving_evaluation_bound F = Q.rank_preserving_evaluation_bound F := by
    intro R hR
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hR
    exact siegel_estimate_restrict_scalars Q σ
  have h_loc_11305 : Q' ∉ mem_of_iterate_smul_relation := by
    intro h
    obtain ⟨σ, -, hσ⟩ := Finset.mem_image.mp h
    exact eva_108 σ hσ
  obtain ⟨S, hS, -⟩ := h_loc_2605 k F E (Q.rank_preserving_evaluation_bound F)
  obtain ⟨f, hf⟩ := h_arg_8728 k E S (fun R => if R ∈ mem_of_iterate_smul_relation then 1 else 0) (fun _ => 1)
  have h_mem_1537 : ∀ R ∈ mem_of_iterate_smul_relation, R.finrank_le_sum_local_contributions 1 (f - 1) := fun R hR => by
    simpa [hR] using hf R ((hS R).1 (hbelow R hR))
  have h_loc_22565 : Q'.finrank_le_sum_local_contributions 1 f := by simpa [h_loc_11305] using hf Q' ((hS Q').1 hQ.symm)
  have h_loc_18566 : ∀ R, R.rank_preserving_evaluation_bound F = Q.rank_preserving_evaluation_bound F → R ∉ mem_of_iterate_smul_relation → R.finrank_le_sum_local_contributions 1 f := fun R hR hR' => by
    simpa [hR'] using hf R ((hS R).1 hR)
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    intro h0
    rcases h_mem_1537 _ (hmem 1) with h | h
    · rw [h0] at h
      norm_num at h
    · rw [h0, zero_sub, Place_1.valuation_neg _ hM, Place_1.neighborhood_condition_prod _ hM] at h
      omega
  have hR1 : ∀ R : Place_1 k E, R.finrank_le_sum_local_contributions 0 (1 : E) := fun R => Or.inr (by rw [R.neighborhood_condition_prod hM])
  have h_mem_630 : ∀ R ∈ mem_of_iterate_smul_relation, R.valuation_pow_degree_le_of_total_degree_le f = 0 := by
    intro R hR
    have h0 : R.finrank_le_sum_local_contributions 0 f := by
      have := hA k E R 0 _ _ (R.place_order_antitone (by norm_num) (h_mem_1537 R hR)) (hR1 R)
      rwa [sub_add_cancel] at this
    have h_loc_23187 : 0 ≤ R.valuation_pow_degree_le_of_total_degree_le f := h0.resolve_left eq_zero_of_rat_mul_integral
    by_contra h_ne_zero_207
    have h1 : R.finrank_le_sum_local_contributions 1 f := Or.inr (by omega)
    have h2 := R.local_bound_sub hM hA h1 (h_mem_1537 R hR)
    rw [sub_sub_cancel] at h2
    rcases h2 with h | h
    · exact one_ne_zero h
    · rw [R.neighborhood_condition_prod hM] at h
      omega
  have h_loc_9144 : ∀ R : Place_1 k E, R.rank_preserving_evaluation_bound F = Q.rank_preserving_evaluation_bound F → 0 ≤ R.valuation_pow_degree_le_of_total_degree_le f := by
    intro R hR
    by_cases h_loc_24773 : R ∈ mem_of_iterate_smul_relation
    · rw [h_mem_630 R h_loc_24773]
    · have := (h_loc_18566 R hR h_loc_24773).resolve_left eq_zero_of_rat_mul_integral
      omega
  have lie_103 : Algebra.norm F f ≠ 0 := Algebra.norm_ne_zero_iff.mpr eq_zero_of_rat_mul_integral
  obtain ⟨S', hS', hPN⟩ := h_loc_23042 k F E (Q.rank_preserving_evaluation_bound F) f eq_zero_of_rat_mul_integral
  have h_lt_117 : 1 ≤ (Q.rank_preserving_evaluation_bound F).valuation_pow_degree_le_of_total_degree_le (Algebra.norm F f) := by
    rw [hPN]
    calc (1 : ℤ) ≤ Q'.valuation_pow_degree_le_of_total_degree_le f := h_loc_22565.resolve_left eq_zero_of_rat_mul_integral
      _ ≤ ∑ R ∈ S', R.valuation_pow_degree_le_of_total_degree_le f :=
        Finset.single_le_sum (f := fun R => R.valuation_pow_degree_le_of_total_degree_le f) (fun R hR => h_loc_9144 R ((hS' R).2 hR))
          ((hS' Q').1 hQ.symm)
  have h_loc_7919 : Q.valuation_pow_degree_le_of_total_degree_le (algebraMap F E (Algebra.norm F f)) = 0 := by
    rw [Algebra.norm_eq_prod_automorphisms, submodule_exponent_prod hM Q _ _ fun σ _ => (map_ne_zero σ).mpr eq_zero_of_rat_mul_integral]
    apply Finset.sum_eq_zero
    intro σ _
    have h := (h_loc_8922 k E E (SemilinearFieldEquiv.restrict_scalar_automorphism σ) (Q.eventually_siegel_family_estimate (SemilinearFieldEquiv.restrict_scalar_automorphism σ.symm)) f).1
    rw [siegel_estimate_restrict_automorphism] at h
    have hσ : (SemilinearFieldEquiv.restrict_scalar_automorphism (k := k) σ).σ f = σ f := rfl
    rw [hσ] at h
    rw [h]
    exact h_mem_630 _ (hmem σ.symm)
  have h_loc_2301 : Q.exists_integral_tuple_nonvanishing F ≠ 0 := by
    intro h0
    obtain ⟨a, ha⟩ : ∃ a : F, a ∉ (Q.rank_preserving_evaluation_bound F).R := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact (Q.rank_preserving_evaluation_bound F).ne_top (eq_top_iff.mpr fun a _ => h a)
    have hPa : ¬ (Q.rank_preserving_evaluation_bound F).finrank_le_sum_local_contributions 0 a := fun h => ha ((h_mem_862 k F _ a).2 h)
    have ha0 : a ≠ 0 := fun h => hPa (Or.inl h)
    have hQa : ¬ Q.finrank_le_sum_local_contributions 0 (algebraMap F E a) :=
      fun h => ha (ValuationSubring.mem_comap.mpr ((h_mem_862 k E Q _).2 h))
    have h2 := h_arg_9639 k F E Q a ha0
    rw [h0] at h2
    exact hQa (Or.inr (by simp at h2; omega))
  rw [h_arg_9639 k F E Q _ lie_103] at h_loc_7919
  have h1 : (1 : ℤ) ≤ Q.exists_integral_tuple_nonvanishing F := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h_loc_2301
  nlinarith

end w_arith.IntermediateFieldIndependence_2

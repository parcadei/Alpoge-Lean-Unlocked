import P.NormalLevelSubgroup_M70914
import P.SupportPartialDegreeAdd_M13587

namespace w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion

open Module TensorProduct
open scoped NNReal Classical Pointwise

theorem finsupp_span_valuation : polynomial_divisibility_condition_1 := by
  intro hC h_arg_4668 h_mem_1968 hK analytic_condition_12 derivation_mem_2 hSU h_loc_22387 k F _ _ _ _ X hg Q Δ hΔ a b a' b' i i' hb exists_weighted_homogeneous_monic_relation h_le_5518 hSp
  have h_ne_zero_1171 : Q.Y.K Δ = 0 := ((hK k F X hg Q).2 Δ hΔ.1).1
  have hinj := (analytic_condition_12 k F X hg Q).1
  have mem_regular_away_iff : ∀ (n : ℤ) (i0 : ℕ) s, s ∈ box ⊤ (X.R n 0) → s ∈ exists_computable_phase_bound X.D i0 →
      Q.ι s ∈ galois_double_theta_translate Q.Φ (n • Q.Y.K + -Finsupp.single Δ (i0 : ℤ)) := by
    intro n i0 s hs wed_100
    have h1 := (hC.algebraic_extension_condition_1 Q.Φ Q.G _ _).1 ((analytic_condition_12 k F X hg Q).2.1 n s hs)
    have h2 := ((derivation_mem_2 k F X hg Q Δ hΔ i0).1 s).1 wed_100
    refine (hC.algebraic_extension_condition_1 Q.Φ Q.G _ _).2 fun P' => ?_
    by_cases hP : P' = Δ
    · rw [hP]
      simpa [h_ne_zero_1171] using h2
    · have := h1 P'
      simpa [Finsupp.single_apply, Ne.symm hP] using this
  have h_loc_3628 : ∀ (n n' : ℤ) (f f' : F), f ∈ X.R n 0 → f' ∈ X.R n' 0 → f * f' ∈ X.R (n' + n) 0 := by
    intro n n' f f' hf hf'
    have := ((h_arg_4668 k F X).2 (n • X.K + 0)).2.1 (n' • X.K + 0) f hf f' hf'
    have e : n • X.K + 0 + (n' • X.K + 0) = (n' + n) • X.K + 0 := by rw [add_smul]; abel
    rw [e] at this
    exact this
  have h_mem_1202 : ∀ s t, s ∈ box (X.R a' 0) (X.R b' 0) → t ∈ box (X.R a 0) (X.R b 0) →
      s * t ∈ box (X.R (a + a') 0) (X.R (b + b') 0) := by
    intro s t hs ht
    refine box_induction (p := fun s => s * t ∈ box (X.R (a + a') 0) (X.R (b + b') 0))
      (fun u hu q hq => ?_) (fun s1 s2 h1 h2 => ?_) hs
    · exact tmul_mul_mem_box (fun f hf => h_loc_3628 a' a u f hu hf) (fun f hf => h_loc_3628 b' b q f hq hf) ht
    · rw [add_mul]
      exact Submodule.add_mem _ h1 h2
  have h_mem_2370 : ∀ s t, s ∈ rel_101 X a' b' i' → t ∈ rel_101 X a b i → s * t ∈ rel_101 X (a + a') (b + b') (i + i') := by
    intro s t hs ht
    obtain ⟨hs1, det_eq_weight_two_minor⟩ := Submodule.mem_inf.1 hs
    obtain ⟨mem_base_of_mem_dvr_localizations, height_pair_one⟩ := Submodule.mem_inf.1 ht
    refine Submodule.mem_inf.2 ⟨h_mem_1202 s t hs1 mem_base_of_mem_dvr_localizations, ((derivation_mem_2 k F X hg Q Δ hΔ _).1 _).2 ?_⟩
    have := Δ.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (((derivation_mem_2 k F X hg Q Δ hΔ i').1 s).1 det_eq_weight_two_minor) (((derivation_mem_2 k F X hg Q Δ hΔ i).1 t).1 height_pair_one)
    rw [map_mul, Nat.cast_add, add_comm]
    exact this
  set A : CartierDivisor Q.Φ Q.G := b' • Q.Y.K + -Finsupp.single Δ (i' : ℤ) with hA
  set B : CartierDivisor Q.Φ Q.G := b • Q.Y.K + -Finsupp.single Δ (i : ℤ) with hB
  set M : Submodule Q.Φ Q.G := Submodule.span Q.Φ (Q.ι '' rel_101 X a' b' i') with hM
  have h_mem_252 : M ≤ galois_double_theta_translate Q.Φ A := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨s, hs, rfl⟩
    exact mem_regular_away_iff b' i' s (box_mono_2 le_top le_rfl (Submodule.mem_inf.1 hs).1) (Submodule.mem_inf.1 hs).2
  have hme_109 : ∀ P' : Place_1 Q.Φ Q.G, ∃ s ∈ M, s ≠ 0 ∧ P'.valuation_pow_degree_le_of_total_degree_le s + A P' = 0 := by
    intro P'
    obtain ⟨s, hs, hs0, he⟩ := h_le_5518 P'
    exact ⟨Q.ι s, Submodule.subset_span ⟨s, hs, rfl⟩, fun h => hs0 (hinj (by rw [h, map_zero])), he⟩
  have h_loc_2147 : (B - A).finrank_adjoin_le_card_of_galois_labels = (b - b') * (2 * prime_matrix_condition_of_siegel_geometry k F - 2) - i + i' := by
    rw [hA, hB, total_degree_aeval_le_of_affine_1, support_partial_degree_add, support_partial_degree_add, galois_rank_mul, galois_rank_mul, neg_label_value, neg_label_value, weight_single_1, weight_single_1,
      hC.algebraic_extension_condition_2 Q.Φ Q.G Q.Y, Q.integral_basis_comparison]
    ring
  have h_loc_20906 := h_mem_1968 Q.Φ Q.G Q.Y A B M h_mem_252 hme_109 (by rw [h_loc_2147, Q.integral_basis_comparison]; exact exists_weighted_homogeneous_monic_relation)
  have height_linear_forms_le := hSU k F X hg Q Δ hΔ a b i hb hSp
  have hAB : A + B = (b + b') • Q.Y.K + -Finsupp.single Δ ((i + i' : ℕ) : ℤ) := by
    rw [hA, hB, add_smul, Nat.cast_add, Finsupp.single_add]
    abel
  intro e he
  obtain ⟨he1, intertwine_transformed_operator⟩ := Submodule.mem_inf.1 he
  apply h_loc_22387 k F X hg Q
  have h1 := mem_regular_away_iff (b + b') (i + i') e he1 intertwine_transformed_operator
  rw [← hAB] at h1
  have h2 := (mul_le_mul' (le_refl M) height_linear_forms_le) (h_loc_20906 h1)
  rw [hM, Submodule.span_mul_span] at h2
  refine Submodule.span_le.2 ?_ h2
  rintro _ ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨s * t, h_mem_2370 s t hs ht, map_mul _ _ _⟩

end w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion

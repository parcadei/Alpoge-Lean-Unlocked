import P.ThetaCompatibilityOfEvenLevel_M13331

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.FiniteSpans

open w_arith.IntermediateFieldIndependence_2

section Ext

variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] [Field k'] [Field F']
  [Algebra k' F']

omit [IsCurveFunctionField k F] in
theorem order_bound_map_iff_2 (j : F →+* F') (P : Place_1 k F) (P' : Place_1 k' F')
    (hP : ∀ f, P'.valuation_pow_degree_le_of_total_degree_le (j f) = P.valuation_pow_degree_le_of_total_degree_le f) (n : ℤ) (f : F) : P'.finrank_le_sum_local_contributions n (j f) ↔ P.finrank_le_sum_local_contributions n f := by
  unfold Place_1.finrank_le_sum_local_contributions
  rw [hP, map_eq_zero_iff j j.injective]

theorem map_of_order_preserving [IsCurveFunctionField k' F'] (hL : Bou_101) (i : k →+* k') (j : F →+* F')
    (hc : ∀ c, j (algebraMap k F c) = algebraMap k' F' (i c)) (P : Place_1 k F) (P' : Place_1 k' F')
    (hP : ∀ f, P'.valuation_pow_degree_le_of_total_degree_le (j f) = P.valuation_pow_degree_le_of_total_degree_le f) {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (f : F) (l : ℤ) :
    P'.exists_nonzero_coeff_expansion (j z) l (j f) = i (P.exists_nonzero_coeff_expansion z l f) := by
  by_cases hl : l < P.valuation_pow_degree_le_of_total_degree_le f
  · have hl' : l < P'.valuation_pow_degree_le_of_total_degree_le (j f) := by rwa [hP]
    simp [Place_1.exists_nonzero_coeff_expansion, hl, hl']
  have hz' : P'.valuation_pow_degree_le_of_total_degree_le (j z) = 1 := by rw [hP, hz]
  have he := congrArg j (local_series_expansion P hz f ((l - P.valuation_pow_degree_le_of_total_degree_le f).toNat + 1))
  simp only [map_add, map_sum, map_mul, map_zpow₀, hc] at he
  have hg := (order_bound_map_iff_2 j P P' hP 0 _).mpr (local_condition_of_remainder hL P hz f ((l - P.valuation_pow_degree_le_of_total_degree_le f).toNat + 1))
  exact (hL.finite_field_data_2 k' F' P' (j z) (j f) _ (P.valuation_pow_degree_le_of_total_degree_le f) _ (fun l => i (P.exists_nonzero_coeff_expansion z l f)) hz' hg
    (by omega) he).2 l (by simp only [Finset.mem_Ico]; omega)

end Ext

theorem algebra_condition_of_bounded_interpolation (hL : Bou_101) (hA : exists_compatible_derivation_base_change) (hB : exists_frame_of_generating_base_change) : derivation_compatibility_under_base_change := by
  intro k F k' F' _ _ _ _ _ _ _ _ i j hE d a d' a' hl hl' hc
  obtain ⟨hme_108, -, -, -, mat_106, hex, -, -⟩ := hA k F k' F' i j hE
  have hgen : ∀ P' : Place_1 k' F', (∀ f, P'.finrank_le_sum_local_contributions 0 (j f)) → ∀ z, P'.valuation_pow_degree_le_of_total_degree_le z = 1 → P'.finrank_le_sum_local_contributions 0 (a' z) := by
    intro P' hP' z hz
    refine local_fraction_representation hL P' d' a' hl' (Algebra.adjoin k' (Set.range j)).toSubring ?_ ?_ ?_ hz
    · intro f hf
      refine Algebra.adjoin_induction (p := fun x _ => a' x ∈ Algebra.adjoin k' (Set.range j))
        ?_ ?_ ?_ ?_ hf
      · rintro _ ⟨g, rfl⟩
        rw [hc]
        exact Algebra.subset_adjoin ⟨a g, rfl⟩
      · intro c
        rw [hl' c]
        exact Subalgebra.algebraMap_mem _ _
      · intro x y _ _ hx hy
        rw [map_add]
        exact add_mem hx hy
      · intro x y hx hy hx' hy'
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        exact add_mem (mul_mem hx hy') (mul_mem hy hx')
    · intro f hf
      refine (hL.field_algebra_condition_4 k' F' P' f).mp ?_
      refine Algebra.adjoin_induction (p := fun x _ => x ∈ P'.R) ?_ ?_ ?_ ?_ hf
      · rintro _ ⟨g, rfl⟩
        exact (hL.field_algebra_condition_4 k' F' P' _).mpr (hP' g)
      · exact P'.coefficient_map_eq
      · intro x y _ _ hx hy
        exact add_mem hx hy
      · intro x y _ _ hx hy
        exact mul_mem hx hy
    · intro y
      have hy : y ∈ IntermediateField.adjoin k' (Set.range j) := by rw [hE.gen]; trivial
      exact IntermediateField.mem_adjoin_iff_div.mp hy
  refine ⟨⟨fun hF P' => ?_, fun hF' P => ?_⟩, ?_⟩
  · rcases mat_106 P' with ⟨P, hP⟩ | hg
    · have hz := P.rec_101 hL.algebraic_extension_condition_3
      have hz' : P'.valuation_pow_degree_le_of_total_degree_le (j P.exists_bounded_homogeneous_reduction) = 1 := by rw [hP, hz]
      have h1 : P'.finrank_le_sum_local_contributions 0 (a' (j P.exists_bounded_homogeneous_reduction)) := by
        rw [hc]
        exact (order_bound_map_iff_2 j P P' hP 0 _).mpr (hF P)
      exact the_104 hL P' d' a' hl' hz' (P'.rec_101 hL.algebraic_extension_condition_3) h1
    · exact hgen P' hg _ (P'.rec_101 hL.algebraic_extension_condition_3)
  · obtain ⟨P', hP', -⟩ := hex P
    have hz' : P'.valuation_pow_degree_le_of_total_degree_le (j P.exists_bounded_homogeneous_reduction) = 1 := by rw [hP', P.rec_101 hL.algebraic_extension_condition_3]
    have h1 := the_104 hL P' d' a' hl' (P'.rec_101 hL.algebraic_extension_condition_3) hz' (hF' P')
    rw [hc] at h1
    exact (order_bound_map_iff_2 j P P' hP' 0 _).mp h1
  intro X X' hx q hq
  obtain ⟨X'', hx'', h_loc_10948, hR''⟩ := hB k F k' F' i j hE X
  have h_loc_12064 : X' = X'' := by
    have hD := hL.field_algebra_condition_10 k' F' X''.D X'.D X''.x X''.hD
    rw [hx'', ← hx, X'.hD, one_smul] at hD
    have hxx : X'.x = X''.x := by rw [hx, hx'']
    cases X'
    cases X''
    simp only [Frame.mk.injEq]
    exact ⟨hxx, hD⟩
  subst h_loc_12064
  have hq' : j q ∈ X'.R 2 0 := by
    rw [hR'' 2]
    exact Submodule.subset_span ⟨q, hq, rfl⟩
  let φ : Place_1 k F → Place_1 k' F' := fun P => (hex P).exists.choose
  have hφ : ∀ P f, (φ P).valuation_pow_degree_le_of_total_degree_le (j f) = P.valuation_pow_degree_le_of_total_degree_le f := fun P => (hex P).exists.choose_spec
  have hinj : Function.Injective φ := by
    intro P Q h
    have hPQ : ∀ f, P.valuation_pow_degree_le_of_total_degree_le f = Q.valuation_pow_degree_le_of_total_degree_le f := fun f => by rw [← hφ P f, ← hφ Q f, h]
    apply Place_1.function_ext
    ext f
    rw [hL.field_algebra_condition_4 k F P f, hL.field_algebra_condition_4 k F Q f]
    unfold Place_1.finrank_le_sum_local_contributions
    rw [hPQ]
  have hsub : ∀ P' ∈ Function.support
      (fun P' : Place_1 k' F' => X'.exists_residue_specialization P' (j q * a' P'.exists_bounded_homogeneous_reduction / X'.D P'.exists_bounded_homogeneous_reduction)),
      P' ∈ Set.range φ := by
    intro P' eva_108
    rcases mat_106 P' with ⟨P, hP⟩ | hg
    · exact ⟨P, (hex P).unique (hφ P) hP⟩
    · exact absurd (residue_quotient_eq_zero hL X' a' hq' P' (P'.rec_101 hL.algebraic_extension_condition_3)
        (hgen P' hg _ (P'.rec_101 hL.algebraic_extension_condition_3))) eva_108
  have h_loc_5629 : ∀ P : Place_1 k F, X'.exists_residue_specialization (φ P) (j q * a' (φ P).exists_bounded_homogeneous_reduction / X'.D (φ P).exists_bounded_homogeneous_reduction) =
      i (X.exists_residue_specialization P (q * a P.exists_bounded_homogeneous_reduction / X.D P.exists_bounded_homogeneous_reduction)) := by
    intro P
    have hz := P.rec_101 hL.algebraic_extension_condition_3
    have hw : (φ P).valuation_pow_degree_le_of_total_degree_le (j P.exists_bounded_homogeneous_reduction) = 1 := by rw [hφ, hz]
    have hz' := (φ P).rec_101 hL.algebraic_extension_condition_3
    rw [residue_of_uniformizer_combination hL X' d' a' hl' hq' (φ P) hz' hw]
    unfold Frame.exists_residue_specialization
    rw [hL.residue_independent_of_uniformizer k' F' X' (φ P) _ _ _ hz' hw, hc, h_loc_10948, ← map_mul, ← map_div₀, ← map_div₀]
    exact map_of_order_preserving hL i j hE.comm P (φ P) (hφ P) hz _ _
  unfold translated_coordinate_estimate
  rw [← finsum_mem_univ, finsum_mem_inter_support_eq' _ Set.univ (Set.range φ)
    (fun P' hP' => ⟨fun _ => hsub P' hP', fun _ => trivial⟩), finsum_mem_range hinj,
    finsum_congr h_loc_5629]
  exact (i.toAddMonoidHom.map_finsum_of_injective i.injective _).symm

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.FiniteSpans

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle

theorem intermediate_field_polynomial_principle_2 : intermediate_field_polynomial_relation_15 := fun hL hA hB => FiniteSpans.algebra_condition_of_bounded_interpolation hL hA hB

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle

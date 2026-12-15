import P.ExistsRealInvertibleIntertwiner_M04453

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights

open scoped Classical

open FiniteFieldSet in
theorem valuation_extension_property_11 : normalized_place_condition_2 := by
  intro _ _ analytic_condition_12 hSM L Ω F _ _ _ _ _ _ t hB X b S M hM T D sp p hT _ over_object
  have h_loc_11950 : ∀ (f : F) (γ γ' : S.monodromy_comparison_condition), γ = γ' → γ.2.valuation_pow_degree_le_of_total_degree_le (M.red γ.1 f) = γ'.2.valuation_pow_degree_le_of_total_degree_le (M.red γ'.1 f) := by
    rintro f _ _ rfl; rfl
  have h_loc_9067 : ∀ β : D.induced_field_family.monodromy_comparison_condition, (S.adj_100 (S.uniform_test_estimate T β)).1 ∈ T → S.val (S.adj_100 (S.uniform_test_estimate T β)).1 ≤ 2 := by
    intro β hj
    have := (hT.small _ hj).2
    omega
  refine ⟨fun β a c c' h1 h2 => ?_, fun w hw => ?_⟩
  · have hs : S.uniform_test_estimate T (D.adj_100 β) = S.next T (S.uniform_test_estimate T β) := D.spec β
    have h2' : M.v (S.uniform_test_estimate T (D.adj_100 β)).1 (c' • a) = 1 := h2
    by_cases hj : (S.adj_100 (S.uniform_test_estimate T β)).1 ∈ T
    · have hf : S.uniform_test_estimate T (D.adj_100 β) = S.nonproportional_of_distinct_unit_residues (S.uniform_test_estimate T β) := hs.trans (next_of_adjoint_mem hj)
      rw [hf] at h2'
      have hsum : (∑ᶠ (x) (_ : (M.exists_real_invertible_intertwiner D sp p).Over x β), x.valuation_pow_degree_le_of_total_degree_le a) =
          ∑ᶠ (x) (_ : M.DirectionalValuationData (S.adj_100 (S.uniform_test_estimate T β)).1 x), x.valuation_pow_degree_le_of_total_degree_le a :=
        finsum_congr fun x => by rw [propext ((over_object β x).trans (iff_of_eq (if_pos hj)))]
      have hn : β ∈ D.induced_field_family.filtration_data_of_injective_cast ↔ S.nonproportional_of_distinct_unit_residues (S.uniform_test_estimate T β) ≠ S.uniform_test_estimate T β := by
        rw [D.induced_field_family.mem_moved_set_iff_1]
        constructor
        · intro h e; apply h; apply uniform_test_injective; exact hf.trans e
        · intro h e; apply h; rw [← hf]; exact congrArg (S.uniform_test_estimate T) e
      rw [hsum, analytic_condition_12 L Ω F t hB X b S M hM _ (mem_marked_fiber_of_fst_mem (η := S.uniform_test_estimate T β) β.1.2 hj) (h_loc_9067 β hj) a c c' h1 h2']
      refine congrArg₂ (· + ·) rfl ?_
      by_cases hb : β ∈ D.induced_field_family.filtration_data_of_injective_cast
      · rw [if_pos hb, if_pos (hn.mp hb)]
        exact (h_loc_11950 _ _ _ hf).symm
      · rw [if_neg hb, if_neg fun h => hb (hn.mpr h)]
    · have hf : S.uniform_test_estimate T (D.adj_100 β) = S.adj_100 (S.uniform_test_estimate T β) := hs.trans (next_of_not_mem hj)
      rw [hf] at h2'
      have hsum : (∑ᶠ (x) (_ : (M.exists_real_invertible_intertwiner D sp p).Over x β), x.valuation_pow_degree_le_of_total_degree_le a) =
          ∑ᶠ (x) (_ : M.Over x (S.uniform_test_estimate T β)), x.valuation_pow_degree_le_of_total_degree_le a :=
        finsum_congr fun x => by rw [propext ((over_object β x).trans (iff_of_eq (if_neg hj)))]
      have hn : β ∈ D.induced_field_family.filtration_data_of_injective_cast ↔ S.uniform_test_estimate T β ∈ S.filtration_data_of_injective_cast := by
        rw [D.induced_field_family.mem_moved_set_iff_1, S.mem_moved_set_iff_1]
        constructor
        · intro h e; apply h; apply uniform_test_injective; exact hf.trans e
        · intro h e; apply h; rw [← hf]; exact congrArg (S.uniform_test_estimate T) e
      rw [hsum, hM.slope (S.uniform_test_estimate T β) a c c' h1 h2']
      refine congrArg₂ (· + ·) rfl ?_
      by_cases hb : β ∈ D.induced_field_family.filtration_data_of_injective_cast
      · rw [if_pos hb, if_pos (hn.mp hb)]
        exact (h_loc_11950 _ _ _ hf).symm
      · rw [if_neg hb, if_neg fun h => hb (hn.mpr h)]
  · obtain ⟨γ, hγ⟩ := hM.centre w hw
    have field_map_of_relation_inclusion : ∀ h_ne_zero_397 : S.monodromy_comparison_condition, h_ne_zero_397.1 ∈ T → M.Pol_101 h_ne_zero_397 = M.Pol_101 γ → ∃ β, ∀ a ∈ (M.exists_real_invertible_intertwiner D sp p).Pol_101 β, w a ≤ 1 := by
      intro h_ne_zero_397 h0 hO
      obtain ⟨δ, hδ, prime_bound_le⟩ := exists_projective_rep_and_value hT h0
      have h_mem_2306 : δ.1 ∈ T := by rw [prime_bound_le]; exact h0
      refine ⟨place_outside (γ := S.adj_100 δ) (hT.exists_uniform_weight_relation δ hδ h_mem_2306), fun a ha => ?_⟩
      obtain ⟨harnack_imaginary_part, polynomial_differentiation, analytic_germ_condition_holds⟩ := ha
      have hj : (S.adj_100 (S.adj_100 δ)).1 ∈ T := by rw [S.pointwise_refl_eq_1]; exact h_mem_2306
      have hj' : (S.adj_100 (S.uniform_test_estimate T (place_outside (γ := S.adj_100 δ) (hT.exists_uniform_weight_relation δ hδ h_mem_2306)))).1 ∈ T := hj
      have hf : S.uniform_test_estimate T (D.adj_100 (place_outside (γ := S.adj_100 δ) (hT.exists_uniform_weight_relation δ hδ h_mem_2306))) = S.nonproportional_of_distinct_unit_residues (S.adj_100 δ) :=
        (D.spec _).trans (next_of_adjoint_mem hj')
      have h_le_6051 : M.v (S.nonproportional_of_distinct_unit_residues (S.adj_100 δ)).1 a ≤ 1 := by
        have := analytic_germ_condition_holds
        change M.v (S.uniform_test_estimate T (D.adj_100 (place_outside (γ := S.adj_100 δ) (hT.exists_uniform_weight_relation δ hδ h_mem_2306)))).1 a ≤ 1 at this
        rwa [hf] at this
      have h_loc_6437 : ∀ x, M.DirectionalValuationData (S.adj_100 (S.adj_100 δ)).1 x → x.finrank_le_sum_local_contributions 0 a := fun x hx =>
        harnack_imaginary_part x (((over_object _ x).trans (iff_of_eq (if_pos hj'))).mpr hx)
      have hmem := hSM L Ω F t hB X b S M hM (S.adj_100 δ) (S.adjoint_mem_iff.mpr hδ) (h_loc_9067 _ hj') a h_loc_6437 polynomial_differentiation h_le_6051 h_ne_zero_397
        (by rw [S.pointwise_refl_eq_1, prime_bound_le])
      rw [hO] at hmem
      exact hγ a hmem
    by_cases h1 : γ.1 ∈ T
    · exact field_map_of_relation_inclusion γ h1 rfl
    by_cases h2 : (S.adj_100 γ).1 ∈ T
    · exact field_map_of_relation_inclusion (S.adj_100 γ) h2 (M.atlas_invariant_under_adjoint γ)
    refine ⟨place_outside (γ := γ) h1, fun a ha => ?_⟩
    obtain ⟨harnack_imaginary_part, polynomial_differentiation, analytic_germ_condition_holds⟩ := ha
    have h2' : (S.adj_100 (S.uniform_test_estimate T (place_outside (γ := γ) h1))).1 ∉ T := h2
    have hf : S.uniform_test_estimate T (D.adj_100 (place_outside (γ := γ) h1)) = S.adj_100 γ := (D.spec _).trans (next_of_not_mem h2')
    have h_le_6051 : M.v (S.adj_100 γ).1 a ≤ 1 := by
      have := analytic_germ_condition_holds
      change M.v (S.uniform_test_estimate T (D.adj_100 (place_outside (γ := γ) h1))).1 a ≤ 1 at this
      rwa [hf] at this
    exact hγ a ⟨fun x hx => harnack_imaginary_part x (((over_object _ x).trans (iff_of_eq (if_neg h2'))).mpr hx), polynomial_differentiation, h_le_6051⟩

end w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights

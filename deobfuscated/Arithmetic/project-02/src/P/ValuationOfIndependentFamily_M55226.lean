import P.CutOutInWeight_M09808
import P.LieRepresentationZsmul_M91644

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Pair

open Module IntermediateField w_arith.IntermediateFieldIndependence_2 ValuationComparison
open scoped NNReal Classical

theorem valuation_of_independent_family : valued_field_descent_condition := by
  intro hL hA model_at_level hG h_loc_2340 h_arg_1062 hPL hPG L Ω F _ _ _ _ _ _ t hB hg C σ F' _ _ j h_loc_6271 hj
  refine ⟨weighted_extension_norm C σ j, fun n hn r e hli hR hinv =>
    ⟨curve_field_twist_criterion C σ j hA model_at_level hB hg h_loc_6271 hj hn e hli hR hinv, mem_fixed_span_iff C hB e hli hinv⟩, ?_⟩
  intro r e U a hli hR hinv hU h_arg_13256
  have h_loc_12608 := hA.degree L Ω t hB (F × F') (F × F') (F × F')
  have h_le_8286 : Submodule.span Ω (Set.range e) ≤ C.X.R 2 0 :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hR)
  have h_mem_1572 : ∀ p ∈ U, p.1 ∈ C.X.R 2 0 ∧ j.symm p.2 ∈ C.X.R 2 0 := fun p hp => by
    have h := Submodule.mem_prod.mp (hU hp)
    exact ⟨h_le_8286 h.1, h_le_8286 (symm_mem_span_of_mem_span σ j hj e h.2)⟩
  have h_loc_17865 := curve_field_twist_criterion C σ j hA model_at_level hB hg h_loc_6271 hj le_rfl e hli hR hinv
  have h_loc_21272 := h_loc_12608.sub _ _ _ (hPG L Ω t hB C.N σ F F' r j.toAddEquiv _ _ e h_loc_17865).1 hU
  have key : ∀ n : ℕ, ∀ m : ℤ, m = 2 * ((n : ℤ) + 1) → ∀ (s : ℕ) (f : Fin s → F), LinearIndependent Ω f →
      Submodule.span Ω (Set.range f) = C.X.R m 0 → (∀ γ i, C.ρ γ (f i) = f i) →
      U ^ (n + 1) ≤ both Ω j.toAddEquiv f ∧
        subspace_norm_bound (paired_coordinate_norm C.N σ j.toAddEquiv (C.hat m) (weighted_extension_norm C σ j m) f) (U ^ (n + 1)) ((n + 1) * a) := by
    intro n
    induction n with
    | zero =>
      intro m hm s f height_matrix_bound_of_local_estimates hs h_mem_1926
      obtain rfl : m = 2 := by simpa using hm
      simp only [zero_add, pow_one, Nat.cast_zero, one_mul]
      have h_loc_22674 : ∀ i, f i ∈ C.X.R 2 0 := fun i => hs ▸ Submodule.subset_span ⟨i, rfl⟩
      have hUf : U ≤ both Ω j.toAddEquiv f := fun p hp => (mem_paired_span_iff C σ j hj f hs p).mpr (h_mem_1572 p hp)
      have h_finite_34 := curve_field_twist_criterion C σ j hA model_at_level hB hg h_loc_6271 hj le_rfl f height_matrix_bound_of_local_estimates h_loc_22674 h_mem_1926
      refine ⟨hUf, (h_loc_2340 L Ω t hB (F × F') _ U h_loc_21272).2.1 _ a
        (h_loc_12608.sub _ _ _ (hPG L Ω t hB C.N σ F F' s j.toAddEquiv _ _ f h_finite_34).1 hUf) (fun b v wed_100 => ?_) h_arg_13256⟩
      have hv' : v ∈ Submodule.span Ω (tag_map_of_disjoint_indices C.N σ j.toAddEquiv (C.hat 2) (weighted_extension_norm C σ j 2) e b) := by
        rw [(hPL L Ω t hB C.N σ F F' r j.toAddEquiv _ _ e h_loc_17865 b).1]
        exact hU wed_100
      exact (hG Ω (F × F') (F × F') (F × F') b.1 _).2.2.1 _
        (invariant_section_independence C σ j hB hj e f hR hinv height_matrix_bound_of_local_estimates hs h_mem_1926 b) v hv'
    | succ n ih =>
      intro m hm s f'' h_arg_2751 hs'' h_arg_2102
      obtain rfl : m = 2 * ((n : ℤ) + 1) + 2 := by rw [hm]; push_cast; ring
      have hm0 : (2 : ℤ) ≤ 2 * ((n : ℤ) + 1) := by omega
      obtain ⟨s', f, hs, height_matrix_bound_of_local_estimates, h_mem_1926, -, -⟩ := (model_at_level L Ω F t hB hg C _ hm0).2.2.1
      obtain ⟨ih1, ih2⟩ := ih _ rfl s' f height_matrix_bound_of_local_estimates hs h_mem_1926
      have h_loc_22674 : ∀ i, f i ∈ C.X.R (2 * ((n : ℤ) + 1)) 0 := fun i => hs ▸ Submodule.subset_span ⟨i, rfl⟩
      have h_mem_1608 : ∀ i, f'' i ∈ C.X.R (2 * ((n : ℤ) + 1) + 2) 0 :=
        fun i => hs'' ▸ Submodule.subset_span ⟨i, rfl⟩
      have h_finite_34 := curve_field_twist_criterion C σ j hA model_at_level hB hg h_loc_6271 hj hm0 f height_matrix_bound_of_local_estimates h_loc_22674 h_mem_1926
      have h_loc_20507 := curve_field_twist_criterion C σ j hA model_at_level hB hg h_loc_6271 hj (by omega) f'' h_arg_2751 h_mem_1608 h_arg_2102
      have hle : U ^ (n + 1 + 1) ≤ both Ω j.toAddEquiv f'' := by
        rw [pow_succ]
        refine Submodule.mul_le.mpr fun p hp p' hp' => ?_
        obtain ⟨x1, deformed_anticommutator⟩ := (mem_paired_span_iff C σ j hj f hs p).mp (ih1 hp)
        obtain ⟨mixed_anticommutator_eq_scaled_delta, y2⟩ := h_mem_1572 p' hp'
        refine (mem_paired_span_iff C σ j hj f'' hs'' _).mpr ⟨relation_mul hL C.X x1 mixed_anticommutator_eq_scaled_delta, ?_⟩
        rw [Prod.snd_mul, map_mul]
        exact relation_mul hL C.X deformed_anticommutator y2
      refine ⟨hle, ?_⟩
      have h_loc_24949 : is_bounded_subspace (paired_coordinate_norm C.N σ j.toAddEquiv (C.hat (2 * ((n : ℤ) + 1) + 2))
          (weighted_extension_norm C σ j (2 * ((n : ℤ) + 1) + 2)) f'')
          (Submodule.map₂ (LinearMap.mul Ω (F × F')) (U ^ (n + 1)) U) := by
        rw [← Submodule.mul_eq_map₂, ← pow_succ]
        exact h_loc_12608.sub _ _ _ (hPG L Ω t hB C.N σ F F' s j.toAddEquiv _ _ f'' h_loc_20507).1 hle
      have h := h_loc_12608.tensor _ _ _ (LinearMap.mul Ω (F × F')) (U ^ (n + 1)) U ((n + 1) * a) a
        (h_loc_12608.sub _ _ _ (hPG L Ω t hB C.N σ F F' s' j.toAddEquiv _ _ f h_finite_34).1 ih1) h_loc_21272 h_loc_24949
        (fun b v wed_100 v' hv' => ?_) ih2 h_arg_13256
      · rw [pow_succ, Submodule.mul_eq_map₂]
        convert h using 1
        push_cast
        ring
      · have polynomial_span_condition_holds : v ∈ Submodule.span Ω
            (tag_map_of_disjoint_indices C.N σ j.toAddEquiv (C.hat (2 * ((n : ℤ) + 1))) (weighted_extension_norm C σ j (2 * ((n : ℤ) + 1))) f b) := by
          rw [(hPL L Ω t hB C.N σ F F' s' j.toAddEquiv _ _ f h_finite_34 b).1]
          exact ih1 wed_100
        have h_mem_522 : v' ∈ Submodule.span Ω (tag_map_of_disjoint_indices C.N σ j.toAddEquiv (C.hat 2) (weighted_extension_norm C σ j 2) e b) := by
          rw [(hPL L Ω t hB C.N σ F F' r j.toAddEquiv _ _ e h_loc_17865 b).1]
          exact hU hv'
        exact (hG Ω (F × F') (F × F') (F × F') b.1 _).2.2.2 _ _ (LinearMap.mul Ω (F × F'))
          (fun w hw w' hw' => section_basis_product_bound C σ j hL model_at_level hB hg hj hm0 le_rfl f e f'' h_loc_22674 hR h_mem_1926 hinv
            h_arg_2751 hs'' h_arg_2102 b hw hw') v polynomial_span_condition_holds v' h_mem_522
  intro n
  have hm : (2 : ℤ) ≤ 2 * ((n : ℤ) + 1) := by omega
  obtain ⟨s, f, hs, height_matrix_bound_of_local_estimates, h_mem_1926, -, -⟩ := (model_at_level L Ω F t hB hg C _ hm).2.2.1
  obtain ⟨h1, h2⟩ := key n _ rfl s f height_matrix_bound_of_local_estimates hs h_mem_1926
  exact ⟨s, f, height_matrix_bound_of_local_estimates, hs, h_mem_1926, h1, h2⟩

end w_arith.IntermediateFieldIndependence_2.Pair

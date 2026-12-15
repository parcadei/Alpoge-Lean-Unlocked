import P.DegreeNonnegOfEffective_M17132

namespace w_arith.EffectiveForm_1
open IntermediateFieldIndependence_2 IntermediateField GeneratorIndependence

theorem intermediate_field_mv_polynomial : polynomial_extension_condition_6 := by
  intro L hP k K _ _ _ _ z G n htop hG exists_weighted_homogeneous_monic_relation h0
  have hPl := hP k K
  have hz : z = ![z 0, z 1] := by funext i; fin_cases i <;> rfl
  have hr : Set.range z = {z 0, z 1} := by
    ext a; constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl) <;> exact ⟨_, rfl⟩
  have h_loc_16183 : adjoin k ({z 0, z 1} : Set K) = ⊤ := hr ▸ htop
  have h_loc_17503 : adjoin k ({z 1, z 0} : Set K) = ⊤ := by rw [Set.pair_comm]; exact h_loc_16183
  have hei_103 : MvPolynomial.aeval ![z 0, z 1] G = 0 := by rw [← hz]; exact h0
  let G' := MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) G
  have hlo_156 : MvPolynomial.aeval ![z 1, z 0] G' = 0 := by
    rw [MvPolynomial.aeval_rename]
    have e : (![z 1, z 0] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = z := by
      funext i; fin_cases i <;> simp
    rw [e]; exact h0
  have hG' : G' ≠ 0 := fun h => hG (MvPolynomial.rename_injective _ (Equiv.injective _)
    (by rw [show MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) G = G' from rfl, h, map_zero]))
  have h_le_2070 : G'.totalDegree ≤ n := (MvPolynomial.totalDegree_rename_le _ _).trans exists_weighted_homogeneous_monic_relation
  have pb : ∀ x y : K, adjoin k ({x, y} : Set K) = ⊤ → ∀ H : MvPolynomial (Fin 2) k, H ≠ 0 →
      H.totalDegree ≤ n → MvPolynomial.aeval ![x, y] H = 0 → frobenius_filtration_independence_bound k x ≤ n := by
    intro x y hxy H hH hd h
    by_cases hc : ∀ c : k, x ≠ algebraMap k K c
    · rw [(hPl.rank x hc).1]; exact exists_rank_bound_of_valuation_le L hc hxy H hH n hd h
    · push_neg at hc
      obtain ⟨c, rfl⟩ := hc
      rw [hPl.const]; exact Nat.zero_le _
  have hex : ∃ j, ∀ c : k, z j ≠ algebraMap k K c := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨x0, hx0, _⟩ := (inferInstance : IsCurveFunctionField k K).group_scheme_of_fiber_conditions
    have hle : adjoin k (Set.range z) ≤ ⊥ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      obtain ⟨c, hc⟩ := hcon j
      rw [hc]; exact IntermediateField.algebraMap_mem _ c
    rw [htop] at hle
    have : x0 ∈ (⊥ : IntermediateField k K) :=
      hle (show x0 ∈ (⊤ : IntermediateField k K) from IntermediateField.mem_top)
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp this
    exact hx0 (hc ▸ isAlgebraic_algebraMap c)
  refine ⟨fun j => ?_, ?_, hex⟩
  · fin_cases j
    · exact pb _ _ h_loc_16183 G hG exists_weighted_homogeneous_monic_relation hei_103
    · exact pb _ _ h_loc_17503 G' hG' h_le_2070 hlo_156
  · obtain ⟨j, hj⟩ := hex
    fin_cases j
    · exact minpoly_criterion_le L hP hj h_loc_16183 n (exists_rank_bound_of_valuation_le L hj h_loc_16183 G hG n exists_weighted_homogeneous_monic_relation hei_103)
        (pb _ _ h_loc_17503 G' hG' h_le_2070 hlo_156)
    · exact minpoly_criterion_le L hP hj h_loc_17503 n (exists_rank_bound_of_valuation_le L hj h_loc_17503 G' hG' n h_le_2070 hlo_156)
        (pb _ _ h_loc_16183 G hG exists_weighted_homogeneous_monic_relation hei_103)

end w_arith.EffectiveForm_1

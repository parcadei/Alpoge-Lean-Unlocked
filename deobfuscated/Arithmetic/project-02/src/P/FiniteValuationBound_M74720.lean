import P.CommonValuationCriteria_M26430

namespace w_arith.IntermediateFieldIndependence_2

open scoped NNReal

theorem finite_valuation_bound_8 : common_valuation_normalization_condition := by
  classical
  intro hC backward_orbit_weight hR L Ω _ _ _ t hb N p ⟨a, ha0, hp⟩
  obtain ⟨N', hNN', h_loc_21566, -⟩ := backward_orbit_weight L Ω t hb N {a}
  have haN : a ∈ N'.1 := h_loc_21566 a (Finset.mem_singleton_self a)
  obtain ⟨h_loc_11649, π, hsurj, h_loc_19963, h_loc_11950⟩ := hR L Ω t hb N'
  have ha' : (⟨a, haN⟩ : N'.1) ≠ 0 := fun h => ha0 (congrArg Subtype.val h)
  have hfin := hC.algebraic_relation L N'.1 ⟨a, haN⟩ ha'
  refine ⟨hfin.toFinset.image fun P => Classical.choose (hsurj P), fun b => ?_⟩
  by_cases h1 : b.1 a = 1
  · exact Or.inl (hp b h1)
  · right
    have hP : π b ∈ hfin.toFinset := by
      rw [Set.Finite.mem_toFinset]
      intro h0
      apply h1
      have hlg := h_loc_11950 b ⟨a, haN⟩
      rw [h0, Int.cast_zero, zero_mul] at hlg
      have eva_108 : (b.1 a : ℝ) ≠ 0 := by
        rw [NNReal.coe_ne_zero]
        exact (Valuation.ne_zero_iff _).2 ha0
      have exh_100 : Real.log (b.1 a : ℝ) = 0 := by
        simpa [eta_100] using hlg
      rcases Real.log_eq_zero.1 exh_100 with h | h | h
      · exact absurd h eva_108
      · exact_mod_cast h
      · exact absurd h (by have := (b.1 a).2; linarith)
    refine ⟨_, Finset.mem_image_of_mem _ hP, fun x hx => ?_⟩
    exact (h_loc_19963 b _).1 (Classical.choose_spec (hsurj (π b))).symm x (hNN' hx)

end w_arith.IntermediateFieldIndependence_2

import P.CompatiblePairingCone_M38855

noncomputable section

open w_arith.V.SchemeSetting_1

namespace w_arith.Hyperbolic_1.IdealLocus

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem projective_ideal_of_chart_generators {Y : ProjectiveImageCriterion k K} (SiegelAnalyticHypotheses : ∀ b, Ideal (Y.exists_chart_for_parameter_fiber b)) {R e : ℕ} (g : Fin R → K)
    (a : ∀ b, Fin R → Y.exists_chart_for_parameter_fiber b) (ha : ∀ b l, (a b l : K) = g l / Y.x b ^ e)
    (blo_104 : ∀ b, SiegelAnalyticHypotheses b = Ideal.span (Set.range (a b))) (eva_108 : ∃ l, g l ≠ 0) :
    ∃ G : CompatiblePairingCone Y, ∀ b, SiegelAnalyticHypotheses b = Ideal.span (Set.range (G.a b)) := by
  classical
  set S : Finset (Fin R) := Finset.univ.filter (fun l => g l ≠ 0) with hS
  have h_loc_22759 : S.Nonempty := by
    obtain ⟨l, hl⟩ := eva_108
    exact ⟨l, by simp [hS, hl]⟩
  obtain ⟨R', hR'⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr h_loc_22759)
  set f := S.orderEmbOfFin hR' with hf
  have bracket_cartan_lowering : ∀ i, f i ∈ S := fun i => S.orderEmbOfFin_mem hR' i
  have hfg : ∀ i, g (f i) ≠ 0 := fun i => by
    have := bracket_cartan_lowering i
    simpa [hS] using this
  refine ⟨⟨R', e, fun i => g (f i), hfg, fun b i => a b (f i), fun b i => ha b (f i)⟩,
    fun b => ?_⟩
  rw [blo_104 b]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    by_cases hl : g l = 0
    · have h0 : a b l = 0 := by
        apply Subtype.ext
        rw [ha b l, hl, zero_div]
        rfl
      rw [h0]
      exact Ideal.zero_mem _
    · have h_mem_1551 : l ∈ Set.range f := by
        rw [hf, Finset.range_orderEmbOfFin]
        simp [hS, hl]
      obtain ⟨i, rfl⟩ := h_mem_1551
      exact Ideal.subset_span ⟨i, rfl⟩
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact Ideal.subset_span ⟨f i, rfl⟩

end w_arith.Hyperbolic_1.IdealLocus

import P.TendstoOfFlatValuationTransfer_M08963

noncomputable section

namespace w_arith.ValuativeSubspaces.dedekind_arithmetic_condition

open IntermediateFieldIndependence_2 IntermediateField Module Set
open scoped NNReal Classical

theorem real_valued_subfield_valuation : valued_subfield_hypothesis_1 := by
  intro ske_100 r
  obtain ⟨κ, hκ, h⟩ := ske_100 r
  refine ⟨2 * (r + 1) * κ, by positivity, fun G _ C valuation_subring_tuple_condition l X w P hP N hN H hH c hc he hs => ?_⟩
  have co := w.toAnalyticFamilyOnDomain
  obtain ⟨A, hA, k, hk, h1, h2⟩ := h G C valuation_subring_tuple_condition l X w P hP N hN c hc he
  have h3 := w.hom A hA H hH 1 k one_pos hk
  simp only [one_smul, Nat.cast_one, one_pow, one_mul] at h3
  have h4 : 2 * (r + 1) * (k * l A H) ≤ l A A := le_of_mul_le_mul_left
    (by nlinarith [mul_le_mul_of_nonneg_left (hs A hA) k.cast_nonneg]) hκ
  obtain ⟨n, hn, h5, -⟩ := w.compact_chart_density_gluing A hA _ (co.nsmul_mem_of_mem_kernel hH hk) 0 le_rfl (by rw [h3]; linarith [w.pos A hA A hA]) 1
  exact ⟨n * k, by positivity, by convert co.add_mem_1 _ (co.valuation_tuple_nsmul h1 n) _ h5 using 1; module⟩

end w_arith.ValuativeSubspaces.dedekind_arithmetic_condition

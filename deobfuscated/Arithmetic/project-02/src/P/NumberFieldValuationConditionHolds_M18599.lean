import P.TendstoOfFlatValuationTransfer_M08963

noncomputable section

namespace w_arith.ValuativeSubspaces.dedekind_arithmetic_condition

open IntermediateFieldIndependence_2 IntermediateField Module Set
open scoped NNReal Classical

theorem number_field_valuation_condition_holds_3 : valuation_condition_of_normal_level_subgroup := by
  intro key G _ C valuation_subring_tuple_condition r l X w P hP N hN H hH ε hε hs
  have co := w.toAnalyticFamilyOnDomain
  obtain ⟨τ, hτ, h⟩ := key r
  obtain ⟨u, hu⟩ := exists_nat_ge (2 * τ / ε)
  have hu0 : 0 < u := by exact_mod_cast (show 0 < 2 * τ / ε by positivity).trans_le hu
  rw [div_le_iff₀ hε] at hu
  obtain ⟨c, hc⟩ := w.dom H hH N hN
  obtain ⟨d, hd⟩ := w.dom H hH X w.mem
  have scaled_pairing_coeff_square_bound := co.valuation_tuple_nsmul (co.sub hH)
  have hl : ∀ A ∈ C, ∀ B ∈ C, ∀ b : ℕ, 0 < b → l A (b • B) = b * l A B := fun A hA B hB b hb => by
    simpa using w.hom A hA B hB 1 b one_pos hb
  have step : ∀ j : ℕ, (∃ n : ℕ, (n + 1) • (u • (P - N) + j • H - H) ∈ valuation_subring_tuple_condition) → ∃ n : ℕ, n • (P - N) - H ∈ valuation_subring_tuple_condition := by
    intro j
    induction j with
    | zero => exact fun ⟨n, hn⟩ => ⟨(n + 1) * u, by convert co.add_mem_1 _ hn _ (scaled_pairing_coeff_square_bound n) using 1; module⟩
    | succ j ih =>
      rintro ⟨n, hn⟩
      have m1 := co.nsmul_mem_of_mem_kernel hP hu0
      have dot_product_singleton_words := co.nsmul_mem_of_mem_kernel hH j.succ_pos
      obtain ⟨m, hm, h1⟩ := h G C valuation_subring_tuple_condition l X w _ (co.add_residue_representatives _ m1 _ dot_product_singleton_words) _ (co.nsmul_mem_of_mem_kernel hN hu0) _ (co.nsmul_mem_of_mem_kernel hH two_pos)
        ((n + 1) * (d + 1)) (by positivity) (by
          convert co.add_mem_1 _ (co.add_mem_1 _ (co.valuation_tuple_nsmul hn (d + 1)) _ hd) _ (scaled_pairing_coeff_square_bound (n * (d + 1) + 1)) using 1
          rw [Nat.succ_eq_add_one]; module) fun A hA => by
          rw [w.add A hA _ m1 _ dot_product_singleton_words, hl A hA P hP u hu0, hl A hA N hN u hu0, hl A hA H hH 2 two_pos]
          have := mul_le_mul_of_nonneg_left (hs A hA) u.cast_nonneg
          have := mul_le_mul_of_nonneg_right hu (w.pos A hA H hH).le
          have := w.pos A hA _ dot_product_singleton_words
          push_cast
          linarith
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      exact ih ⟨m, by convert h1 using 2; rw [Nat.succ_eq_add_one]; module⟩
  exact step (u * c + 1) ⟨0, by convert co.valuation_tuple_nsmul (co.add_mem_1 _ hc _ (co.sub hP)) u using 1; module⟩

end w_arith.ValuativeSubspaces.dedekind_arithmetic_condition

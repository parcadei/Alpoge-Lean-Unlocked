module
public import P.NumberFieldValuationHypothesis_M79652
public import P.ExistsAnalyticInverseAdd_M62924
public import P.IsIntegralIntCast_M55956

@[expose] public section

namespace w_arith.MonotoneChainCompleteness

theorem local_norm_bound_1 : local_norm_bound := by
  intro hL k _ _ V D l hl F _ _ _ P hP
  obtain ⟨U, f, s, t, hxU, hf, -, hb⟩ := hl P.pt
  obtain ⟨N, hN⟩ := local_norm_bound.exists_uniform_place_bound_2 fun j => P.value_1 (t j)
  obtain ⟨N', hN'⟩ := hb N
  have hD : ProperIntegralVariety.is_unit_at P.pt (D.eqn P.pt) := not_not.1 hP
  have hu : ProperIntegralVariety.is_unit_at P.pt f := by
    simpa [div_mul_cancel₀ _ (D.cartier_eqn_ne_zero P.pt)] using (hf P.pt hxU).mul hD
  have wed_100 : P.value_1 f ≠ 0 := P.value_ne_zero_iff_is_unit_at_1.2 hu
  have h_loc_17238 : ((N' : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 N'.ne_zero
  refine (((hL F).2.2.1 _ wed_100).1.union ((hL F).2.2.1 _ h_loc_17238).1).subset fun w hw => ?_
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
  have hB : w.bound N' = 1 := by simp [Place_1.bound, hc.2]
  have h := hN' F P w hxU hP fun j => hN w j
  rw [hB, Real.log_one, hc.1, Real.log_one, add_zero] at h
  exact hw (abs_nonpos_iff.1 h)

end w_arith.MonotoneChainCompleteness

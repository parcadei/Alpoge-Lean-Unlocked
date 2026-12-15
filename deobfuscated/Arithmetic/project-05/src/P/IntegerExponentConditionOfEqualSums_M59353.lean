module
public import P.ComputableCardinalityBound_M46566

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

namespace finite_enumeration_complete

theorem integer_exponent_condition_of_equal_sums {a b c d : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hac : a ≠ c) (eventually_det_norm_controls_sum : a ≠ d) (h : a + b = c + d) :
    Corollaries_1.integer_exponent_condition ![a, b, -c, -d] := by
  intro s eva_108 hs
  obtain ⟨x, hx⟩ := eva_108
  obtain ⟨y, hy⟩ : ∃ y, y ∉ s := by
    by_contra! szp_100
    exact hs (Finset.eq_univ_of_forall szp_100)
  have hsum : ∑ i ∈ s, ![a, b, -c, -d] i
      = ∑ i, if i ∈ s then ![a, b, -c, -d] i else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsum, Fin.sum_univ_four]
  have combine_arithmetic_bounds : (0 : Fin 4) ∈ s ∨ (1 : Fin 4) ∈ s ∨ (2 : Fin 4) ∈ s ∨ (3 : Fin 4) ∈ s := by
    fin_cases x <;> simp_all
  have hout : (0 : Fin 4) ∉ s ∨ (1 : Fin 4) ∉ s ∨ (2 : Fin 4) ∉ s ∨ (3 : Fin 4) ∉ s := by
    fin_cases y <;> simp_all
  by_cases h0 : (0 : Fin 4) ∈ s <;> by_cases h1 : (1 : Fin 4) ∈ s <;>
    by_cases h2 : (2 : Fin 4) ∈ s <;> by_cases h3 : (3 : Fin 4) ∈ s <;>
    simp [h0, h1, h2, h3] at combine_arithmetic_bounds hout ⊢ <;> omega

end finite_enumeration_complete

open finite_enumeration_complete in
theorem finite_enumeration_is_complete : finite_enumeration_complete := by
  intro N A B A' B' hN hA hB hA' hB' h_mem_503 hAB' heq
  have lie_103 : N ≠ 0 := by omega
  have hinj : Function.Injective fun n : ℕ => n ^ N := Nat.pow_left_injective lie_103
  refine integer_exponent_condition_of_equal_sums (a := (A : ℤ) ^ N) (b := (B : ℤ) ^ N) (c := (A' : ℤ) ^ N)
    (d := (B' : ℤ) ^ N) (by positivity) (by positivity) (by positivity) (by positivity) ?_ ?_
    (by exact_mod_cast heq)
  · intro h
    exact h_mem_503 (hinj (by exact_mod_cast h))
  · intro h
    exact hAB' (hinj (by exact_mod_cast h))

end w_arith.FiniteIndexFilters.ExplicitInequalities_1

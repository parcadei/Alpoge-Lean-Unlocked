module
public import P.ComputableCardinalityBound_M46566

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

open AbcStatement_1 Corollaries_1

namespace effective_finite_count_threshold

private lemma fermat_contradiction_of_large_exponent (hR : finite_search_condition_1) (hT : fermat_exponent_cutoff)
    (K : ℕ → ℕ) (hK : growth_bound_condition K) (N x y z : ℕ) (hN : K 0 + 7 ≤ N) (hx : 0 < x) (hy : 0 < y)
    (h : x ^ N + y ^ N = z ^ N) : False := by
  obtain ⟨X, Y, Z, hX, hY, hXY, h_loc_14057⟩ := hR N x y z (by omega) hx hy h
  exact hT K hK N X Y Z hX hY hXY h_loc_14057 hN

end effective_finite_count_threshold

open effective_finite_count_threshold in
theorem effective_finite_count_threshold_exists : effective_finite_count_threshold := by
  intro h_loc_21996 combined_bound_eq h_le_7490 hV4 integral_extension_eq integral_base_eq K κ C hK hC N hN a b a' b' hab hab' heq
  unfold computable_cardinality_bound_1 at hN
  have lie_103 : N ≠ 0 := by omega
  rcases Nat.eq_zero_or_pos b with hb | hb
  · obtain rfl : a = 0 := by omega
    subst hb
    have h0 : b' ^ N = 0 := by
      rw [zero_pow lie_103, add_zero] at heq
      omega
    have : b' = 0 := (pow_eq_zero_iff lie_103).mp h0
    omega
  rcases Nat.eq_zero_or_pos b' with hb' | hb'
  · obtain rfl : a' = 0 := by omega
    subst hb'
    have h0 : b ^ N = 0 := by
      rw [zero_pow lie_103, add_zero] at heq
      omega
    have : b = 0 := (pow_eq_zero_iff lie_103).mp h0
    omega
  rcases Nat.eq_zero_or_pos a with ha | ha <;> rcases Nat.eq_zero_or_pos a' with ha' | ha'
  · subst ha ha'
    rw [zero_pow lie_103, zero_add, zero_add] at heq
    exact ⟨rfl, Nat.pow_left_injective lie_103 heq⟩
  · subst ha
    rw [zero_pow lie_103, zero_add] at heq
    exact (fermat_contradiction_of_large_exponent h_loc_21996 combined_bound_eq K hK N a' b' b (by omega) ha' hb' heq.symm).elim
  · subst ha'
    rw [zero_pow lie_103, zero_add] at heq
    exact (fermat_contradiction_of_large_exponent h_loc_21996 combined_bound_eq K hK N a b b' (by omega) ha hb heq).elim
  · by_cases h1 : a = a'
    · subst h1
      exact ⟨rfl, Nat.pow_left_injective lie_103 (Nat.add_left_cancel heq)⟩
    by_cases h2 : a = b'
    · subst h2
      have h_ne_zero_1195 : b ^ N = a' ^ N := by omega
      have : b = a' := Nat.pow_left_injective lie_103 h_ne_zero_1195
      omega
    exfalso
    obtain ⟨g, A, B, A', B', hg, rfl, rfl, rfl, rfl, hcop, hE⟩ :=
      h_le_7490 N a b a' b' (by omega) ha hb ha' hb' heq
    have hA : 0 < A := Nat.pos_of_mul_pos_left ha
    have hB : 0 < B := Nat.pos_of_mul_pos_left hb
    have hA' : 0 < A' := Nat.pos_of_mul_pos_left ha'
    have hB' : 0 < B' := Nat.pos_of_mul_pos_left hb'
    have h_mem_503 : A ≠ A' := fun h => h1 (by rw [h])
    have hAB' : A ≠ B' := fun h => h2 (by rw [h])
    exact integral_base_eq κ C hC N A B A' B' hA hB hA' hB' h_mem_503 hE (integral_extension_eq N A B A' B' hcop)
      (hV4 N A B A' B' (by omega) hA hB hA' hB' h_mem_503 hAB' hE) (by omega)

end w_arith.FiniteIndexFilters.ExplicitInequalities_1

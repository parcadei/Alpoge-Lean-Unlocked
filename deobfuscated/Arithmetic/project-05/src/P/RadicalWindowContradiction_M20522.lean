module
public import P.PrimeBound_M29757

@[expose] public section

namespace Corollaries_1

open AbcStatement_1

private theorem radical_window_contradiction {K : ℝ} (hK : equal_radical_triples_bound K) {x y : ℕ}
    (hx : 0 < x) (hxy : x < y) (h : ∀ i ≤ ⌈K ^ 2⌉₊ + 2, naturalRadical_1 (x + i) = naturalRadical_1 (y + i)) :
    False := by
  have hy := hK (x + ⌈K ^ 2⌉₊) (y + ⌈K ^ 2⌉₊) (by omega) (by omega) fun i hi => by
    rw [add_assoc, add_assoc]
    exact h _ (by omega)
  have hceil := Nat.le_ceil (K ^ 2)
  have hy0 : (0 : ℝ) < y := by exact_mod_cast hx.trans hxy
  push_cast at hy
  linarith

theorem polynomial_prime_estimate_1 : prime_count_estimate := by
  rintro ⟨K, hK⟩
  refine ⟨⌈K ^ 2⌉₊ + 2, fun x y hx hy h => ?_⟩
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact (radical_window_contradiction hK hx hlt h).elim
  · rfl
  · exact (radical_window_contradiction hK hy hgt fun i hi => (h i hi).symm).elim

end Corollaries_1

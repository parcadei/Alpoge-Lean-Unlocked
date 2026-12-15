module
public import P.PrimeBound_M29757

@[expose] public section

namespace Corollaries_1

open AbcStatement_1

private theorem geom_sum_solution_bounds {x y n q : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hn : n ≠ 0)
    (hq : q ≠ 0) (h : ∑ i ∈ Finset.range n, x ^ i = y ^ q) :
    x ≤ x ^ n ∧ y ≤ x ^ n ∧ n ≤ x ^ n ∧ q ≤ x ^ n := by
  have hyx : y ^ q < x ^ n := h ▸ Nat.geomSum_lt hx fun k hk => Finset.mem_range.mp hk
  refine ⟨Nat.le_self_pow hn x, (Nat.le_self_pow hq y).trans hyx.le,
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hx n), ?_⟩
  exact (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hy q)).trans hyx.le

theorem finite_prime_polynomial_condition_1 : polynomial_radical_bound := by
  rintro ⟨K, hK⟩
  have hfin := Set.finite_Iic ⌊(4 * K) ^ 17⌋₊
  refine (hfin.prod <| hfin.prod <| hfin.prod hfin).subset ?_
  rintro ⟨x, y, n, q⟩ ⟨hx, hy, hn, hq, h⟩
  have hN : x ^ n ≤ ⌊(4 * K) ^ 17⌋₊ := Nat.le_floor (by exact_mod_cast hK x y n q hx hy hn hq h)
  obtain ⟨h₁, h₂, h₃, h₄⟩ := geom_sum_solution_bounds hx hy (by omega) (by omega) h
  exact ⟨h₁.trans hN, h₂.trans hN, h₃.trans hN, h₄.trans hN⟩

end Corollaries_1

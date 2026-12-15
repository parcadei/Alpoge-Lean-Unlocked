module
public import P.HomogeneousVanishingBound_M88718

@[expose] public section

namespace w_arith.Deduction_1.BinaryValues_1

open Polynomial

namespace PolynomialFiniteSum

theorem exists_nat_cast_not_mem (S : Finset ℚ) : ∃ n : ℕ, (n : ℚ) ∉ S := by
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset
    (S.preimage ((↑) : ℕ → ℚ) Nat.cast_injective.injOn)
  exact ⟨n, fun h => hn (Finset.mem_preimage.mpr h)⟩

end PolynomialFiniteSum

open PolynomialFiniteSum in
theorem polynomial_value_bound_holds_3 : finite_polynomial_image_avoidance := by
  intro L
  obtain ⟨x, hx⟩ := exists_nat_cast_not_mem (L.image fun l => l.1.eval 0)
  obtain ⟨y, hy⟩ := exists_nat_cast_not_mem
    (L.biUnion fun l => (l.1 - C (x : ℚ)).roots.toFinset.image fun r => l.2.eval r)
  refine ⟨x, y, fun l hl r h => hy ?_⟩
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  have eva_108 : l.1 ≠ C (x : ℚ) := fun hc =>
    hx (Finset.mem_image.mpr ⟨l, hl, by rw [hc, eval_C]⟩)
  refine Finset.mem_biUnion.mpr ⟨l, hl, Finset.mem_image.mpr ⟨r, ?_, h₂⟩⟩
  exact Multiset.mem_toFinset.mpr (mem_roots_sub_C'.mpr ⟨eva_108, h₁⟩)

end w_arith.Deduction_1.BinaryValues_1

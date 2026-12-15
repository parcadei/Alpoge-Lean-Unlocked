module
public import P.SequenceBound_M61491

@[expose] public section

namespace Corollaries_1.ArithmeticHeights_1

open NumberField Height Finset

private lemma infinite_place_le_mul_height {K : Type} [Field K] [NumberField K] (x : K)
    (w : InfinitePlace K) : w x ≤ mulHeight₁ x := by
  classical
  have h_mem_588 : 1 ≤ ∏ v ∈ univ.erase w, max (v x) 1 ^ v.mult :=
    one_le_prod₀ fun v _ ↦ one_le_pow₀ (le_max_right _ _)
  calc w x ≤ max (w x) 1 := le_max_left _ _
    _ ≤ max (w x) 1 ^ w.mult := le_self_pow₀ (le_max_right _ _) w.mult_ne_zero
    _ ≤ ∏ v : InfinitePlace K, max (v x) 1 ^ v.mult := by
      rw [← mul_prod_erase univ _ (mem_univ w)]
      exact le_mul_of_one_le_right (by positivity) h_mem_588
    _ ≤ mulHeight₁ x := by
      rw [NumberField.mulHeight₁_eq]
      exact le_mul_of_one_le_right (prod_nonneg fun v _ ↦ by positivity)
        (one_le_finprod fun _ ↦ le_max_right _ _)

private lemma house_le_mul_height {K : Type} [Field K] [NumberField K] (x : K) :
    house x ≤ mulHeight₁ x := by
  obtain ⟨φ, -, hφ⟩ := exists_mem_eq_sup' univ_nonempty (fun φ : K →+* ℂ ↦ ‖φ x‖₊)
  rw [house_eq_sup', hφ, coe_nnnorm, ← InfinitePlace.apply]
  exact infinite_place_le_mul_height x _

theorem number_field_integrality_holds : ring_of_integers_lattice_condition := by
  intro K _ _ x
  obtain ⟨D, hD, hle, hint⟩ := exists_nat_le_mulHeight₁ x
  exact ⟨house_le_mul_height x, D, Nat.pos_of_ne_zero hD, hint, hle⟩

end Corollaries_1.ArithmeticHeights_1

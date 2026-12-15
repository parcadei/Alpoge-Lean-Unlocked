module

public import P.TensorPowerEqFamilyComparison_M69513

@[expose] public section

open Finset Filter Topology

namespace Ari_102

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem exists_two_site_boolean_family [∀ v, DecidableEq (X v)] {A : Type} [Fintype A] [DecidableEq A] (u q : V) (h : u ≠ q)
    (a₀ : A) : ∃ B : ∀ v, X v × A → (X v × A) × A → Bool,
      (∀ v, v ≠ u → v ≠ q → ∀ a b, B v a b = decide (b = ((a.1, a₀), a₀))) ∧
      ∀ G : A → (∀ v, X v) → ℚ,
        etale_solution_iff q G = map_sum_bilinear_columns (fun v a b => if B v a b then 1 else 0) (exists_bounded_integer_kernel_generators (etale_solution_iff u G) (finite_product_integrality (A := A) {u, q})) := by
  refine ⟨fun v a b => decide (b.1.1 = a.1 ∧ if v = u then b.1.2 = b.2 else
    b.1.2 = a₀ ∧ b.2 = if v = q then a.2 else a₀), fun v hu hq a b => ?_, fun G => funext fun z => ?_⟩
  · simp [hu, hq, Prod.ext_iff, and_assoc]
  rw [bilinear_columns_of_single_support _ _ z fun v =>
    (((z v).1, if v = u then (z q).2 else a₀), if v = u ∨ v = q then (z q).2 else a₀)]
  · rw [prod_eq_one, one_mul]
    · simp [exists_bounded_integer_kernel_generators, etale_solution_iff, finite_product_integrality]
    · intro v _
      by_cases hu : v = u
      · simp [hu]
      · by_cases hq : v = q
        · subst hq
          simp [hu]
        · simp [hu, hq]
  · intro w hw eva_108
    have h_loc_15613 : (w u).2 = (w q).2 := by
      by_contra hc
      exact eva_108 (by simp [exists_bounded_integer_kernel_generators, finite_product_integrality, hc])
    have hq : (w q).2 = (z q).2 := by
      have := hw q
      simp [h.symm] at this
      exact this.2.2
    funext v
    have wed_100 := hw v
    by_cases hu : v = u
    · subst hu
      simp at wed_100
      simp [Prod.ext_iff, wed_100.1, wed_100.2, h_loc_15613, hq]
    · by_cases hq' : v = q
      · subst hq'
        simp [hu] at wed_100
        simp [Prod.ext_iff, hu, wed_100]
      · simp [hu, hq'] at wed_100
        simp [Prod.ext_iff, hu, hq', wed_100]

end Ari_102

import Mathlib

namespace int_106

open Height
section Jacobian
variable {Ω : Type} [Field Ω]

def bou_100 (S : Set Ω) : Subgroup (RingAut Ω) where
  carrier := {g | ∀ z ∈ S, g z = z}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb z hz := by
    show a (b z) = z
    rw [hb z hz, ha z hz]
  inv_mem' {a} ha z hz := by
    show a.symm z = z
    rw [RingEquiv.symm_apply_eq, ha z hz]

end Jacobian

abbrev Alg_100 := AlgebraicClosure ℚ

abbrev Equ_100 := IntermediateField ℚ Alg_100

noncomputable abbrev compatible_group_actions (k : Equ_100) := bou_100 (k : Set Alg_100)

def padic_automorphism_condition {p : ℕ} [Fact p.Prime] (e : Alg_100 →+* PadicAlgCl p) (q : ℕ) (g : RingAut Alg_100) : Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (g z - z ^ q)‖ < 1

def automorphism_level_condition (m : ℕ) (g : RingAut Alg_100) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (e : Alg_100 →+* PadicAlgCl p), m < p ∧ padic_automorphism_condition e 1 g

def subgroup_action_condition {k : Equ_100} (N : Subgroup (compatible_group_actions k)) : Prop :=
  ∃ S : Finset Alg_100, ∀ g : compatible_group_actions k, (∀ z ∈ S, g.1 z = z) → g ∈ N

end int_106

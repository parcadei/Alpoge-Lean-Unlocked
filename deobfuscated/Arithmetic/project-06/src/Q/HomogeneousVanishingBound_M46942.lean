module
public import Q.GradedFractionGenerators_M50374

@[expose] public section

namespace FiniteCombinatorics_1
open Finset FiniteModularCombinatorics
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section

structure BlockMatrixModel (W : Type) (z : ℕ) where
  s : ℕ
  A : ℕ
  S : ℕ
  enc : Fin z ↪ W
  hs : 1 ≤ s

variable {E W O : Type} [Field E] [Fintype W] [Inhabited W] [Inhabited O]
  {Λ Λ' ι α β X X' R R' N : Type} {z : ℕ} [hz : Fact (2 ≤ z)] {c c' : ℕ} {Γ : BlockMatrixModel W z}

def BlockMatrixModel.hom_100 (Γ : BlockMatrixModel W z) (c : ℕ) := 2 ^ c * (Γ.S + z ^ c)
def BlockMatrixModel.up (Γ : BlockMatrixModel W z) (c : ℕ) : BlockMatrixModel W z :=
  ⟨2 ^ c * Γ.s, Γ.A + c, Γ.hom_100 c, Γ.enc, Nat.mul_pos (by positivity) Γ.hs⟩
lemma ana_101 (h : c ≤ c') : 2 ^ c ≤ 2 ^ c' := Nat.pow_le_pow_right two_pos h
lemma vanishing_bound_le_of_approx (h : c ≤ c') : Γ.hom_100 c ≤ Γ.hom_100 c' := Nat.mul_le_mul (ana_101 h) (by have := padic_matrix_norm_le_one (z := z) h; omega)
lemma abs_entry_le_vanishing_bound : z ^ c ≤ Γ.hom_100 c := le_trans (by omega) (Nat.le_mul_of_pos_left _ (by positivity))
lemma homogeneous_vanishing_bound_mul_1 (n) : n * Γ.hom_100 c ≤ Γ.hom_100 (n + c) := by
  unfold BlockMatrixModel.hom_100; rw [pow_add 2, mul_assoc]
  have := padic_matrix_norm_le_one (z := z) (c.le_add_left n)
  gcongr; exact Nat.lt_two_pow_self.le
lemma vanishing_bound_add {a b} (h : a ≤ Γ.hom_100 c) (h' : b ≤ Γ.hom_100 c') : a + b ≤ Γ.hom_100 (2 + (c + c')) := by
  have := vanishing_bound_le_of_approx (Γ := Γ) (c.le_add_right c'); have := vanishing_bound_le_of_approx (Γ := Γ) (c'.le_add_left c)
  have := homogeneous_vanishing_bound_mul_1 (Γ := Γ) (c := c + c') 2; omega

variable {T T' : X → (R → O → W) → (Λ → W) → E}

variable {ν : X → (R → O → W) → N}
instance : NeZero z := ⟨by have := hz.out; omega⟩

variable {h_loc_22716 : Type} [Fintype X] [Fintype X'] [Fintype R] [Fintype R'] [Fintype Λ] [Fintype Λ']

variable {val : (h_loc_22716 → O → W) → E} {ProjectiveBoxChart : (h_loc_22716 ⊕ R → O → W) → (X → Λ → W) → E}

end
end FiniteCombinatorics_1

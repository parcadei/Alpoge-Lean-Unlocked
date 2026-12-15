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
lemma ana_101 (h : c ≤ c') : 2 ^ c ≤ 2 ^ c' := by
  exact Nat.pow_le_pow_right (by norm_num) h
lemma vanishing_bound_le_of_approx (h : c ≤ c') : Γ.hom_100 c ≤ Γ.hom_100 c' := by
  have := hz.out
  unfold BlockMatrixModel.hom_100
  gcongr <;> omega
lemma abs_entry_le_vanishing_bound : z ^ c ≤ Γ.hom_100 c :=
  (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
lemma homogeneous_vanishing_bound_mul_1 (n) : n * Γ.hom_100 c ≤ Γ.hom_100 (n + c) := by
  have := hz.out
  unfold BlockMatrixModel.hom_100
  rw [pow_add, ← mul_assoc]
  gcongr
  · exact Nat.lt_two_pow_self.le
  · omega
lemma vanishing_bound_add {a b} (h : a ≤ Γ.hom_100 c) (h' : b ≤ Γ.hom_100 c') : a + b ≤ Γ.hom_100 (2 + (c + c')) := by
  have h1 := vanishing_bound_le_of_approx (Γ := Γ) (Nat.le_add_right c c')
  have h2 := vanishing_bound_le_of_approx (Γ := Γ) (Nat.le_add_left c' c)
  have h3 := homogeneous_vanishing_bound_mul_1 (Γ := Γ) (c := c + c') 2
  omega

variable {T T' : X → (R → O → W) → (Λ → W) → E}

variable {ν : X → (R → O → W) → N}
instance : NeZero z := ⟨by have := hz.out; omega⟩

variable {h_loc_22716 : Type} [Fintype X] [Fintype X'] [Fintype R] [Fintype R'] [Fintype Λ] [Fintype Λ']

variable {val : (h_loc_22716 → O → W) → E} {ProjectiveBoxChart : (h_loc_22716 ⊕ R → O → W) → (X → Λ → W) → E}

end
end FiniteCombinatorics_1

import Mathlib
import P.IntegralDifferentialTensorLattice_M98769

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace FiniteGroupCounting_1

variable {A : Type*} [AddCommGroup A]

private lemma card_eq_card_ker_mul_card_range {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) : Nat.card G = Nat.card f.ker * Nat.card f.range := by
  rw [← AddSubgroup.index_ker, AddSubgroup.card_mul_index]

private lemma ker_eq_range_of_exact {G₀ G₁ G₂ : Type*} [AddCommGroup G₀] [AddCommGroup G₁]
    [AddCommGroup G₂] (f : G₀ →+ G₁) (g : G₁ →+ G₂) (h : Function.Exact f g) :
    g.ker = f.range := by
  ext y
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range, h y, Set.mem_range]

theorem finite_additive_group_comparison {G₀ G₁ G₂ G₃ h_arg_13656 h_arg_10371 : Type*} [AddCommGroup G₀] [AddCommGroup G₁]
    [AddCommGroup G₂] [AddCommGroup G₃] [AddCommGroup h_arg_13656] [AddCommGroup h_arg_10371]
    [Finite G₀] [Finite G₁] [Finite G₂] [Finite G₃] [Finite h_arg_13656] [Finite h_arg_10371]
    (f₀ : G₀ →+ G₁) (f₁ : G₁ →+ G₂) (f₂ : G₂ →+ G₃) (f₃ : G₃ →+ h_arg_13656) (f₄ : h_arg_13656 →+ h_arg_10371)
    (f₅ : h_arg_10371 →+ G₀) (h₀ : Function.Exact f₀ f₁) (h₁ : Function.Exact f₁ f₂)
    (h₂ : Function.Exact f₂ f₃) (h₃ : Function.Exact f₃ f₄) (h₄ : Function.Exact f₄ f₅)
    (h₅ : Function.Exact f₅ f₀) :
    Nat.card G₀ * Nat.card G₂ * Nat.card h_arg_13656 = Nat.card G₁ * Nat.card G₃ * Nat.card h_arg_10371 := by
  rw [card_eq_card_ker_mul_card_range f₀, card_eq_card_ker_mul_card_range f₁,
    card_eq_card_ker_mul_card_range f₂, card_eq_card_ker_mul_card_range f₃,
    card_eq_card_ker_mul_card_range f₄, card_eq_card_ker_mul_card_range f₅,
    ker_eq_range_of_exact f₅ f₀ h₅, ker_eq_range_of_exact f₀ f₁ h₀,
    ker_eq_range_of_exact f₁ f₂ h₁, ker_eq_range_of_exact f₂ f₃ h₂,
    ker_eq_range_of_exact f₃ f₄ h₃, ker_eq_range_of_exact f₄ f₅ h₄]
  ring

theorem finite_middle_of_exact {G₀ G₁ G₂ : Type*} [AddCommGroup G₀] [AddCommGroup G₁] [AddCommGroup G₂]
    [Finite G₀] [Finite G₂] (f : G₀ →+ G₁) (g : G₁ →+ G₂) (h : Function.Exact f g) :
    Finite G₁ := by
  have : Finite f.range := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have h1 : Nat.card g.ker ≠ 0 := by
    rw [ker_eq_range_of_exact f g h]
    exact Nat.card_pos.ne'
  have h2 : Nat.card g.range ≠ 0 := Nat.card_pos.ne'
  apply Nat.finite_of_card_ne_zero
  rw [card_eq_card_ker_mul_card_range g]
  exact mul_ne_zero h1 h2

end FiniteGroupCounting_1

end two_operator_vanishing_principle

end Deduction_1

import Mathlib

namespace w_arith.ValuedFieldExtensions_5

open Module

structure RankLevelSizeBounds (K W N : Type) [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N] where
  B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ
  f : N
  H : N
  EffectiveForm_1 : N → Prop
  c : Submodule K W → N
  ch : Submodule K W → ℝ

variable {K W N : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N]

noncomputable def exi_111 (A A' : Submodule K W) : ℝ := (finrank K A' : ℝ) - finrank K A

structure RankLevelSizeBounds.EquivariantRadialContraction (Z : RankLevelSizeBounds K W N) : Prop where
  fin : Module.Finite K W
  symm : ∀ D D', Z.B D D' = Z.B D' D
  iso : Z.B Z.f Z.f = 0
  rat : ∀ D, ∃ q : ℚ, Z.B Z.f D = q
  congruence_orbit_bound : ∀ D, Z.B Z.f D = 0 → Z.B D D ≤ 0
  zero : Z.EffectiveForm_1 0
  add : ∀ D D', Z.EffectiveForm_1 D → Z.EffectiveForm_1 D' → Z.EffectiveForm_1 (D + D')
  smul : ∀ (q : ℚ) D, 0 ≤ q → Z.EffectiveForm_1 D → Z.EffectiveForm_1 (q • D)
  valued_matrix_criterion_1 : ∀ D, Z.EffectiveForm_1 D → 0 ≤ Z.B Z.f D ∧ 0 ≤ Z.B Z.H D
  cont_diff_and_polynomial_of_linear_generators : 0 < Z.B Z.H Z.H ∧ 0 ≤ Z.B Z.f Z.H
  bot : Z.c ⊥ = 0 ∧ Z.ch ⊥ = 0
  step : ∀ A A', A ≤ A' → exi_111 A A' = 1 → Z.ch A' - Z.ch A = Z.B (Z.c A' - Z.c A) (Z.c A' - Z.c A)
  bound : ∃ C : ℝ, ∀ A, Z.B Z.f (Z.c A) ≤ C
  subgroup_interval_condition : ∀ A A', A ≤ A' → (∀ A'', A ≤ A'' → A'' ≤ A' →
    exi_111 A A' * Z.B Z.f (Z.c A'' - Z.c A) ≤ exi_111 A A'' * Z.B Z.f (Z.c A' - Z.c A)) →
      exi_111 A A' * (Z.ch A' - Z.ch A) ≤ Z.B (Z.c A' - Z.c A) (Z.c A' - Z.c A)
  two : ∀ (Q : Submodule K W) X, finrank K Q = 2 → 0 < Z.B Z.f X → Z.B (Z.c Q) (Z.c Q) - 2 * Z.ch Q < 12 * Z.B X X →
    ∃ m : ℕ, 0 < m ∧ ∃ l : Fin m → Submodule K W, (∀ i, l i ≤ Q ∧ finrank K (l i) = 1) ∧
      (Z.EffectiveForm_1 (∑ i, Z.c (l i) - (m : ℚ) • ((1 / 2 : ℚ) • Z.c Q - X)) ∨
        Z.EffectiveForm_1 (∑ i, Z.c (l i) - (m : ℚ) • ((1 / 2 : ℚ) • Z.c Q + X)))
  line : ∀ (l : Submodule K W) P, finrank K l = 1 → Z.EffectiveForm_1 (Z.c l - P) → 0 < Z.B Z.f P → Z.B P P ≤ 0
  pos : ∀ A, Z.B Z.H (Z.c A) ≤ Z.B Z.H (Z.c ⊤)

def radial_contraction_quadratic_inequality : Prop := ∀ (K W N : Type) [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N]
  (Z : RankLevelSizeBounds K W N), Z.EquivariantRadialContraction → 3 * Z.ch ⊤ * Z.B Z.H Z.H ≤ Z.B Z.H (Z.c ⊤) ^ 2

end w_arith.ValuedFieldExtensions_5

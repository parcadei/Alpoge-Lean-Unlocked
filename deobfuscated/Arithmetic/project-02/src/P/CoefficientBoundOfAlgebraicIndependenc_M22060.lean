import P.ExistsNonzeroMinorAndLargerVanish_M45603

namespace w_arith.ValuedFieldExtensions_5.FiniteScaleParameters

open Module

def box_parametrization_principle (p : ∀ (K W N : Type) [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N],
    RankLevelSizeBounds K W N → Prop) : Prop := ∀ (K W N : Type) [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N]
  [Module ℚ N] (Z : RankLevelSizeBounds K W N), Z.EquivariantRadialContraction → p K W N Z

variable {K W N : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N] (Z : RankLevelSizeBounds K W N)

def coefficient_bound_of_algebraic_independence (s : ℝ) (A A' : Submodule K W) : ℝ := Z.B Z.H (Z.c A' - Z.c A) + s * Z.B Z.f (Z.c A' - Z.c A)

noncomputable def scaled_ball_mean_le_integral (A A' : Submodule K W) : ℝ :=
  exi_111 A A' * (Z.ch A' - Z.ch A) - Z.B (Z.c A' - Z.c A) (Z.c A' - Z.c A)

def q (D : N) : ℝ := Z.B Z.H D ^ 2 - Z.B Z.H Z.H * Z.B D D

def sta_100 : Prop := box_parametrization_principle fun _ _ N _ _ _ _ _ Z => 0 < Z.B Z.f Z.H ∧
  (∀ s : ℝ, 0 ≤ s → ∀ D, (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * Z.B D D ≤ (Z.B Z.H D + s * Z.B Z.f D) ^ 2) ∧
  (∀ P D, 0 < Z.B P P → 0 < Z.B Z.f P → 0 < Z.B D D → 0 ≤ Z.B P D → 0 < Z.B Z.f D) ∧
  ∀ (m : ℕ) (D : Fin m → N) (b : Fin m → ℝ), (∀ i, 0 ≤ b i ∧ q Z (D i) ≤ b i ^ 2) → q Z (∑ i, D i) ≤ (∑ i, b i) ^ 2

def specialization_growth_condition : Prop := box_parametrization_principle fun _ _ _ _ _ _ _ _ Z => ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s δ : ℝ, 0 ≤ s → 0 ≤ δ → ∀ A A', A ≤ A' →
  exi_111 A A' ≤ r → (∀ A'', A ≤ A'' → A'' ≤ A' → exi_111 A A' * coefficient_bound_of_algebraic_independence Z s A A'' ≤ exi_111 A A'' * coefficient_bound_of_algebraic_independence Z s A A' + δ) →
    (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * scaled_ball_mean_le_integral Z A A' ≤ C * δ ^ 2

def submodule_group_condition_8 : Prop := box_parametrization_principle fun _ _ _ _ _ _ _ _ Z => ∀ A, A ≠ ⊤ → ∀ η : ℝ, 0 < η → ∃ (A₁ : Submodule _ _) (μ : ℝ), A < A₁ ∧
  coefficient_bound_of_algebraic_independence Z 0 A A₁ = μ * exi_111 A A₁ ∧ -η ≤ μ ∧ (∀ A'', A ≤ A'' → coefficient_bound_of_algebraic_independence Z 0 A A'' ≤ (μ + η) * exi_111 A A'') ∧
  (∀ A'', A₁ ≤ A'' → coefficient_bound_of_algebraic_independence Z 0 A₁ A'' ≤ (μ + η) * exi_111 A₁ A'') ∧ Z.B Z.H Z.H * scaled_ball_mean_le_integral Z A A₁ ≤ η

def ApproximateInvariantBounds : Prop := box_parametrization_principle fun _ _ _ _ _ _ _ _ Z => ∀ (A : Submodule _ _) (a : ℝ),
  (∀ A'', A ≤ A'' → coefficient_bound_of_algebraic_independence Z 0 A A'' ≤ a * exi_111 A A'') → Z.B Z.H Z.H * (Z.ch ⊤ - Z.ch A) ≤ a * coefficient_bound_of_algebraic_independence Z 0 A ⊤

def IntegralZeroSetBounds : Prop := box_parametrization_principle fun K W _ _ _ _ _ _ Z => ∀ (Q : Submodule K W) (a : ℝ), finrank K Q = 2 → ∃ C : ℝ, 0 < C ∧
  ∀ X, 0 ≤ Z.B X X → |Z.B Z.H X| ≤ a → ∀ m : ℕ, 0 < m → ∀ l : Fin m → Submodule K W,
    (∀ i, l i ≤ Q ∧ finrank K (l i) = 1) → ∀ E, E = (m : ℚ)⁻¹ • ∑ i, Z.c (l i) - (1 / 2 : ℚ) • Z.c Q + X → Z.EffectiveForm_1 E →
      -C ≤ Z.B E E ∧ Z.B Z.H E ≤ C

def GaloisEquivariantPlaneData : Prop := box_parametrization_principle fun K W _ _ _ _ _ _ Z => ∀ Q : Submodule K W, finrank K Q = 2 → 0 < Z.B (Z.c Q) (Z.c Q) →
  0 ≤ Z.B Z.H (Z.c Q) → 3 * Z.ch Q ≤ Z.B (Z.c Q) (Z.c Q)

def standard_monomial_index_condition : Prop := sta_100
def submodule_group_condition : Prop := sta_100 → specialization_growth_condition
def field_degree_condition_of_degree_two : Prop := specialization_growth_condition → submodule_group_condition_8
def submodule_group_condition_2 : Prop := sta_100 → submodule_group_condition_8 → ApproximateInvariantBounds
def subobject_modular_independence_condition : Prop := sta_100 → IntegralZeroSetBounds
def galois_plane_data_of_integral_zero_bounds : Prop := sta_100 → IntegralZeroSetBounds → GaloisEquivariantPlaneData
def prime_polynomial_reduction_2 : Prop := sta_100 → submodule_group_condition_8 → ApproximateInvariantBounds → GaloisEquivariantPlaneData → radial_contraction_quadratic_inequality

end w_arith.ValuedFieldExtensions_5.FiniteScaleParameters

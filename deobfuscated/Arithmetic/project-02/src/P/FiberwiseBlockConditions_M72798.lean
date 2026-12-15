import P.IntegralProjectiveFamily_M01751

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1

variable {X : Type} {n g : ℕ}

def pair_decomposition_weight (C : X → FixedPairDecomposition ℂ g) (P : Finset (ℕ × ℕ)) (W : ℕ) (x : X) : ℝ :=
  Real.log (sq_le_sum_norm_pow_sq (fun (p : P) x => (C x).c p.1.1 p.1.2 ^ (W / p.1.2)) x)

structure FiberwiseBlockConditions [TopologicalSpace X] (U : BoundaryClosedFlags X n) (C : X → FixedPairDecomposition ℂ g) (G : Finset ℕ) (ψ : X → ℝ) :
    Prop where
  pos : 0 < g
  fibre : ∀ x, (C x).theta_value_entry_nonvanishing ∧ (C x).BlockNormalForm ∧ (C x).RelatedMatrixImages ∧ (C x).card_mul_error_le = G ∧ IsIntegrallyClosed (C x).ring
  germ_control_of_bounded_norm : ∀ j w, U.is_differentiable_function fun x => (C x).c j w
  inertia_action_of_finite_order : U.IsMeromorphicUnitAtCusp ψ
  model : ∀ σ, U.matrix_orbit_condition σ → ∃ N e C', IntegralProjectiveFamily (C ∘ σ) N e C' ∧ complex_pullback_growth_condition σ ψ (-e / N)

def boundary_pair_condition (U : BoundaryClosedFlags X n) (C : X → FixedPairDecomposition ℂ g) (P : Finset (ℕ × ℕ)) (W : ℕ) : Prop :=
  0 < W ∧ (∀ p ∈ P, p.2 ∣ W) ∧ ∀ x ∈ U.Ω, ∃ p ∈ P, (C x).c p.1 p.2 ≠ 0

def finite_integrality_condition_1 : Prop := ∀ (n g W : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X (n + 1)) (C : X → FixedPairDecomposition ℂ g)
  (G : Finset ℕ) (ψ : X → ℝ) (P : Finset (ℕ × ℕ)), U.radial_contraction_and_connected → FiberwiseBlockConditions U C G ψ → boundary_pair_condition U C P W →
    ∀ ε > (0 : ℝ), U.EffectiveForm_1 (((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ) • ψ - pair_decomposition_weight C P W + ε • U.α)

def finite_integral_condition : Prop := ∀ (g : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X 1) (C : X → FixedPairDecomposition ℂ g) (G : Finset ℕ)
  (ψ : X → ℝ), U.radial_contraction_and_connected → FiberwiseBlockConditions U C G ψ → U.Le ψ 0 → ∀ x ∈ U.Ω, ∀ x' ∈ U.Ω, C x = C x'

end w_arith.PolynomialLinearAlgebra_1.Genus_1

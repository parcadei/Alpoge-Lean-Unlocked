import P.ExistsIntermediateFieldWithIndepGenera_M33801
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AlgebraicCoordinates_1.MarkedFrame
open MvPolynomial IntermediateField Matrix ValuedFieldExtensions_6
noncomputable section

variable {k ι τ Ω : Type} [Field k] [Fintype ι] [DecidableEq ι] [Field Ω] [Algebra k Ω]

structure DifferentialLieComparison (d : ℕ) (F : ι → MvPolynomial ι k) : Prop where
  two : 2 ≤ d
  hom : ∀ i, (F i).IsHomogeneous d
  common_zero_eq_zero : ∀ y : ι → k, (∀ i, eval y (F i) = 0) → y = 0
def exists_ball_eventually_regular (F : ι → MvPolynomial ι k) (y : ι → k) : ι → k := fun i => eval y (F i)
def GeneratedFunctionAlgebra (k₀ : Subfield k) (P : MvPolynomial τ k) : Prop := ∀ α, P.coeff α ∈ k₀
def filtered_span_condition (k₀ : Subfield k) : Prop := ∀ c : k, IsAlgebraic k₀ c → c ∈ k₀
def polynomial_system_over_subfield (k₀ : Subfield k) (d : ℕ) (F : ι → MvPolynomial ι k) : Prop := ∃ (g : Matrix ι ι k) (G : ι → MvPolynomial ι k),
  g.det ≠ 0 ∧ DifferentialLieComparison d G ∧ (∀ i, GeneratedFunctionAlgebra k₀ (G i)) ∧ ∀ y, exists_ball_eventually_regular F (g *ᵥ y) = g *ᵥ exists_ball_eventually_regular G y
def TorusCoordinateRealization (k₀ : Subfield k) (w : τ → Ω) : Prop := ∀ P Q : MvPolynomial τ k, aeval w P = 0 → aeval w Q ≠ 0 →
  ∃ a : τ → k, (∀ i, a i ∈ k₀) ∧ eval a P = 0 ∧ eval a Q ≠ 0
structure Lift (F : ι → MvPolynomial ι k) (x : ι → Ω) (φ : Ω →ₐ[k] Ω) : Prop where
  ind : AlgebraicIndependent k x
  alg : ∀ a : Ω, IsAlgebraic (adjoin k (Set.range x)) a
  app : ∀ i, φ (x i) = aeval x (F i)
def weighted_witt_matrix_condition (k : Type) [Field k] [Algebra k Ω] (v : τ → Ω) (ψ : Ω → Ω) : Prop := ∀ i, ∃ (j : τ) (c : k), ψ (v i) = c • v j

def intermediate_field_polynomial_condition_5 : Prop := ∀ (k ι : Type) [Field k] [IsAlgClosed k] [Fintype ι] (d : ℕ) (F : ι → MvPolynomial ι k), DifferentialLieComparison d F →
  ∀ q : MvPolynomial ι k, q ≠ 0 → ∃ y a b, b < a ∧ (exists_ball_eventually_regular F)^[a] y = (exists_ball_eventually_regular F)^[b] y ∧ eval y q ≠ 0
def polynomial_descent_of_iterate : Prop := ∀ (k ι τ Ω : Type) [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] [Nontrivial ι] [Field Ω]
  [IsAlgClosed Ω] [Algebra k Ω] (k₀ : Subfield k) (d : ℕ) (F : ι → MvPolynomial ι k) (x : ι → Ω) (φ : Ω →ₐ[k] Ω) (v : τ → Ω),
  filtered_span_condition k₀ → DifferentialLieComparison d F → Lift F x φ → (∀ r ∈ exists_intermediate_field_with_indep_generators x, IsAlgebraic (adjoin k (Set.range v)) r) → TorusCoordinateRealization k₀ (Sum.elim v (φ ∘ v)) →
  polynomial_system_over_subfield k₀ d F
def polynomial_relation_condition_18 : Prop := ∀ (k ι τ Ω : Type) [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] [Nontrivial ι] [Field Ω]
  [IsAlgClosed Ω] [Algebra k Ω] (k₀ : Subfield k) (d : ℕ) (F : ι → MvPolynomial ι k) (x : ι → Ω) (φ : Ω →ₐ[k] Ω) (v : τ → Ω),
  filtered_span_condition k₀ → DifferentialLieComparison d F → Lift F x φ → (∀ r ∈ exists_intermediate_field_with_indep_generators x, IsAlgebraic (adjoin k (Set.range v)) r) → TorusCoordinateRealization k₀ v → weighted_witt_matrix_condition k v φ →
  trdeg_of_independent_coordinate_polynomials k (Set.range v) ≤ 2 → (∃ s : Fin 3 → τ, (∀ i, v (s i) ≠ 0) ∧ ∀ (n : Fin 3 → ℤ) (c : k),
    ∏ i, v (s i) ^ n i = algebraMap k Ω c → n = 0) →
  polynomial_system_over_subfield k₀ d F ∨ ∃ u ∈ adjoin k (Set.range v), Transcendental k u ∧ IsAlgebraic k⟮u⟯ (φ u) ∧ ∀ (ψ : Ω ≃+* Ω) (h_loc_16503 : k ≃+* k),
    (∀ c, ψ (algebraMap k Ω c) = algebraMap k Ω (h_loc_16503 c)) → weighted_witt_matrix_condition k v ψ → IsAlgebraic k⟮u⟯ (ψ u)
def analytic_derivative_condition_10 : Prop := ∀ (k ι : Type) [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] (k₀ : Subfield k) (q : MvPolynomial ι k),
  filtered_span_condition k₀ → Prime q → ((∃ r, r ≠ 0 ∧ GeneratedFunctionAlgebra k₀ r ∧ q ∣ r) ∨ ∃ d F, DifferentialLieComparison d F ∧ (∀ i, GeneratedFunctionAlgebra k₀ (F i)) ∧ q ∣ bind₁ F q) →
  ∃ c : k, c ≠ 0 ∧ GeneratedFunctionAlgebra k₀ (c • q)
def continuous_differential_condition : Prop := ∀ (k ι : Type) [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] (k₀ : Subfield k)
  (d e l : ℕ) (F G : ι → MvPolynomial ι k), filtered_span_condition k₀ → DifferentialLieComparison d F → 0 < l → exists_ball_eventually_regular G = (exists_ball_eventually_regular F)^[l] → polynomial_system_over_subfield k₀ e G → polynomial_system_over_subfield k₀ d F

end
end AlgebraicCoordinates_1.MarkedFrame

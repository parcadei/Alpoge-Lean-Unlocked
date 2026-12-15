import P.ArithmeticBoundsOfPrimeData_M49831
import P.SectionDivisibilityRelations_M77135

noncomputable section
namespace w_arith.IndependentTriple
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module AbcStatement_1 V
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)

def padic_coordinate_eval {p : ℕ} [Fact p.Prime] {n : ℕ} {ζ S : Type} [CommRing S] [Algebra (padic_matrix_set_transform p) S] (β : WittVector p S)
    (R : Pol_101 (padic_matrix_set_transform p) fun _ : ζ => n) (z : WittCoordinateLift p ζ S) : S := β.coeff 0 ^ p ^ (n - 1) * ev (padic_matrix_set_transform p) _ z R

def invariant_set_family_ideal_condition {γ σ ν ζ φ : Type} (𝒜 : SeparatingFormFamily γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c : γ → WittVector p (padic_matrix_set_transform p), graded_configuration_bound I c →
    ∃ (m : ℕ) (A : Fin m → Pol_101 (padic_matrix_set_transform p) fun _ : σ => n) (R : Fin m → φ → Pol_101 (padic_matrix_set_transform p) fun _ : ζ => n)
      (h : MvPolynomial σ (padic_matrix_set_transform p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ (∀ i, A i ∈ weight_filtration_1 p _ _ 1 k ∧ ∀ f, R i f ∈ weight_filtration_1 p _ _ 1 k) ∧
      ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (padic_matrix_set_transform p) S] (x : WittCoordinateLift p (σ ⊕ ν) S) (Θ : WittVector p S)
        (β : φ → WittVector p S) (Z : φ → WittCoordinateLift p ζ S), let c' := fun g => WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c g)
        (eval_nested_mv_polynomial c' x 𝒜.D).coeff 0 ≠ 0 → eval_polynomial_mv_polynomial c' x Θ 𝒜.W = 0 →
        (∀ f i, eval_nested_mv_polynomial c' x 𝒜.D * Z f i = eval_polynomial_mv_polynomial c' x Θ (𝒜.z f i)) →
        (∀ f, eval_nested_mv_polynomial c' x 𝒜.D * β f = eval_polynomial_mv_polynomial c' x Θ (𝒜.β f)) →
        ∃ q : Fin m → S, (∀ i f, q i = padic_coordinate_eval (β f) (R i f) (Z f)) ∧
          ev (padic_matrix_set_transform p) _ (fun l => x (.inl l)) (disjoint_average_norm_dist_bounds p (fun _ : σ => n) _ h) =
            ∑ i, ev (padic_matrix_set_transform p) _ (fun l => x (.inl l)) (A i) * q i

def degree_predicate (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : SeparatingFormFamily γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e d : ℕ), q 𝒜.W.natDegree → 0 < n → 𝒜.IsIntegralPlanePresentation I → invariant_set_family_ideal_condition 𝒜 I n k e →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, 𝒜.invariant_family_growth I d e δ C
def relative_number_field_condition : Prop := field_valued_point_place_bound_condition → degree_predicate (· = 1)
def subextension_degree_hypothesis : Prop := degree_predicate (· = 1) → degree_predicate fun _ => True

def number_field_descent_condition_14 : Prop := ∀ (γ Φ B : Type) (s : ℕ) (𝓜 : ProjectiveImageCriterion γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)), projective_ideal_condition 𝓜 I →
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (padic_matrix_set_transform p)) (Q : Pol_101 (padic_matrix_set_transform p) fun _ : Φ => n), graded_configuration_bound I c →
    (∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (padic_matrix_set_transform p) S] T Θ (v : WittCoordinateLift p Φ S),
      local_taylor_congruence.DifferentialGenericPoint 𝓜 (fun g => WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c g)) T Θ v → ev (padic_matrix_set_transform p) _ v Q = 0) →
    ∀ (S : Type) [CommRing S] [Algebra (padic_matrix_set_transform p) S] T Θ (v : WittCoordinateLift p Φ S),
      local_taylor_congruence.DifferentialGenericPoint 𝓜 (fun g => WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c g)) T Θ v → ev (padic_matrix_set_transform p) _ v Q = 0

def witt_vector_family_condition {γ Φ B ψ ζ : Type} {s : ℕ} (𝓜 : ProjectiveImageCriterion γ s Φ B) (β : ψ → Φ) (z : ψ → ζ → Option Φ)
    (p : ℕ) [Fact p.Prime] (n k : ℕ) (c : γ → WittVector p (padic_matrix_set_transform p)) : Prop :=
  ∃ (m : ℕ) (R : Fin m → ψ → Pol_101 (padic_matrix_set_transform p) fun _ : ζ => n), (∀ i f, R i f ∈ weight_filtration_1 p _ _ 1 k) ∧
    ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (padic_matrix_set_transform p) S] T Θ (v : WittCoordinateLift p Φ S),
      local_taylor_congruence.DifferentialGenericPoint 𝓜 (fun g => WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c g)) T Θ v →
      ∃ q : Fin m → S, (∀ i f, q i = padic_coordinate_eval (v (β f)) (R i f) fun j => (z f j).elim 0 v) ∧
        (Function.Injective (ev (padic_matrix_set_transform p) (fun _ : Fin s => n) T) → q ≠ 0)

def ConjugateFrameSections : Prop := ∀ (γ Φ B ψ ζ : Type) [Fintype Φ] [Fintype ψ] [Nonempty ψ] [Fintype ζ] (s : ℕ)
  (𝓜 : ProjectiveImageCriterion γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)) (β : ψ → Φ) (z : ψ → ζ → Option Φ) (n : ℕ),
  projective_ideal_condition 𝓜 I → projective_ideal_condition_1 𝓜 I → 0 < n → ∃ D' : ℕ, ∀ k a : ℕ, ∃ e : ℕ, ∀ (p : ℕ) [Fact p.Prime], e < p →
    ∀ c : γ → WittVector p (padic_matrix_set_transform p), graded_configuration_bound I c → witt_vector_family_condition 𝓜 β z p n k c →
      ∃ (m : ℕ) (A : Fin m → Pol_101 (padic_matrix_set_transform p) fun _ : Fin s => n) (R : Fin m → ψ × Φ → Pol_101 (padic_matrix_set_transform p) fun _ : ζ ⊕ Option Φ => n)
        (h : MvPolynomial (Fin s) (padic_matrix_set_transform p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧
        (∀ i, A i ∈ weight_filtration_1 p _ _ 1 e ∧ ∀ f, R i f ∈ weight_filtration_1 p _ _ 1 e) ∧
        ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (padic_matrix_set_transform p) S] T Θ (v : WittCoordinateLift p Φ S),
          local_taylor_congruence.DifferentialGenericPoint 𝓜 (fun g => WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c g)) T Θ v →
          ∃ q : Fin m → S, (∀ i f, q i = padic_coordinate_eval (v (β f.1) ^ a * v f.2 ^ D') (R i f)
              (Sum.elim (fun j => (z f.1 j).elim 0 v) fun o => o.elim 1 v * v (𝓜.inv f.2))) ∧
            ev (padic_matrix_set_transform p) _ T (disjoint_average_norm_dist_bounds p (fun _ : Fin s => n) _ h) = ∑ i, ev (padic_matrix_set_transform p) _ T (A i) * q i
def intermediate_field_arithmetic_condition_1 : Prop :=
  number_field_descent_condition_14 → local_taylor_congruence.polynomial_interpolation_condition_3 → local_taylor_congruence.mv_polynomial_degree_condition_3 → local_taylor_congruence.polynomial_degree_bound_5 → ConjugateFrameSections

def field_vector_matrix_condition (X : FieldWithFinitelyGeneratedSubfield) {ψ ζ : Type} (β : ψ → X.K) (z : ψ → ζ → X.K) (n k : ℕ) : Prop :=
  ∃ (S G : Finset X.K), (∀ y ∈ S, y ∈ X.κ) ∧ ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c : X.K → WittVector p (padic_matrix_set_transform p),
    ∃ (m : ℕ) (R : Fin m → ψ → Pol_101 (padic_matrix_set_transform p) fun _ : ζ => n), (∀ i f, R i f ∈ weight_filtration_1 p _ _ 1 k) ∧
      ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (padic_matrix_set_transform p) Ω] (A : Subring X.K) (χ : A →+* WittVector p Ω)
        (hβ : ∀ f, β f ∈ A) (hz : ∀ f j, z f j ∈ A) (hT : ∀ i, X.T i ∈ A), (∀ y ∈ G, y ∈ A) →
        (∀ y ∈ S, ∃ hy : y ∈ A, χ ⟨y, hy⟩ = WittVector.map (algebraMap (padic_matrix_set_transform p) Ω) (c y)) →
        ∃ q : Fin m → Ω, (∀ i f, q i = padic_coordinate_eval (χ ⟨β f, hβ f⟩) (R i f) fun j => χ ⟨z f j, hz f j⟩) ∧
          (Function.Injective (ev (padic_matrix_set_transform p) (fun _ : Fin X.s => n) fun i => χ ⟨X.T i, hT i⟩) → q ≠ 0)

def bounded_coordinates_of_place_selection_height : Prop := ∀ (X : FieldWithFinitelyGeneratedSubfield) (ψ ζ : Type) [Fintype ψ] [Fintype ζ] (β : ψ → X.K) (z : ψ → ζ → X.K)
  (n k : ℕ), 0 < n → (∀ f, β f ≠ 0) → field_vector_matrix_condition X β z n k →
    ∃ S G : Finset X.K, (∀ y ∈ S, y ∈ X.κ) ∧ ∀ δ > (0 : ℝ), ∀ (C : ℝ) (d : ℕ), ∃ e : ℕ, ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (E : Type) [Field E] [NumberField E], finrank ℚ E = d → ∀ (y : FieldValuedPoint X.K E) (J : ℝ) (a : InfinitePlace E → ψ)
        (b : FinitePlace E → ψ), (∀ g ∈ G, g ∈ y.A) → 1 + Real.log |(discr E : ℝ)| ≤ ρ * J →
        (∀ g ∈ S, ht (y.val g) ≤ ρ * J) → (∀ g ∈ G, ht (y.val g) ≤ C * J) →
        (∀ (w : FinitePlace E) j, w (y.val (z (b w) j)) ≤ 1) → (∀ (w : InfinitePlace E) j, w (y.val (z (a w) j)) ≤ 1) →
        δ * J ≤ place_selection_height (fun f => y.val (β f)) a b → bounded_field_coordinates e (r * J) fun i => y.val (X.T i)
def intermediate_field_descent_condition_6 : Prop := ∀ (X : FieldWithFinitelyGeneratedSubfield) (γ : Type) (c : γ → X.K) (G : Finset X.K), 0 < X.s →
  X.κ = IntermediateField.adjoin ℚ (Set.range c) → ∃ (Φ : Type) (_ : Fintype Φ) (𝓜 : ProjectiveImageCriterion γ X.s Φ Unit) (ϑ : X.K)
    (v : Φ → X.K) (A : Subring X.K) (hc : ∀ j, c j ∈ A) (wed_100 : ∀ f, v f ∈ A),
    projective_ideal_condition 𝓜 (ParametricPolynomialPresentation.witt_constraint_polynomials c) ∧ projective_ideal_condition_1 𝓜 (ParametricPolynomialPresentation.witt_constraint_polynomials c) ∧ local_taylor_congruence.DifferentialGenericPoint 𝓜 c X.T ϑ v ∧
    (∀ g ∈ G, g = 0 ∨ ∃ f, v f = g) ∧
    ∀ (S : Type) [CommRing S] (c' : γ → S) T Θ (v' : Φ → S), graded_configuration_bound (ParametricPolynomialPresentation.witt_constraint_polynomials c) c' →
      local_taylor_congruence.DifferentialGenericPoint 𝓜 c' T Θ v' → ∃ χ : A →+* S, (∀ j, χ ⟨c j, hc j⟩ = c' j) ∧ ∀ f, χ ⟨v f, wed_100 f⟩ = v' f
def number_field_tower_bound_1 : Prop :=
  intermediate_field_descent_condition_6 → ConjugateFrameSections → ArithmeticReduction.etale_chart_absolute_value_condition → (degree_predicate fun _ => True) → bounded_coordinates_of_place_selection_height

end w_arith.IndependentTriple

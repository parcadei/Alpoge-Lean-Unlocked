import P.DerivationFinsetProd_M31363
import P.AuxiliaryPolynomialBounds_M96979
import P.ScaledRootBound_M31546
import P.ExistsRingMapsWithNilpotentImages_M58304

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.analytic_descent_1
open Matrix Complex MvPolynomial finite_scale_index finite_scale_index.H finite_scale_index.IsHypersurfacePresentation NumberField
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ClosedProjectiveEmbedding polynomial_valuation_bound_3)
open SiegelGeometry.weighted_degree_sequence_condition (preserves_tagged_data)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open PolynomialMatrix_4 (E)
open finite_scale_index.H.ValuedFieldIntegration (ConvexEquivariantParametrization)

def WeightedIrreducibilityBounds {σ L : Type} [Field L] (T : σ → L) (a : L) (X : ℕ) : Prop := ∃ p, polynomial_valuation_bound_3 p X ∧ p.eval₂ (eval_int_mv_polynomial T) a = 0
def matrix_bound_le_polynomial_bound : Prop := ∀ j R, ContainsSpecialLinear_1 R → R + 2 * j ≤ E 1 R → E j R ≤ A 3 R
def complexity_derivative_condition : Prop := ∀ (σ τ L : Type) [Fintype σ] [Fintype τ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L) (w : τ → L) a (X ν : ℕ),
  ContainsSpecialLinear_1 X → Fintype.card τ ≤ X → 0 < ν → ν ≤ X → (∀ i, WeightedIrreducibilityBounds T (ν * w i) X) → WeightedIrreducibilityBounds w a X → WeightedIrreducibilityBounds T (ν ^ SiegelGeometry.scalar_extension_condition_1.IntegralSpecialization_1.definable_coordinate_bounds X * a) (E 1 X)
def matrix_descent_1 : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L) (X : ℕ), ContainsSpecialLinear_1 X →
  (∀ (q : Polynomial (MvPolynomial σ ℤ)) a, q.natDegree ≤ X → (∀ k, ClosedProjectiveEmbedding (q.coeff k) X (2 ^ X)) → q.eval₂ (eval_int_mv_polynomial T) a = 0 →
    WeightedIrreducibilityBounds T (eval_int_mv_polynomial T q.leadingCoeff * a) (E 1 X)) ∧
  ∀ s : Finset L, s.card ≤ X → (∀ a ∈ s, WeightedIrreducibilityBounds T a X) → (∃ p, polynomial_valuation_bound_3 p (E 1 X) ∧ ∀ a ∈ s, p.eval₂ (eval_int_mv_polynomial T) a = 0) ∧
    ∃ F, F ≠ 0 ∧ ClosedProjectiveEmbedding F (E 1 X) (2 ^ E 1 X) ∧ ∀ a ∈ s, WeightedIrreducibilityBounds T (eval_int_mv_polynomial T F / a) (E 2 X)
structure BoundedSpecialization {κ : Type} (s : κ → ℂ) (G : ConvexEquivariantParametrization κ) (pt : divisor_section_space_1 G.x →+* ℂ) (X Z : ℕ) : Prop where
  le : G.n ≤ X ∧ G.M ≤ X
  int : ∀ i, WeightedIrreducibilityBounds G.x (G.M * G.ξ i) X
  cont_diff_and_polynomial_of_linear_generators : ∀ j, WeightedIrreducibilityBounds G.ξ (G.x j) X
  ev : ∀ i, val pt (G.ξ i) = s i
  field_tower_derivation_property_of_uniformity : ∀ a, WeightedIrreducibilityBounds G.x a Z → val pt a = 0 → a = 0
  rel : ∀ f : MvPolynomial κ ℤ, ClosedProjectiveEmbedding f X (2 ^ X) → aeval s f = 0 → aeval G.ξ f = 0
  alg : ∀ P : MvPolynomial κ ℂ, ZeroFreePolydisc X P → eval s P = 0 → eval (fun i => G.j (G.ξ i)) P = 0
def power_series_subspace_bound_transfer : Prop := ∀ (κ : Type) [Fintype κ] (s : κ → ℂ) (k R : ℕ), ContainsSpecialLinear_1 R → Fintype.card κ ≤ R →
  ∃ G pt X, R ≤ X ∧ X ≤ E ((k + R + 9) * (R + 1)) R ∧ G.n ≤ R ∧ BoundedSpecialization s G pt X (E k X)
def bounded_finset_enlargement_of_alg_indep : Prop := ∀ (n : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : Fin n → K) (Φ : Finset K) (X Y : ℕ), ContainsSpecialLinear_1 X → n ≤ X →
  E (20 * n + 20) X ≤ Y → AlgebraicIndependent ℚ x → Φ.card ≤ X → (∀ φ ∈ Φ, φ ≠ 0 ∧ WeightedIrreducibilityBounds x φ X) → ∃ (Ψ : Finset K) (N e : ℕ),
    Φ ⊆ Ψ ∧ 0 < N ∧ 0 < e ∧ N ≤ Y ∧ e ≤ Y ∧ Ψ.card ≤ Y ∧ (∀ ψ ∈ Ψ, ψ ≠ 0 ∧ WeightedIrreducibilityBounds x ψ Y) ∧
      ∀ a, ∃ t : Fin n → K, weighted_tuple_condition Ψ N e a t ∧ ∀ ψ ∈ Ψ, WeightedIrreducibilityBounds t (N * ψ) Y
def eval_zero_set_volume_zero : Prop := ∀ n R : ℕ, ContainsSpecialLinear_1 R → n ≤ R → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin n → L) (κ : Type) [Fintype κ]
  (x : κ → L) (Y : ℕ), IsTranscendenceBasis ℚ T → 2 ≤ Y → Fintype.card κ ≤ Y → (∀ i, SiegelGeometry.scalar_extension_condition_1.finite_place_sum T (x i) Y (2 ^ Y)) →
  Module.finrank (matrix_submodule T) (IntermediateField.adjoin (matrix_submodule T) (Set.range x)) ≤ Y → (∀ φ : divisor_section_space_1 T →+* ℂ, ∃ i, val φ (x i) ≠ 0) →
  ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ E 2 R ∧ ∀ 𝔪 : Ideal (mem_valuation_subring_of_over T), 𝔪.IsPrime → (∀ i h, ⟨x i, h⟩ ∈ 𝔪) → (N : mem_valuation_subring_of_over T) ∈ 𝔪
def bounded_degree_extension_containing_integral : Prop := ∀ (ζ : ℂ) R, ContainsSpecialLinear_1 R → IsIntegral ℤ ζ → is_dependent_over_set R ζ → ∃ c : ℕ, c ≤ E 5 R ∧ 0 < c ∧ U.analytic_image_condition c ζ ∧
  (∀ O σ, O.valuation (c : ℂ) = 1 → preserves_tagged_data O σ → σ ζ = ζ) ∧
  ∀ (k : Equ_100) [NumberField k], ∃ (k' : Equ_100) (_ : NumberField k'), k ≤ k' ∧ ζ ∈ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * c

variable {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) (ζ : ℂ)
def valuation_bound_at_scale (R : ℕ) : Prop := ∀ c₀, ∃ 𝓟 : Set (MvPolynomial (Fin (C.r 3)) ℂ), (∀ P ∈ 𝓟, ZeroFreePolydisc R P) ∧ ∀ u, uniform_polynomial_criterion C u →
  ((∀ P ∈ 𝓟, eval u P = 0) ↔ ∃ x ∈ D.X, C.θ 3 x c₀ ≠ 0 ∧ exists_intermediate_field_with_indep_generators (C.θ 3) c₀ x = u)
def FiniteReductionBounds (R : ℕ) : Prop := ContainsSpecialLinear_1 R ∧ C.r 3 + 2 ≤ R ∧ is_dependent_over_set R ζ ∧ valuation_bound_at_scale C R
def level_complexity_condition (m c : ℕ) : Prop := ∀ l Y (Λ : iterated_ratio_closure C ζ m l Y), 2 ≤ Y → ∀ x ∈ D.X, ∀ c₀, C.θ 3 x c₀ ≠ 0 → ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ c ∧
  ∀ O : ValuationSubring ℂ, O.valuation (N : ℂ) = 1 → (∀ c, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ x c ∈ O) →
    (∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ x c) = 1) →
    ∀ ω ω', (∀ a, O.valuation (Λ.U c₀ x (a, ω) - Λ.U c₀ x (a, ω')) < 1) → ω = ω'
def valuation_scale_condition (t : Bool) (m₀ m c : ℕ) : Prop := ∀ y (k : Equ_100) (η : ℝ) U (N P : ℕ) v (𝒬 : Finset ℕ), C.GeneratedFunctionAlgebra k y →
  C.arithmetic_point_condition k y η → root_coordinate_condition D U y → D.HomogeneousMetricData U N v → 2 ≤ P → Module.finrank ℚ k ≤ P →
  (∀ p ∈ 𝒬, p.Prime ∧ ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ (CoprimeTripleSequence C y O ↔ ¬ t) ∧ (t → ∃ σ, preserves_tagged_data O σ ∧ ∃ a ∈ k, σ a ≠ a ∧ GeneralPosition_1 C k y)) →
  ∃ ℱ : Finset (Finset ℕ), ℱ.card ≤ P ^ c ∧ ∑ p ∈ 𝒬 \ ℱ.sup id, Real.log p ≤ η / P + P ^ c ∧ ∀ h_arg_7898 ∈ ℱ,
    ∃ (I : PairedCoordinateIndices C m) (x : _) (k' : Equ_100) (_ : NumberField k') (y' : Fin m → k') (w : _), x false = y ∧ EtaleSolution I ζ x (fun i => y' i) ∧
      y' I.z ≠ 0 ∧ Module.finrank ℚ k' ≤ P ^ c ∧ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y') ≤ P ^ c * (η + 1) ∧
      ∀ P', P ^ c ≤ P' → Is I P' y' ∧ padic_coordinate_condition I ζ m₀ c P' x y' v h_arg_7898 w
theorem exists_graded_valuation_bounds (t : Bool) : H.coordinate_neighborhood t ↔ universal_derivation_condition fun _ C ζ => ∀ m₀, graded_family_valuation_condition C → ∃ m c, valuation_scale_condition C ζ t m₀ m c := Iff.rfl
def continuous_measure_condition : Prop := universal_derivation_condition fun _ C ζ => ∀ m R, FiniteReductionBounds C ζ R → m ≤ R → level_complexity_condition C ζ m (A 3 R)
open Classical in
def signed_level_compact_cover_criterion : Prop := universal_derivation_condition fun D C ζ => ∀ (m₀ n N e M X : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (j : K →+* ℂ)
  (Ψ : Finset K) (t : Fin n → K) (b : Option (Fin (C.r 3)) → K) c₀, ∀ p ∈ D.X, graded_family_valuation_condition C → 0 < N → 0 < e → 0 < M → C.θ 3 p c₀ ≠ 0 →
  IsTranscendenceBasis ℚ t → (∀ o, b o ∈ insert 0 Ψ ∧ j (b o) = M * o.elim ζ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ p)) →
  ContainsSpecialLinear_1 X → C.r 3 + m₀ + n + N + e + M + Ψ.card < X → level_complexity_condition C ζ m₀ X → (∀ ψ ∈ Ψ, WeightedIrreducibilityBounds t (N * ψ) X) →
  ∀ a m (I : PairedCoordinateIndices C m) (s : K → Fin m) (s' : Fin n → Fin m) x (k : Equ_100) [NumberField k] (y : Fin m → k) U (N₀ P : ℕ) v
    (𝒬 : Finset ℕ) (w : ℕ → ValuationSubring k), weighted_tuple_condition Ψ N e a t → I.c₀ = c₀ → ¬ I.t → EtaleSolution I ζ x (fun i => y i) → E 9 X ≤ P → y I.z ≠ 0 →
    root_coordinate_condition D U (x false) → D.HomogeneousMetricData U N₀ v → (∀ f : MvPolynomial ↥(insert 0 Ψ) ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => y (s ψ.1)) f = 0) →
    (∀ o, y (s (b o)) = M * y (o.elim I.ζ (I.u false))) → (∀ i, y (s (t i)) = y I.z ^ a (t i) * y (s' i)) →
    (∀ p ∈ 𝒬, p.Prime ∧ (w p).valuation (p : k) < 1 ∧ (∀ i, y i ∈ w p) ∧
      (∀ ψ ∈ Ψ, a ψ < P ∧ (w p).valuation (y (s ψ)) = (w p).valuation (y I.z) ^ a ψ) ∧ ∃ (π : k) (i : ℕ), 0 < i ∧ i ≤ P ∧
        (w p).valuation π < 1 ∧ (∀ z, (w p).valuation z < 1 → (w p).valuation z ≤ (w p).valuation π) ∧
        (w p).valuation (y I.z) = (w p).valuation π ^ i) → padic_coordinate_condition I ζ m₀ (E 9 X) P x y v 𝒬 w
def coordinate_neighborhood (t : Bool) : Prop := universal_derivation_condition fun _ C ζ => ∀ m₀ R, FiniteReductionBounds C ζ R → m₀ ≤ R → graded_family_valuation_condition C → ∃ m c, m ≤ A 9 R ∧ c ≤ A 9 R ∧ valuation_scale_condition C ζ t m₀ m c
def continuous_measure_of_matrix_descent : Prop := matrix_bound_le_polynomial_bound → matrix_descent_1 → power_series_subspace_bound_transfer → eval_zero_set_volume_zero → finite_equations_for_tangent_minor_image → valuation_approximation_condition_2 → continuous_measure_condition
def field_continuity_condition : Prop := matrix_descent_1 → valuation_extension_condition_9 → valuation_approximation_condition_2 → valuative_polynomial_condition → arithmetic_valuation_condition_7 → N.valuation_extension_condition_16 → signed_level_compact_cover_criterion
def coordinate_neighborhood_of_height_and_valuation : Prop := matrix_bound_le_polynomial_bound → bounded_degree_extension_containing_integral → continuous_measure_condition → valuation_extension_condition_9 → SiegelGeometry.weighted_degree_sequence_condition.polynomial_arithmetic_valuation_condition → SiegelGeometry.weighted_degree_sequence_condition.theta_field_condition → coordinate_neighborhood true
def analytic_system_condition : Prop := matrix_bound_le_polynomial_bound → complexity_derivative_condition → matrix_descent_1 → power_series_subspace_bound_transfer → bounded_finset_enlargement_of_alg_indep → bounded_degree_extension_containing_integral → continuous_measure_condition → signed_level_compact_cover_criterion → SiegelGeometry.weighted_degree_sequence_condition.eventual_linear_change_height_criterion → SiegelGeometry.weighted_degree_sequence_condition.theta_field_condition → coordinate_neighborhood false
end PolynomialMethods.analytic_descent_1

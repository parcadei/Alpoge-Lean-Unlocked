import P.ExistsIntegralModelAtLevel_M90412
import P.RationalUltrascale_M19765

noncomputable section

namespace w_arith.ValuedFieldExtensions_5

open SmoothCurve_1 AlgebraicGeometry Polynomial IntermediateField KaehlerDifferential
open scoped TensorProduct

def valuation_restriction_property : Prop := ∃ (C : SmoothCurve_1 ℚ) (O : ValuationSubring ℚ) (𝒳 : Scheme.{0}) (_ : IsIntegral 𝒳)
  (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳), O ≠ ⊤ ∧ 3 ≤ C.prime_matrix_condition_of_siegel_geometry ∧ integral_model_level_condition C O 1 t i ∧ ¬integral_model_level_condition C O 0 t i

namespace EquivariantVectorCovectorFamily

section

variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)

structure FiniteNormalizationCriterion (ψ : K) (a : O[X]) : Prop where
  fin : Module.Finite (Algebra.adjoin O {ψ}) (integralClosure (Algebra.adjoin O {ψ}) K)
  exists_valuation_extension_adjoin : IsFractionRing (exists_seq_lift_with_algebraic_extension O ψ) K
  red : ∀ (k : Type) [Field k] [Algebra O k], _root_.IsReduced (k ⊗[O] exists_seq_lift_with_algebraic_extension O ψ)
  aev_100 : ∃ δ : Derivation O (exists_seq_lift_with_algebraic_extension O ψ) (exists_seq_lift_with_algebraic_extension O ψ), δ ≠ 0 ∧ relative_derivation_condition_1 δ ∧ mordell_derivation_hypothesis δ ∧
    ∀ (k : Type) [Field k] [Algebra O k], Nonempty ({p : exists_seq_lift_with_algebraic_extension O ψ →ₐ[O] k // ∀ b, p (δ b) = 0} ≃
      {c : k // aeval c a = 0 ∧ aeval c a.derivative = 0})

def quadratic_generator_presentation (x y : K) (a : F[X]) : Prop := Transcendental F x ∧ adjoin F {x, y} = ⊤ ∧ y ^ 2 = aeval x a ∧ y ∉ F⟮x⟯

end

def polynomial_representation_condition_1 : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)
  [IsDiscreteValuationRing O] (x y : K) (a : O[X]), IsUnit (2 : O) → quadratic_generator_presentation x y (a.map O.subtype) → Squarefree a →
    ∀ z : K, z ∈ exists_seq_lift_with_algebraic_extension O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y

def valuation_comparison_condition_56 : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)
  [IsDiscreteValuationRing O] (x y : K) (a : O[X]), IsUnit (2 : O) → quadratic_generator_presentation x y (a.map O.subtype) → Squarefree a →
  (∃ n, IsUnit (a.coeff n)) → Algebra.FormallyUnramified O (O[X] ⧸ Ideal.span {a, a.derivative}) → FiniteNormalizationCriterion O x a

def exists_quartic_model_with_laurent_embedding : Prop := ∀ a : ℚ[X], Squarefree a → a.natDegree = 8 → ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K)
  (x y : K), quadratic_generator_presentation x y a ∧ quadratic_generator_presentation x⁻¹ (y / x ^ 4) a.reverse ∧ IsFunctionField_1 ℚ K ∧
    LinearIndependent ℚ (fun i : Fin 3 => (x ^ i.1 / y) • D ℚ K x) ∧
      ∀ i : Fin 3, (x ^ i.1 / y) • D ℚ K x ∈ joint_arithmetic_bounds ℚ K

def ExtValProp : Prop := ∃ (O : ValuationSubring ℚ) (_ : IsDiscreteValuationRing O) (a : O[X]), O ≠ ⊤ ∧ IsUnit (2 : O) ∧
  a.Monic ∧ a.natDegree = 8 ∧ Squarefree (a.map O.subtype) ∧ Squarefree a ∧ Squarefree a.reverse ∧
  Algebra.FormallyUnramified O (O[X] ⧸ Ideal.span {a, a.derivative}) ∧ IsCoprime a.reverse a.reverse.derivative ∧
  (∀ (k : Type) [Field k] [Algebra O k] (c : k), aeval c a = 0 → aeval c a.derivative = 0 → c = 0) ∧
  ¬IsUnit (a.coeff 0) ∧ ¬IsUnit (a.coeff 1)

def intermediate_field_valuation_extension_condition_3 : Prop := ∀ (A B : Type) [CommRing A] [CommRing B] [IsDomain B] [Algebra A B] (δ : Derivation A B B),
  relative_derivation_condition_1 δ → δ ≠ 0 → ∀ (p : Ideal B) [p.IsPrime],
    Algebra.FormallySmooth A (Localization.AtPrime p) ↔ ∃ b, δ b ∉ p

def FinitePadicDifferentialData : Prop := ∀ (O B : Type) [CommRing O] [CommRing B] [Algebra O B] [Nontrivial B] (𝒳 : Scheme.{0})
  [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) (j : Spec (.of B) ⟶ 𝒳) [IsOpenImmersion j] (δ : Derivation O B B),
  CategoryTheory.CategoryStruct.comp j t = spec (algebraMap O B) → δ ≠ 0 → relative_derivation_condition_1 δ → mordell_derivation_hypothesis δ →
    ∃ θ, regular_differential_on t j.opensRange θ

def valuation_tower_condition_7 : Prop := ∀ (F K : Type) [Field F] [PerfectField F] [Field K] [Algebra F K] (O : ValuationSubring F)
  (x : K) (a a' : O[X]), IsFunctionField_1 F K → Transcendental F x → FiniteNormalizationCriterion O x a → FiniteNormalizationCriterion O x⁻¹ a' →
  IsCoprime a' a'.derivative → ∃ (C : SmoothCurve_1 F) (𝒳 : Scheme.{0}) (_ : IsIntegral 𝒳) (t : 𝒳 ⟶ Spec (.of O))
    (i : C.X ⟶ 𝒳), Nonempty (C.field ≃ₐ[F] K) ∧ ∀ ν : ℕ, integral_model_level_condition C O ν t i ↔
      ∀ (k : Type) [Field k] [Algebra O k], {c : k | aeval c a = 0 ∧ aeval c a.derivative = 0}.encard ≤ ν

def valuation_fiber_condition_1 : Prop := polynomial_representation_condition_1
def valued_subfield_condition_18 : Prop := witt_homogeneous_certificate.exists_derivation_intertwining_aeval → polynomial_representation_condition_1 → valuation_comparison_condition_56
def quartic_model_of_slope_and_height_bounds : Prop := SlopeComparisonHypotheses → exists_quartic_model_with_laurent_embedding
def valuation_support_condition_1 : Prop := ExtValProp
def valuation_reduction_condition_3 : Prop := witt_homogeneous_certificate.polynomial_map_family_condition → witt_homogeneous_certificate.linear_system_solution_quot_size_bound → witt_homogeneous_certificate.number_field_height_condition → intermediate_field_valuation_extension_condition_3
def integral_valuation_implication : Prop := witt_homogeneous_certificate.linear_system_solution_quot_size_bound → FinitePadicDifferentialData
def valuation_tower_of_padic_differential_data : Prop := SlopeComparisonHypotheses → intermediate_field_valuation_extension_condition_3 → FinitePadicDifferentialData → valuation_tower_condition_7
def intermediate_valuation_condition_40 : Prop := SlopeComparisonHypotheses → valuation_comparison_condition_56 → exists_quartic_model_with_laurent_embedding → ExtValProp → valuation_tower_condition_7 → valuation_restriction_property

end EquivariantVectorCovectorFamily

end w_arith.ValuedFieldExtensions_5

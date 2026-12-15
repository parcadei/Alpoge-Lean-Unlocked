import P.RationalBoxApproximation_M61568
import P.AdjointOrbitApproximation_M11906
import P.BoundedLatticePairs_M83427

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace
open Matrix
open Lie (ProductFieldAutomorphism)

def polynomial_valuation_condition_13 : Prop := ∀ (p m : ℕ) (R : Type) [CommRing R] (t : Fin m → R), comm_ring_condition p R →
  (∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ Ideal.span {(p : R)}, f.Etale ∧
    ∀ i, f (MvPolynomial.X i) = Ideal.Quotient.mk _ (t i)) → ∀ (B : Type) [CommRing B] (I : Ideal B), IsAdicComplete I B →
  (p : B) ∈ I → ∀ (x : R →+* B ⧸ I) (τ : Fin m → B), (∀ i, Ideal.Quotient.mk I (τ i) = x (t i)) →
    ∃! x' : R →+* B, (Ideal.Quotient.mk I).comp x' = x ∧ ∀ i, x' (t i) = τ i
def ring_filtration_prime_polynomial_condition : Prop := ∀ n l (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l), growth_subalgebra.Std H → ∃ N : ℕ, 0 < N ∧ (∀ g : transform_compatible n ℂ, ProductFieldAutomorphism H.L g → g ^ N ∈ growth_subalgebra.G H ⊤ ⊤ ∧
  ∀ k ∈ growth_subalgebra.G H ⊤ (⊤ : Subring ℂ), g * k * g⁻¹ ∈ growth_subalgebra.G H ⊤ ⊤) ∧
  ∃ cl : transform_compatible n ℂ → Fin N, ∀ g g', ProductFieldAutomorphism H.L g → ProductFieldAutomorphism H.L g' → cl g = cl g' → g * g'⁻¹ ∈ growth_subalgebra.G H ⊤ ⊤
def multivariate_integrality_condition : Prop := ∀ n (L : IntegralLieBracket n) (α : transform_compatible n ℚ) (N : ℕ), (scaled_mul_mem_filtration L ℚ).det ≠ 0 → ProductFieldAutomorphism L α → 0 < N →
  (∀ i j, ((α - 1) i j / 3).den.Coprime 3) → ∃ s u : transform_compatible n ℂ, ProductFieldAutomorphism L s ∧ ProductFieldAutomorphism L u ∧ integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses α = s ^ N * u ^ N ∧
    ∀ W : Submodule ℂ (complex_coordinate_condition n ℂ), (∀ x, ∀ y ∈ W, ad L ℂ x *ᵥ y ∈ W) → (∀ y ∈ W, integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses α *ᵥ y ∈ W) → ∀ y ∈ W, s *ᵥ y ∈ W ∧ u *ᵥ y ∈ W
def local_number_field_condition_2 : Prop := ∀ n (L : IntegralLieBracket n), (scaled_mul_mem_filtration L ℚ).det ≠ 0 → ∃ c : ℕ, 0 < c ∧ ∀ (K : Type) [Field K] [CharZero K] (h : complex_coordinate_condition n K) (z : K),
  z ≠ 0 → (∃ s : Finset ℤ, Polynomial.aeval (ad L K h) (∏ i ∈ s, (Polynomial.X - Polynomial.C i : Polynomial ℤ)) = 0) →
  ∃ τ ∈ Submonoid.closure {u | ∃ x, IsNilpotent (ad L K x) ∧ u = IsNilpotent.exp (ad L K x)},
    ∀ (x : complex_coordinate_condition n K) (i : ℤ), ad L K h *ᵥ x = (i : K) • x → τ *ᵥ x = z ^ (c * i) • x
def polynomial_differentiation_condition : Prop := differential_family_condition_3 fun p _ _ _ H μ Λ R _ a A _ => ∀ m' (R' : Type) [CommRing R'] (a' : ScaledLaurentMonomialData _ m' R') (η : R' →+* R) Γ,
  a'.AffineRelationSystem p H μ Λ → valuation_transform_condition H Λ Γ → RingBifiltration H μ Γ → (∀ i, differential_transform_compatible H a a' (a.d i) (RingHom.id R) η Γ) → ∀ I (π : A) (x : R →+* A) y,
    BoundedMatrixComparison p I π → dist_le_of_observable_family_close (Ideal.span {π}) (x.comp η) y → ∃ x', dist_le_of_observable_family_close (Ideal.span {π}) x x' ∧ x'.comp η = y
def exists_compatible_level_operators : Prop := ∀ (D : IsHypersurfacePresentation) 𝔱, Top.is_admissible_form D → integral_matrix_polynomial_bound.ContainsSpecialLinear_1 D D.y₀ 𝔱 → E.UnitRatioConditions D ∧ ∃ (l : ℕ) (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis D.n l) (P : transform_compatible D.n ℂ), growth_subalgebra.Std H ∧
  IsUnit P ∧ (∀ i j, IsAlgebraic ℚ (P i j)) ∧ (∀ x, P * ad H.L ℂ x = ad D.L ℂ (P *ᵥ x) * P) ∧
    ∀ x, growth_subalgebra.LocalProjectiveCoordinates H x → P *ᵥ x ∈ Submodule.span ℂ (block_mem_lie_algebra_iff '' (derivation_residue_set 𝔱 : Set (complex_coordinate_condition D.n ℝ)))
def polynomial_reduction_condition_18 : Prop := ∀ (D : IsHypersurfacePresentation) 𝔱, Top.is_admissible_form D → integral_matrix_polynomial_bound.ContainsSpecialLinear_1 D D.y₀ 𝔱 → ∃ (c : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧ ∀ p (e : Loc p), c < p →
  e.v.σ ζ = ζ → (∀ h ∈ Submodule.span ℂ (block_mem_lie_algebra_iff '' (derivation_residue_set 𝔱 : Set (complex_coordinate_condition D.n ℝ))), (∀ (x : complex_coordinate_condition D.n ℂ) (l : ℂ), x ≠ 0 →
    ad D.L ℂ h *ᵥ x = l • x → ∃ k : ℤ, l = k) → ∃ δ', integral_matrix_polynomial_bound.Gal_100 e.w 𝔱 3 h δ') → good_reduction_at D p
def prime_polynomial_of_even_theta : Prop := growth_subalgebra.siegel_family_number_field_valuation_condition → growth_subalgebra.zilber_pink_height_bound_13 → ring_filtration_prime_polynomial_condition
def polynomial_bound_condition_12 : Prop := growth_subalgebra.witt_coordinate_lift_condition → multivariate_integrality_condition
def polynomial_bound_hypothesis_1 : Prop := growth_subalgebra.witt_coordinate_lift_condition → local_number_field_condition_2
def multivariate_polynomial_condition_24 : Prop := growth_subalgebra.siegel_family_number_field_valuation_condition → growth_subalgebra.eventual_linear_change_height_criterion → ranked_value_intermediate_field_condition → padic_intertwiner_criterion → is_admissible_selector → polynomial_differentiation_condition
def mv_polynomial_condition : Prop := growth_subalgebra.siegel_family_number_field_valuation_condition → growth_subalgebra.zilber_pink_height_bound_13 → growth_subalgebra.valuation_ring_membership_and_factorization → E.graded_fraction_analytic_polynomial_bound → fib_100.graded_fraction_analytic_extension_condition → automorphic_norm_condition_1 → exists_compatible_level_operators → polynomial_reduction_condition_18
end finite_scale_index.RankedValueSpace

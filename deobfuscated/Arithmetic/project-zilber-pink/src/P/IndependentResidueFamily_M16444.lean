import P.NormalizedWeightCoordinates_M71329
import P.WeightedIrreducibilityBounds_M56581
import P.FormalPointLift_M42851
import P.IntegralMatrixHypotheses_M67818

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.ArithmeticPolynomial_4
open Matrix finite_scale_index finite_scale_index.RankedValueSpace finite_scale_index.PadicLieComparison
open finite_scale_index.multivariate_polynomial_analytic_hypothesis (Pad_200)

def IndependentResidueFamily (R : ℕ) {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} (g : LocalSubgroupData D C) : Prop := HeightGrowthBounds D R ∧ C.r 3 ≤ R ∧ projective_point_field_condition g.s.L R ∧ projective_point_field_condition g.H₀.L R ∧
  (∀ i j, is_dependent_over_set R (g.P₀ i j)) ∧ g.N₀ ≤ R ∧ ∀ a ∈ g.𝒢, PolynomialMethods.C.FiniteMatrixPresentation R a
variable (F : ℕ → ℕ)
def theta_relation_condition (S : DerivationEmbeddingInvariance) : Prop := ∀ D R, HeightGrowthBounds D R → Top.is_admissible_form D → ∃ (g : LocalSubgroupData D (S.C D)) (ζ : ℂ), IndependentResidueFamily (F R) g ∧ is_dependent_over_set (F R) ζ ∧
  ∀ (p : ℕ) [Fact p.Prime] (v : Pad_200 p), F R < p → IntegralValuations_3.val_166 v → v.σ ζ = ζ → ∃ e : RationalMatrixAlgebraConditions D (S.C D) p, e.v = v ∧ e.toLocalSubgroupData = g
def valuation_bound_apply_pair : Prop := ∀ (σ τ : Type) [Fintype σ] [Fintype τ] R (x : σ → ℂ) (z : τ → ℂ) (X : ℝ), ContainsSpecialLinear_1 R → Fintype.card σ ≤ R → 2 ≤ X →
  (∀ i, tangent_size X (x i)) → ArithmeticProjectorData ℂ R x z → ∀ i, tangent_size (X ^ A 1 R) (z i)
def bounded_degree_field_witness : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] R (𝓡 : Set (MvPolynomial (κ ⊕ κ') ℚ)), ContainsSpecialLinear_1 R → Fintype.card κ ≤ R →
  Fintype.card κ' ≤ R → (∀ f ∈ 𝓡, ZeroFreePolydisc R f) → ∀ (x : κ → ℂ) (k : H.Equ_100) (X : ℝ), FiniteDimensional ℚ k → 2 ≤ X →
  (∀ i, x i ∈ k ∧ tangent_size X (x i)) → (∃ z : κ' → ℂ, ∀ f ∈ 𝓡, MvPolynomial.aeval (Sum.elim x z) f = 0) →
  ∃ (z : κ' → ℂ) (k' : H.Equ_100), k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ A 3 R * Module.finrank ℚ k ∧
    (∀ i, z i ∈ k' ∧ tangent_size (X ^ A 3 R) (z i)) ∧ ∀ f ∈ 𝓡, MvPolynomial.aeval (Sum.elim x z) f = 0
def bounded_product_principle (Q : ∀ {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} (s : HomogeneousMonomialCircuit) {K N}, integral_matrix_polynomial_bound.IntegerRingDomain C s.s K N → ℕ → Prop) : Prop :=
  ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) (s : HomogeneousMonomialCircuit) K N (g : integral_matrix_polynomial_bound.IntegerRingDomain C s.s K N) R, FiniteDimensional ℚ K → ContainsSpecialLinear_1 R → C.r 3 ≤ R → projective_point_field_condition s.s.L R → Q s g R
def etale_solution_specialization_lift : Prop := bounded_product_principle fun _ _ _ g R => ∀ n (υ : Fin n → g.R), PolynomialMethods.C.compatible_residue_maps R υ → (∀ l, PolynomialMethods.C.HasComplexityBound R υ (g.f l)) →
  ∀ x : g.R →+* ℂ, ArithmeticProjectorData ℂ (A 4 R) (x ∘ g.f) (x ∘ υ)
def product_locus_dimension_bound_1 : Prop := bounded_product_principle fun {_ C} _ _ _ g R => ∀ ζ : ℂ, PolynomialMethods.C.FiniteMatrixPresentation R g → is_dependent_over_set R ζ → ∃ n ≤ R, ∃ r : Fin n → g.R,
  (∀ S : Subring g.R, (∀ i, r i ∈ S) → ∀ a, a ∈ S) ∧ ∀ x y E k η, g.power_series_evaluation_condition x y E → C.GeneratedFunctionAlgebra k y → C.arithmetic_point_condition k y η →
    ∃ k' : H.Equ_100, k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ A 5 R * Module.finrank ℚ k ∧
      ∀ i : Option _, i.elim ζ (x ∘ r) ∈ k' ∧ tangent_size (A 5 R * (η + 1)) (i.elim ζ (x ∘ r))
def polynomial_extension_condition : Prop := bounded_product_principle fun s K _ g R => ∀ d J, PolynomialMethods.C.FiniteMatrixPresentation R g → d ≤ R → J ≤ R →
  ∀ (X : ℝ) (x : g.R →+* ℂ) (ψ : g.R →+* MvPowerSeries (Fin d) ℂ) (W : complex_coordinate_condition s.s.N (MvPowerSeries (Fin d) ℂ)), 2 ≤ X →
    (∀ a, x (g.o a) = (a : K)) → FormalPointLift (d := d) s g x ψ W →
    (∀ j (ν : _ →₀ ℕ), ν.degree ≤ J → tangent_size X ((ψ (g.f j)).coeff ν)) → ∀ i (ν : _ →₀ ℕ), ν.degree ≤ J → tangent_size (X ^ A 7 R) ((W i).coeff ν)
def uniform_recursive_witness_bound : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) (g : LocalSubgroupData D C) R, IndependentResidueFamily R g → ∀ (q : ℕ) [Fact q.Prime], F R < q → ∀ a b : (transform_compatible D.n ℚ_[q])ˣ,
  (∀ x ∈ ({a, b} : Set _), x.1.map (algebraMap _ (PadicAlgCl q)) ∈ finite_scale_index.RankedValueSpace.B.U D.L (PadicAlgCl q)) → (a * b * a⁻¹ * b⁻¹).1 ∈ finite_scale_index.RankedValueSpace.B.U D.L ℚ_[q]

end PolynomialMethods.ArithmeticPolynomial_4

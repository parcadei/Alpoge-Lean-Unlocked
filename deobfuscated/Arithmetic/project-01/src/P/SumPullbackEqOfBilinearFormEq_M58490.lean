import P.Core_M98206
import P.CoefficientDegreeCondition_M05632
import P.AdmissibleSubobjectAction_M57335
import P.ChainOfInjectiveReindexing_M50399
import P.ExistsUniformTraceBound_M06476
import P.WittCoordinateLift_M82723

set_option linter.unusedSectionVars false
open Module Matrix ComplexArithmetic.K is_dependent_over_set int_106
noncomputable section
namespace finite_place_sum.K

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ}

structure ThetaAdditionLaw (E : ℚ → k) (θ : auxiliary_index_type n → k) : Prop where
  affine_map_intertwines : EvenThetaCharacter 2 E θ
  exists_shift_norm_prod_ge : ∀ a : Fin 4 → auxiliary_index_type n, 2 ^ Fintype.card n * ∏ i, θ (a i - (2 : ℚ)⁻¹ • ∑ j, a j) =
    ∑ b : FiniteRelationWitnesses n 2, E (auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three b) (∑ j, a j)) * ∏ i, θ (a i + exists_coordinate_slice_degree_lt_three b)

def derivation_y_eq (a : auxiliary_index_type n) : Prop := ∃ j : ℕ, 2 ^ j • a ∈ NondegenerateAdjointRepresentation n

def GermExpressionBound (θ : auxiliary_index_type n → k) : Prop := ∀ a, derivation_y_eq a → ∃ b, 2 • b ∈ NondegenerateAdjointRepresentation n ∧ θ (a + b) ≠ 0

def IntegralFieldRealization (E : ℚ → k) (θ θ' : auxiliary_index_type n → k) (a a' : auxiliary_index_type n) : Prop :=
  ∃ c : k, c ≠ 0 ∧ exists_homogeneous_polynomial_over_algebra 4 E θ a = c • exists_homogeneous_polynomial_over_algebra 4 E θ' a'

def CoordinateComplexityBounds (P : FiniteRelationWitnesses n r → Prop) : Prop := ∀ b : FiniteRelationWitnesses n r, ∃ b', 4 • (exists_coordinate_slice_degree_lt_three b' - exists_coordinate_slice_degree_lt_three b) ∈ NondegenerateAdjointRepresentation n ∧ P b'

def ProjectiveOrbitConditions {R : Type} [CommRing R] (e : R →+* ℂ) (y : FiniteRelationWitnesses n r → R) : Prop :=
  ∃ (c : ℂ) (Ω : Matrix n n ℂ), c ≠ 0 ∧ Adj_101 Ω ∧ ∀ b, EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing (exists_coordinate_slice_degree_lt_three b)) = c * e (y b)

def PairedRepresentationBounds {p : ℕ} [Fact p.Prime] (ε : Alg_100 →+* PadicAlgCl p) (y : FiniteRelationWitnesses n r → Alg_100) : Prop :=
  CoordinateComplexityBounds fun b => y b ≠ 0 ∧ ∀ b', ‖ε (y b')‖ ≤ ‖ε (y b)‖

def minpoly_eq_of_monic_irreducible (A : Matrix (n ⊕ n) (n ⊕ n) ℤ) (a : auxiliary_index_type n) : auxiliary_index_type n :=
  (fun i => (A.map Int.cast *ᵥ Sum.elim a.1 a.2) (.inl i),
    fun i => (A.map Int.cast *ᵥ Sum.elim a.1 a.2) (.inr i))

section
variable {l : ℕ} (m : Fin l → FiniteRelationWitnesses (Fin g) r) (f : Fin l → Fin g → ℤ)

def sum_100 (i i' : Fin g) : ℤ := ∑ j, (r * f j i + (m j).1 i) * (r * f j i' + (m j).1 i')

def row (ζ : k) (M : Fin g → Fin g → ℤ) : k :=
  ∑ f ∈ Fintype.piFinset fun _ : Fin l => Fintype.piFinset fun _ : Fin g =>
    Finset.Icc (-∑ i, M i i) (∑ i, M i i) with sum_100 m f = M,
      ζ ^ ∑ j, ∑ i, ((m j).1 i + 2 * r * f j i) * (m j).2 i

end

def BlockNormalFormConditions (ζ : k) (D : ℕ) (N : ℕ∞) (y : FiniteRelationWitnesses (Fin g) r → k) : Prop :=
  ∀ l ≤ D, ∀ x : (Fin l → FiniteRelationWitnesses (Fin g) r) → k,
    (∀ M, ((∑ i, M i i).toNat : ℕ∞) ≤ N → ∑ m, x m * row m ζ M = 0) → ∑ m, x m * ∏ j, y (m j) = 0

def reindex_sigma_of_admissible (g r : ℕ) : FiniteRelationWitnesses (Fin g) r ≃ Fin (r ^ g * r ^ g) :=
  (finFunctionFinEquiv.prodCongr finFunctionFinEquiv).trans finProdFinEquiv

end finite_place_sum.K

end

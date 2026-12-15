import P.FieldRangeLeOfRatiosGenerate_M71913

namespace is_dependent_over_set

open Matrix MvPolynomial ComplexArithmetic.K
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k]

abbrev auxiliary_index_type (n : Type) : Type := (n → ℚ) × (n → ℚ)

def auxiliary_polynomial_substitution_1 (a b : auxiliary_index_type n) : ℚ := a.1 ⬝ᵥ b.2 - a.2 ⬝ᵥ b.1

def NondegenerateAdjointRepresentation (n : Type) : AddSubgroup (auxiliary_index_type n) :=
  (AddSubgroup.pi Set.univ fun _ => AddSubgroup.zmultiples 1).prod
    (AddSubgroup.pi Set.univ fun _ => AddSubgroup.zmultiples 1)

def exists_coordinate_slice_degree_lt_three {m : ℕ} (b : FiniteRelationWitnesses n m) : auxiliary_index_type n := (fun i => (b.1 i : ℚ) / m, fun i => (b.2 i : ℚ) / m)

def chain_of_injective_reindexing (a : auxiliary_index_type n) : V n := (fun i => a.1 i, fun i => a.2 i)

structure EvenThetaCharacter (r : ℕ) (e : ℚ → k) (θ : auxiliary_index_type n → k) : Prop where
  add : ∀ s t, e (s + t) = e s * e t
  one : e 1 = -1
  even : ∀ a, θ (-a) = θ a
  eve_101 : ∀ a, ∀ l ∈ NondegenerateAdjointRepresentation n, θ (a + l) = e (l.1 ⬝ᵥ l.2 + auxiliary_polynomial_substitution_1 a l) * θ a
  exists_shift_norm_prod_ge : ∃ c : FiniteRelationWitnesses n r → ℚ, ∀ a : Fin (2 * r) → auxiliary_index_type n,
    r ^ Fintype.card n * ∏ i, θ (a i - (r : ℚ)⁻¹ • ∑ j, a j) =
      ∑ b, e (c b + auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three b) (∑ j, a j)) * ∏ i, θ (a i + exists_coordinate_slice_degree_lt_three b)

def coefficient_order_condition (r : ℕ) (θ : auxiliary_index_type n → k) : Prop := ∀ a, ∃ b, r • b ∈ NondegenerateAdjointRepresentation n ∧ θ (a + b) ≠ 0

def exists_homogeneous_polynomial_over_algebra (m : ℕ) (e : ℚ → k) (θ : auxiliary_index_type n → k) (a : auxiliary_index_type n) (b : FiniteRelationWitnesses n m) : k :=
  e (auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three b) (m • a)) * θ (m • a + exists_coordinate_slice_degree_lt_three b)

end is_dependent_over_set

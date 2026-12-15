module
public import P.MatrixSplittingConditions_M06465
public import P.PowDvdOfMemSupSpan_M29620

@[expose] public section

noncomputable section

namespace w_arith.quadratic_field_conjugate_height_bound

open NumberField Height IsDedekindDomain Real Module MvPolynomial AbcStatement_1 w_arith.AmpleCotangent_1.DifferentialCoordinateSystem

def block_relation_term {k n : ℕ} (j : Fin (k + 1)) : Fin (k + n + 1) := ⟨j, by omega⟩

def shifted_variable_index {k n : ℕ} (i : Fin n) : Fin (k + n + 1) := ⟨k + 1 + i, by omega⟩

def mem_and_valuation_lt_one_of_specialization {A : Type} {k n : ℕ} (ρ : Fin (k + 1) → A) (x : Fin n → A) : Fin (k + n + 1) → A := fun i =>
  if h : (i : ℕ) < k + 1 then ρ ⟨i, h⟩ else x ⟨i - (k + 1), by have := i.isLt; omega⟩

def auxiliary_coordinate_mv_polynomial_int {k n : ℕ} (a : Fin (k + 2)) : MvPolynomial (Fin (k + n + 1)) ℤ :=
  Fin.cases 0 (fun j => X (block_relation_term j)) a

def index_pairs (k : ℕ) : Finset (Fin (k + 1) × Fin (k + 1)) := Finset.univ.filter fun p => p.1 < p.2

def auxiliary_integral_polynomial_1 (k n : ℕ) : MvPolynomial (Fin (k + n + 1)) ℤ :=
  (∏ j : Fin (k + 1), X (block_relation_term j)) * (∏ p ∈ index_pairs k, (X (block_relation_term p.1) - X (block_relation_term p.2))) *
    ∏ i : Fin n, ∏ a : Fin (k + 2), (X (shifted_variable_index i) - auxiliary_coordinate_mv_polynomial_int a)

def auxiliary_variable_count (k n : ℕ) : ℕ := (k + 1) + (index_pairs k).card + n * (k + 2)

theorem auxiliary_polynomial_homogeneous (k n : ℕ) : (auxiliary_integral_polynomial_1 k n).IsHomogeneous (auxiliary_variable_count k n) := by
  have coefficient_linear_map_3 : ∀ (i : Fin n) (a : Fin (k + 2)),
      (X (shifted_variable_index i) - auxiliary_coordinate_mv_polynomial_int a : MvPolynomial (Fin (k + n + 1)) ℤ).IsHomogeneous 1 := by
    intro i a
    refine (isHomogeneous_X _ _).sub ?_
    cases a using Fin.cases with
    | zero => exact isHomogeneous_zero _ _ _
    | succ j => exact isHomogeneous_X _ _
  have h1 := IsHomogeneous.prod (Finset.univ : Finset (Fin (k + 1))) (fun j => X (block_relation_term j)) (fun _ => 1)
    (fun j _ => isHomogeneous_X (R := ℤ) (block_relation_term (n := n) j))
  have h2 := IsHomogeneous.prod (index_pairs k) (fun p => (X (block_relation_term p.1) - X (block_relation_term p.2) :
    MvPolynomial (Fin (k + n + 1)) ℤ)) (fun _ => 1) (fun p _ => (isHomogeneous_X _ _).sub (isHomogeneous_X _ _))
  have h3 := IsHomogeneous.prod (Finset.univ : Finset (Fin n)) (fun i => ∏ a : Fin (k + 2),
    (X (shifted_variable_index i) - auxiliary_coordinate_mv_polynomial_int a : MvPolynomial (Fin (k + n + 1)) ℤ)) (fun _ => k + 2)
    (fun i _ => by
      simpa using IsHomogeneous.prod (Finset.univ : Finset (Fin (k + 2))) _ (fun _ => 1) (fun a _ => coefficient_linear_map_3 i a))
  have := (h1.mul h2).mul h3
  simpa [auxiliary_integral_polynomial_1, auxiliary_variable_count, mul_comm] using this

def pair_of_derivation_basis_2 {k n : ℕ} (Q : FieldTuple (k + n)) {d : ℕ} (aev_100 : Basis (Fin d) Q.K (Derivation ℚ Q.K Q.K))
    (hg : aeval Q.x (auxiliary_integral_polynomial_1 k n) ≠ 0) : Pair where
  K := Q.K
  M := k + n
  x := Q.x
  x_zero := Q.x_zero
  x_ne := Q.x_ne
  integral_comparison_eq := Q.integral_comparison_eq
  n := d
  aev_100 := aev_100
  r := 1
  g := fun _ => auxiliary_integral_polynomial_1 k n
  deg := fun _ => auxiliary_variable_count k n
  homogeneous := fun _ => auxiliary_polynomial_homogeneous k n
  proper := ⟨0, hg⟩

def dedekind_number_field_bound_10 : Prop :=
  ∀ (k n e : ℕ) (ε : ℝ), 0 < ε → ∀ P₀ : Ideal (MvPolynomial (Fin (k + 1)) ℚ), P₀.IsPrime → X 0 - 1 ∈ P₀ →
    (∀ j, X j ∉ P₀) → (∀ j l, j ≠ l → X j - X l ∉ P₀) →
    ∃ (q : MvPolynomial (Fin (k + n + 1)) ℚ) (C : ℝ), q ∉ Ideal.map (rename (block_relation_term (n := n))) P₀ ∧
      ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L,
        (∀ G ∈ P₀, aeval ρ G = 0) → ∀ x : Fin n → L, aeval (mem_and_valuation_lt_one_of_specialization ρ x) q ≠ 0 →
          ∑ i, tuple_local_size ρ (x i) ≤ prime_power_weight_bound (coordinate_prime_support ρ ∪ ⋃ i, exceptional_prime_set_1 ρ (x i)) +
            ε * logHeight (mem_and_valuation_lt_one_of_specialization ρ x) + log |(discr L : ℝ)| + e * C

end w_arith.quadratic_field_conjugate_height_bound

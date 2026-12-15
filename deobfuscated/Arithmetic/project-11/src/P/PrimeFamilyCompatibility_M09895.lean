import P.ConstantSizeC_M35199
import P.AffineRelationSystem_M56484
import P.ExistsBoundedIntEvalNeZero_M71008
import P.MatrixListProdBound_M52671
import P.DisjointAverageNormDistBounds_M58801

section

noncomputable section
namespace ExplicitBounds_1.ArithmeticGrowth
open scoped NNReal BigOperators
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

section regular_level_log_bounds
def degree_constant_3 (k : ℕ) : ℝ := 1 / (12 * (k : ℝ) ^ 2)

def poly_growth_constant (k : ℕ) : ℝ := (k : ℝ) ^ 2 + k

def polynomial_weight_1 (k s j : ℕ) : ℝ := if j = 0 then 0 else 1 / (4 * poly_growth_constant k) *
    (degree_constant_3 k / (k : ℝ) ^ 2) ^ (s - j)

def real_place_factor_1 (k s : ℕ) : ℝ := polynomial_weight_1 k s 1 * degree_constant_3 k / (20 * (k : ℝ) ^ 2)

def coefficient_growth_factor_1 (k s j : ℕ) : ℝ := (1 + 2 * ((s - j : ℕ) : ℝ)) * real_place_factor_1 k s

def filtration_exponent (k s j : ℕ) : ℝ := real_place_factor_1 k s + poly_growth_constant k * ∑ i ∈ Finset.Ioc j s, polynomial_weight_1 k s i

def filtration_cutoff (k s j : ℕ) (N : ℝ) : ℕ := ⌊polynomial_weight_1 k s j * N⌋₊

def polynomial_growth_factor (k s j G : ℕ) : ℝ := G *
    (polynomial_weight_1 k s j - 2 * polynomial_weight_1 k s (j - 1) - 4 * real_place_factor_1 k s) - 4 * real_place_factor_1 k s

def polynomial_family_evaluation_bound_1 (k s j G : ℕ) : ℝ := max 0 (polynomial_growth_factor k s j G)

def weighted_degree_scale (k s j : ℕ) (γ' : ℝ) : ℝ := polynomial_weight_1 k s j * γ' + coefficient_growth_factor_1 k s j + real_place_factor_1 k s

def monomial_count_bound (k s : ℕ) : ℕ := ⌈(k : ℝ) / real_place_factor_1 k s⌉₊

def four_parameter_polynomial_complexity_bound (d n k s : ℕ) : ℕ := w_arith.ConstantTuple_1.fueter_polya_parameter_bound d n (monomial_count_bound k s)

def polynomial_weight_2 (k s j : ℕ) : ℝ :=
    ((k : ℝ) ^ 2 / (3 * degree_constant_3 k) + 2) ^ (j + 1) / (polynomial_weight_1 k s 1 * degree_constant_3 k)

end regular_level_log_bounds
def finite_type_polynomial_complexity_bound (ι : Type) [Fintype ι] (n s k : ℕ) : ℕ := four_parameter_polynomial_complexity_bound (Fintype.card ι) n k s

abbrev PrimeFamilyCompatibility (ι κ φ : Type) (s : ℕ) : Type := ι ⊕ κ ⊕ (Fin s × φ) ⊕ (Fin s × ι) ⊕ Unit

noncomputable instance (priority := high) h_arg_9049 (ι κ φ : Type) (s : ℕ) :
    DecidableEq (PrimeFamilyCompatibility ι κ φ s) := Classical.decEq _

abbrev FieldPointFunctor (ι : Type) (s B : ℕ) : Type := Unit ⊕ Fin s ⊕ (Fin s × (ι → Fin (B + 1)))

section paired_variable_data
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
def finite_ball_iteration_bound : PrimeFamilyCompatibility ι κ φ s → ℕ
  | .inr (.inr (.inl _)) => 1
  | _ => n

variable {ι κ φ s k}
variable (κ)
open Classical in
def level_indices (i : Fin s) : Finset (PrimeFamilyCompatibility ι κ φ s) :=
  Finset.univ.filter fun l => match l with
    | .inr (.inr (.inr (.inl (j, _)))) => j ≤ i
    | _ => True

open Classical in
def compatible_prime_families : Finset (PrimeFamilyCompatibility ι κ φ s) :=
  Finset.univ.filter fun l => match l with
    | .inr (.inl _) => True
    | .inr (.inr (.inr (.inr _))) => True
    | _ => False

open Classical in
def coordinate_lattice_pairs (i : Fin s) : BoundedLatticePairs (w_arith.SevenIndexConstraint (PrimeFamilyCompatibility ι κ φ s) (FieldPointFunctor ι s (finite_type_polynomial_complexity_bound ι n s k))) :=
  .fold_lattice_pairs (.atom (.t (.inr (.inr (i, fun _ => 0))) (level_indices κ i) (2 * real_place_factor_1 k s)))
    ((Finset.univ : Finset (ι → Fin (finite_type_polynomial_complexity_bound ι n s k + 1))).toList.map fun g =>
      .atom (.t (.inr (.inr (i, g))) (level_indices κ i) (2 * real_place_factor_1 k s)))

def bounded_parameter_pairs : BoundedLatticePairs (w_arith.SevenIndexConstraint (PrimeFamilyCompatibility ι κ φ s) (FieldPointFunctor ι s (finite_type_polynomial_complexity_bound ι n s k))) :=
    .atom (.t (.inl ()) (compatible_prime_families κ) (real_place_factor_1 k s))

end paired_variable_data
section derivation_bound_of_polynomial_system
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
open Classical in
def pointed_extension_substitution (n : ℕ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    FieldPointFunctor ι s (finite_type_polynomial_complexity_bound ι n s k) → PrimeFamilyCompatibility ι κ φ s → ℤ
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => z m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => eval z (u j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then z m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => (g m : ℤ)
    | .inr (.inl c) => eval (fun m => (g m : ℤ)) (ρ c)
    | .inr (.inr (.inl (j, f))) => eval (fun m => (g m : ℤ)) (u j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then (g m : ℤ) else 0
    | .inr (.inr (.inr (.inr _))) => 0

def lift_relation_term_to_ball_iteration (n : ℕ) (v : RelationTerm (fun _ : ι => n)) : RelationTerm (finite_ball_iteration_bound ι κ φ n s) :=
    ⟨(.inl v.1.1, v.1.2), v.2⟩

def padic_atlas_map (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) →ₐ[PrimeLocalAnalysis.padic_matrix_set_transform p] Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p)
    (finite_ball_iteration_bound ι κ φ n s) :=
  rename (lift_relation_term_to_ball_iteration (κ := κ) (φ := φ) (s := s) n)

end derivation_bound_of_polynomial_system
end ExplicitBounds_1.ArithmeticGrowth

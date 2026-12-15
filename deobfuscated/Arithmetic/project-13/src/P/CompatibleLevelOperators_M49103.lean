import P.ConstantSizeC_M35199

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.ConstantTuple_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

section regular_level_log_bounds
def assemble_modular_levels (k : ℕ) : ℝ := 1 / (12 * (k : ℝ) ^ 2)
def centralizer_commute_image (k : ℕ) : ℝ := (k : ℝ) ^ 2 + k
def tot_100 (k s j : ℕ) : ℝ := if j = 0 then 0 else 1 / (4 * centralizer_commute_image k) * (assemble_modular_levels k / (k : ℝ) ^ 2) ^ (s - j)
def period_point_functional (k s : ℕ) : ℝ := tot_100 k s 1 * assemble_modular_levels k / (20 * (k : ℝ) ^ 2)
def degree_weight_2 (k s j : ℕ) : ℝ := (1 + 2 * ((s - j : ℕ) : ℝ)) * period_point_functional k s
def polynomial_weight (k s j : ℕ) : ℝ := period_point_functional k s + centralizer_commute_image k * ∑ i ∈ Finset.Ioc j s, tot_100 k s i
def polynomial_scale_index (k s j : ℕ) (N : ℝ) : ℕ := ⌊tot_100 k s j * N⌋₊
def scaled_degree_difference_correction (k s j G : ℕ) : ℝ := G * (tot_100 k s j - 2 * tot_100 k s (j - 1) - 4 * period_point_functional k s) - 4 * period_point_functional k s
def real_polynomial_complexity_bound (k s j G : ℕ) : ℝ := max 0 (scaled_degree_difference_correction k s j G)
def degree_weight (k s j : ℕ) (γ' : ℝ) : ℝ := tot_100 k s j * γ' + degree_weight_2 k s j + period_point_functional k s
def polynomial_size_bound_5 (k s : ℕ) : ℕ := ⌈(k : ℝ) / period_point_functional k s⌉₊
def chart_repr_eventually_eq_comp (d n k s : ℕ) : ℕ := fueter_polya_parameter_bound d n (polynomial_size_bound_5 k s)
def degree_weight_3 (k s j : ℕ) : ℝ := ((k : ℝ) ^ 2 / (3 * assemble_modular_levels k) + 2) ^ (j + 1) / (tot_100 k s 1 * assemble_modular_levels k)
end regular_level_log_bounds

def derivation_pairing (ι : Type) [Fintype ι] (n s k : ℕ) : ℕ := chart_repr_eventually_eq_comp (Fintype.card ι) n k s

abbrev CompatibleLevelOperators (ι κ φ : Type) (s : ℕ) : Type := ι ⊕ κ ⊕ (Fin s × φ) ⊕ (Fin s × ι) ⊕ Unit
noncomputable instance (priority := high) h_arg_10624 (ι κ φ : Type) (s : ℕ) : DecidableEq (CompatibleLevelOperators ι κ φ s) :=
    Classical.decEq _

abbrev analytic_ideal_condition_1 (ι : Type) (s B : ℕ) : Type := Unit ⊕ Fin s ⊕ (Fin s × (ι → Fin (B + 1)))

section paired_variable_data
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)

def summand_degree : CompatibleLevelOperators ι κ φ s → ℕ
  | .inr (.inr (.inl _)) => 1
  | _ => n

variable {ι κ φ s k}

variable (κ)
open Classical in
def valuation_test_family (i : Fin s) : Finset (CompatibleLevelOperators ι κ φ s) :=
  Finset.univ.filter fun l => match l with
    | .inr (.inr (.inr (.inl (j, _)))) => j ≤ i
    | _ => True
open Classical in
def compatible_level_operator_set : Finset (CompatibleLevelOperators ι κ φ s) :=
  Finset.univ.filter fun l => match l with
    | .inr (.inl _) => True
    | .inr (.inr (.inr (.inr _))) => True
    | _ => False
variable {κ}

variable (κ)
def level_lattice_pair (i : Fin s) : BoundedLatticePairs (SevenIndexConstraint (CompatibleLevelOperators ι κ φ s) (analytic_ideal_condition_1 ι s (derivation_pairing ι n s k))) :=
  .atom (.t (.inr (.inl i)) (valuation_test_family κ i) (period_point_functional k s))
def level_operator_lattice_pairs : BoundedLatticePairs (SevenIndexConstraint (CompatibleLevelOperators ι κ φ s) (analytic_ideal_condition_1 ι s (derivation_pairing ι n s k))) := .atom (.t (.inl ()) (compatible_level_operator_set κ) (period_point_functional k s))

variable (ι φ s k)

end paired_variable_data

section derivation_bound_of_polynomial_system
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
open Classical in
def integer_constraint_entry (n : ℕ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    analytic_ideal_condition_1 ι s (derivation_pairing ι n s k) → CompatibleLevelOperators ι κ φ s → ℤ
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

def include_relation_term (n : ℕ) (v : RelationTerm (fun _ : ι => n)) : RelationTerm (summand_degree ι κ φ n s) := ⟨(.inl v.1.1, v.1.2), v.2⟩
def exists_map_of_aeval_eq_zero_iff (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) →ₐ[PrimeLocalAnalysis.padic_matrix_set_transform p] Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ φ n s) :=
  rename (include_relation_term (κ := κ) (φ := φ) (s := s) n)
end derivation_bound_of_polynomial_system

end w_arith.ConstantTuple_1

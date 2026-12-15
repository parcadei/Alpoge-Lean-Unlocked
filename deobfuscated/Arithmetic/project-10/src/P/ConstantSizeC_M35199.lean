import P.VanishingOfOppositeLinearForms_M23309

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.ConstantTuple_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

def constantSizeC_1 (k : ℕ) : ℕ := 2 ^ 2 ^ 2 ^ (k + 4)

def quadratic_update_recursive_bound : ℕ → ℕ → ℕ
  | 0, _ => 0
  | l + 1, M => 2 * M + quadratic_update_recursive_bound l (8 * (2 * M + 1) ^ 2)

def fueter_polya_parameter_bound (d n M : ℕ) : ℕ := quadratic_update_recursive_bound (n * d) M

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]

def packing_polynomial_bounds (s k Q : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ l, derivation_finset_prod (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) ∧
  (∀ i, has_negligible_height k Q J (ρ i) ∧ eval z (ρ i) = 0) ∧
  (∀ j < s, (∀ f, has_negligible_height k Q J (u j f) ∧ g j f ≤ k ∧ 0 < eval z (u j f) ∧
        derivation_finset_prod (eval z (u j f)) ≤ J / 4) ∧ Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (derivation_finset_prod (eval z (u j f)) / J))

def weighted_polynomial_family (n s k p : ℕ) [Fact p.Prime] (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  ∀ F ∈ null p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k (fun i => aeval (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (ρ i)) τ γ
        (fun j f => disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) s,
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) z) F = 0
end

section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → ℤ)

def projective_case_family : SevenIndexConstraint ι V → Submodule (PrimeLocalAnalysis.padic_matrix_set_transform p) (uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N)
  | .t z T θ => (weight_filtration_submodule dep _ (integer_witt_lift p _ (y z)) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (θ * N)).comap (uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N).subtype
  | .c ω γ => (weight_filtration p dep _ (fun l => (ω l : ℝ)) (γ * N)).comap (uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N).subtype

def dual_lattice_submodule : BoundedLatticePairs (SevenIndexConstraint ι V) → Submodule (PrimeLocalAnalysis.padic_matrix_set_transform p) (uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N)
  | .atom a => projective_case_family p dep N y a
  | .sup x x' => dual_lattice_submodule x ⊓ dual_lattice_submodule x'
  | .inf x x' => dual_lattice_submodule x ⊔ dual_lattice_submodule x'
end

end w_arith.ConstantTuple_1

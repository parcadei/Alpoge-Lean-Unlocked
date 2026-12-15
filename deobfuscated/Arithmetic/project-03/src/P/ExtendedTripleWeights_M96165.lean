module
public import P.PolynomialEstimateOfPrimeIdeal_M04309

@[expose] public section

noncomputable section
namespace w_arith.Roth_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

def level_coordinate (R : ℕ) (i : Fin 3) : level_polynomial_data R := Sum.inl (Fin.castSucc (Fin.castSucc i))

def padic_polynomial_substitution (p : ℕ) [Fact p.Prime] (n R : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Option (Fin 3) => n) →ₐ[PrimeLocalAnalysis.padic_matrix_set_transform p] Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : level_polynomial_data R => n) :=
  aeval fun v => Option.elim v.1.1 ((bivariate_witt_lift p n R F (Sum.inl 0)).coeff v.1.2)
    fun i => X (⟨(level_coordinate R i, v.1.2), v.2⟩ : RelationTerm (fun _ : level_polynomial_data R => n))

def extended_triple_weights (d : ℕ) : Option (Fin 3) → ℝ := fun l => if l = some 2 ∨ l = none then (d : ℝ) else 1

def augmented_weights_1 : Option (Fin 3) → ℝ := fun l => if l = none then 1 else 0

def extended_triple_weight : Option (Fin 3) → ℝ := fun l => if l = some 2 ∨ l = none then 1 else 0

def multivariate_polynomial_property_30 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d t R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (A : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)) (E : ℝ),
    F.IsHomogeneous d → A ∈ weighted_polynomial_subspace p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 E →
    A ∈ witt_coordinate_ideal p (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) n (eval_bivariate_int_polynomial_witt p n F) t →
    ∃ Q ∈ weighted_polynomial_subspace p (fun _ : Option (Fin 3) => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (extended_triple_weights d) E ⊓ weighted_polynomial_submodule_1 p (fun _ : Option (Fin 3) => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) extended_triple_weight t,
      padic_polynomial_substitution p n R F Q = padic_polynomial_substitution_1 p n R A

def polynomial_atlas_condition_5 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d k R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Option (Fin 3) => n)) (E : ℝ),
    1 ≤ d → F.IsHomogeneous d → E ≤ k →
    Q ∈ weighted_polynomial_subspace p (fun _ : Option (Fin 3) => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (extended_triple_weights d) E ⊓ weighted_polynomial_submodule_1 p (fun _ : Option (Fin 3) => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) augmented_weights_1 1 →
    padic_polynomial_substitution p n R F Q ∈ associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k (bivariate_witt_lift p n R F) * weight_filtration_1 p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k

def weighted_relation_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d t R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Option (Fin 3) => n))
    (E lam s M : ℝ) (τ : level_polynomial_data R → ℝ), 1 ≤ d → F.IsHomogeneous d → 0 ≤ lam → M ≤ d * (1 + s) →
    τ (Sum.inl 0) ≤ (1 + s) * lam → τ (Sum.inl 1) ≤ (1 + s) * lam → τ (Sum.inl 2) ≤ M * lam →
    Q ∈ weighted_polynomial_subspace p (fun _ : Option (Fin 3) => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (extended_triple_weights d) E ⊓ weighted_polynomial_submodule_1 p (fun _ : Option (Fin 3) => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) extended_triple_weight t ⊓ weight_filtration p (fun _ : Option (Fin 3) => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) augmented_weights_1 1 →
    padic_polynomial_substitution p n R F Q ∈ weight_filtration_1 p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 E ⊓
        weight_filtration_1 p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) τ (lam * ((1 + s) * E - ((t : ℝ) - 1) * ((1 + s) * d - M))) ⊓
        weighted_polynomial_submodule_1 p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (level_height R) ((t : ℝ) - 1)

end w_arith.Roth_1

import P.PolynomialSizeBounds_M20063
import P.ConstantH_M44363
import P.EncodingSizeBounds_M89925

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.ConstantTuple_1.PolynomialCoordinates_4
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)
open w_arith.E

variable [Pol_100]

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def paired_weight_condition (x : PairedCoordinateIndices ι φ s k) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → (x.2.2.1 i f : ℕ) = g i f ∧ 1 ≤ g i f) ∧
  (∀ l, τ l + assemble_modular_levels k / k ≤ paired_coordinate_weight x l ∧ (paired_coordinate_weight x l : ℝ) ≤ τ l + assemble_modular_levels k / k + 3 / Pol_100.sz k) ∧
  (∀ i : Fin s, γ i + 2 * assemble_modular_levels k ≤ lift_subspace_1 x i)

open Classical in
def BoundedSpecialization (x : PairedCoordinateIndices ι φ s k) (dq : Fin s → φ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 0 ≤ dq i f) ∧
  (∀ i : Fin s, degree_weight k s (i + 1) (lift_subspace_1 x i) + tot_100 k s (i + 1) * assemble_modular_levels k ≤
      ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
          dq i f * real_polynomial_complexity_bound k s (i + 1) (x.2.2.1 i f)) ∧
  (∀ i : Fin s, ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
      dq i f * real_polynomial_complexity_bound k s (i + 1) (x.2.2.1 i f) ≤ tot_100 k s (i + 1) * (k : ℝ) ^ 2 / 3)
end

def polynomial_reduction_condition_37 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → CountingScaleBounds ι κ φ n s k →
  k < Pol_100.sz k ∧ ∀ x : PairedCoordinateIndices ι φ s k, (paired_variable_data ι κ φ n s k x).AdmissibleHeightParameters

def polynomial_specialization_condition_11 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (s k : ℕ), Fintype.card ι ≤ k →
    Fintype.card φ ≤ k → 1 ≤ k →
  s ≤ k → ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (matrix_condition_of_ring_condition : ℕ → φ → ℝ),
      (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 ≤ matrix_condition_of_ring_condition j f ∧ matrix_condition_of_ring_condition j f ≤ 1 / 4) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f,
        g j f * matrix_condition_of_ring_condition j f) →
    ∃ x : PairedCoordinateIndices ι φ s k, paired_weight_condition x g τ γ ∧ BoundedSpecialization x (fun i f => matrix_condition_of_ring_condition i f) ∧
      ∀ (i : Fin s) (f : φ), x.2.2.2 i f = true ↔ (1 ≤ g i f ∧ 1 / (Pol_100.sz k : ℝ) ≤ matrix_condition_of_ring_condition i f)

def arithmetic_growth_condition_1 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : PairedCoordinateIndices ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ),
    paired_weight_condition x g τ γ → (Pol_100.sz k : ℝ) ≤ N →
        ∀ (i : Fin s) (m : ℕ) (P : Fin m → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n)),
    (m : ℝ) ≤ tot_100 k s (i + 1) * N → (∀ a, P a ∈ weight_filtration_1 p _ _ 1 k ⊓ weight_filtration_1 p _ _ τ (γ i)) →
    ∀ R : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ φ n s),
        R ∈ weight_filtration_1 p _ _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family κ i)) (degree_weight_2 k s (i + 1) * N) →
      (∏ a, exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈
        weight_filtration p (summand_degree ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun l => (paired_coordinate_weight_1 κ x i l : ℝ))
                (degree_weight k s (i + 1) (lift_subspace_1 x i) * N)

def paired_variable_tau_le_one : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
    (x : PairedCoordinateIndices ι φ s k), 1 ≤ k →
  ∀ l, (paired_variable_data ι κ φ n s k x).τ l ≤ 1

end w_arith.ConstantTuple_1.PolynomialCoordinates_4

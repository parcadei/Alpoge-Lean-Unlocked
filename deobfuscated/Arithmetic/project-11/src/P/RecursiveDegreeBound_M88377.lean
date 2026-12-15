import P.AffineRelationSystem_M56484
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

def weighted_submodule_sequence (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ : Type} (d m k : ℕ)
    (r : WittCoordinateLift p (κ × Fin d) (Pol_101 K fun _ : ι × Fin d => m + 1)) (height_data_reindex : ℕ → ι) (τ : ι → ℝ) (γ : ℕ →
        ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule K (Pol_101 K fun _ : ι × Fin d => m + 1) :=
  null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p K (m + 1) k r (fun x => τ x.1) γ
    (fun j _ => (∏ i, disjoint_average_norm_dist_bounds p _ K (X (height_data_reindex j, i))) ^ g j)

def recursive_degree_bound (d κ : ℕ) (G : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d * κ
  | j + 2 => recursive_degree_bound d κ G (j + 1) + κ + (d - 1) * G (j + 2)

def exists_monomial_multiplier_for_membership : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] (d m k transfer_of_algebraic_independent_images infinite_place_bounds_1 kY : ℕ)
    (r : WittCoordinateLift p (κ × Fin d) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι × Fin d => m + 1)) (height_data_reindex : ℕ → ι) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (g G : ℕ → ℕ) (a cc s₀ t₀ : ι) (M₀ : ℤ) (Y : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι × Fin d
        => m + 1)
    (h_arg_6103 : ℝ) (h : Fin d → MvPolynomial (Fin 2) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (δ : Fin d → ℕ),
    1 ≤ d → a ≠ cc → ¬ (p : ℤ) ∣ M₀ → (∀ x, 0 ≤ τ x) →
    (∀ j, 1 ≤ j → j ≤ d → height_data_reindex j = cc ∧ g j = G (j + 1) ∧
      h_arg_6103 + max (τ a) (τ cc) * recursive_degree_bound d infinite_place_bounds_1 G (j + 1) ≤ γ j) →
    kY + 4 * (recursive_degree_bound d infinite_place_bounds_1 G (d + 1) + G (d + 1) + infinite_place_bounds_1 + 2) ≤ transfer_of_algebraic_independent_images → 2 * transfer_of_algebraic_independent_images ≤ k →
    (∀ i, disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (s₀, i) * X (a, i) + X (t₀, i) * X (cc, i) - C (M₀ :
        PrimeLocalAnalysis.padic_matrix_set_transform p)) ∈
      associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) k r) →
    (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ infinite_place_bounds_1) →
    Y ∈ weight_filtration_1 p (fun _ : ι × Fin d => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 kY →
    Y ∈ weight_filtration_1 p (fun _ : ι × Fin d => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun x => τ x.1) h_arg_6103 →
    Y * disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (∏ i, aeval ![X (a, i), X (cc, i)] (h i)) ∈
      (weighted_submodule_sequence p (PrimeLocalAnalysis.padic_matrix_set_transform p) d m k r height_data_reindex τ γ g 1 ⊔ associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) k r) *
        weight_filtration_1 p (fun _ : ι × Fin d => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 transfer_of_algebraic_independent_images →
    ∃ e : Fin d → ℕ, Y * disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (∏ i, X (cc, i) ^ e i) ∈
      weighted_submodule_sequence p (PrimeLocalAnalysis.padic_matrix_set_transform p) d m k r height_data_reindex τ γ g (d + 1)

end ExplicitBounds_1.EffectiveSubspace_1

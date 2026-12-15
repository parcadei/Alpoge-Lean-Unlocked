import P.PolynomialProductBound_M51124
import P.EncodingSizeBounds_M89925

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K]

def augmented_weights (n k : ℕ) (τ : ι → ℝ) : augmented_variable_index ι φ s → ℝ
  | Sum.inl l => exists_integral_lift_of_integer n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def adjoint_relation_of_comparison (n : ℕ) (hn : 0 < n) : RelationTerm (fun _ : augmented_variable_index ι φ s => n) := ⟨(aeval_sum_eq_zero_iff, 0), hn⟩

def augmented_exponent (n k : ℕ) (τ : ι → ℝ) : augmented_variable_index ι φ s → ℕ
  | Sum.inl l => exists_integral_lift_of_integer n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def weighted_monomial_index (n k : ℕ) (τ : ι → ℝ) (a : Mat_100 (fun _ : augmented_variable_index ι φ s => n)) : ℕ :=
  Finsupp.weight (fun v : RelationTerm (fun _ : augmented_variable_index ι φ s => n) => augmented_exponent n k τ v.1.1 * p ^ v.1.2) a

def weighted_atlas_transform (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (N : ℕ) (F : Pol_101 K (fun _ : augmented_variable_index ι φ s => n)) : Pol_101 K (fun _ : augmented_variable_index ι φ s => n) :=
  ∑ a ∈ F.support, monomial (a + Finsupp.single (adjoint_relation_of_comparison n hn) (N - weighted_monomial_index p n k τ a)) (F.coeff a)

def weighted_polynomial_atlas_transform (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (E : ℕ) (F : Pol_101 K (fun _ : augmented_variable_index ι φ s => n)) : Pol_101 K (fun _ : augmented_variable_index ι φ s => n) :=
  weighted_atlas_transform p K n k hn τ (p ^ (n - 1) * E) F

def augmented_witt_vector (n : ℕ) : WittVector p (Pol_101 K (fun _ : augmented_variable_index ι φ s => n)) :=
  WittVector.mk p fun j => if h : 0 < j ∧ j < n then X ⟨(aeval_sum_eq_zero_iff, j), h.2⟩ else 0

def augmented_witt_coordinate (n transfer_of_algebraic_independent_images : ℕ) : WittVector p (Pol_101 K (fun _ : augmented_variable_index ι φ s => n)) :=
  ∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((transfer_of_algebraic_independent_images + i - 1).choose i : ℤ) : ℤ) : WittVector p _) * augmented_witt_vector (ι := ι) (φ := φ) (s := s) p K n ^ i

def augmented_variable_hom (n k : ℕ) (τ : ι → ℝ) : Pol_101 K (fun _ : ι => n) →ₐ[K] Pol_101 K (fun _ : augmented_variable_index ι φ s => n) :=
  ev K (fun _ : ι => n) (fun l => exists_universal_support_polynomial p (fun _ : augmented_variable_index ι φ s => n) K (Sum.inl l) * augmented_witt_coordinate p K n (exists_integral_lift_of_integer n k τ l))

def IsRelativeDerivation_1 (n k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℕ := ⌈(packing_parameter_bound_1 n k : ℝ) * γ j⌉₊ + n * k

def padic_polynomial_atlas_3 (n : ℕ) (ρ : κ → MvPolynomial ι ℤ) : WittCoordinateLift p κ (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n) :=
  fun i => aeval (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (ρ i)
def padic_polynomial_transform_1 (n : ℕ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) : ℕ → φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n :=
  fun j f => disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f
def augmented_witt_lift (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    WittCoordinateLift p (base_or_paired_fiber_index κ φ s) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : augmented_variable_index ι φ s => n) :=
  fun i => aeval (exists_universal_support_polynomial p (fun _ : augmented_variable_index ι φ s => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (augmented_polynomial_family n k τ ρ u i)
def augmented_relation (n : ℕ) (g : ℕ → φ → ℕ) : ℕ → φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : augmented_variable_index ι φ s => n :=
  fun j f => disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.map (Int.castRingHom _) (X (determinant_equations_of_special_linear s j f))) ^ g j f
end

def augmented_witt_lift_evaluation_condition : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (hn : 0 < n),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → n ≤ k → s ≤ k →
  ∀ (integral_transform_congruence : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ), 0 < J → ConstantTuple_1.packing_polynomial_bounds s k integral_transform_congruence J z ρ u g τ γ →
  ∀ (p : ℕ) [Fact p.Prime], ∀ i < s,
  ∀ P ∈ ConstantTuple_1.witt_coordinate_submodule_1 p n k (padic_polynomial_atlas_3 p n ρ) τ γ (padic_polynomial_transform_1 p n u g) i,
    augmented_variable_hom (s := s) (φ := φ) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ P ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (augmented_weights (s := s) n k τ) (IsRelativeDerivation_1 n k γ i) ∧
    weighted_polynomial_atlas_transform (s := s) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k hn τ (IsRelativeDerivation_1 n k γ i) (augmented_variable_hom (s := s) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ P) ∈
      null p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (trace_projected_ad_mul_ad k) (augmented_witt_lift (s := s) p n k τ ρ u) (augmented_variable_weight (s := s) n k τ u) (transform_filtered_polynomial k γ) (augmented_relation (s := s) p n g) (i + 1)

def integer_witt_lift_eval_eq_zero : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (J : ℝ) (z : ι → ℤ)
  (u : ℕ → φ → MvPolynomial ι ℤ) (τ : ι → ℝ) (q p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ q →
  ∀ (E : ℕ) (P : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n)),
    augmented_variable_hom (s := s) (φ := φ) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ P ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (augmented_weights (s := s) n k τ) E →
  ∀ z' : augmented_variable_index ι φ s → ℤ, weighted_congruence_relation q ((p : ℤ) ^ n) (y' n k q J z u) (e' n k q J τ z u) z' →
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) z') (weighted_polynomial_atlas_transform (s := s) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k hn τ E (augmented_variable_hom (s := s) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ P)) = 0 →
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) z) P = 0

def polynomial_witness_of_evaluation_and_height_1 : Prop := augmented_witt_lift_evaluation_condition → integer_witt_lift_eval_eq_zero → polynomial_witness_condition

end w_arith.E.finsupp_integer_weight_compatibility

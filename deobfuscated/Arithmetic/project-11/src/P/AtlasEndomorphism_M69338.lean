import P.ExistsHomogeneousExtension_M44798

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.polynomial_lifting_property
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K]

def prime_family_weight (n k : ℕ) (τ : ι → ℝ) : tower_index ι φ s → ℝ
  | Sum.inl l => weighted_coordinate_degree n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def uniform_relation_term (n : ℕ) (hn : 0 < n) : RelationTerm (fun _ : tower_index ι φ s => n) := ⟨(distinguished_tower_index, 0), hn⟩

def extended_weight_3 (n k : ℕ) (τ : ι → ℝ) : tower_index ι φ s → ℕ
  | Sum.inl l => weighted_coordinate_degree n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def weighted_degree_1 (n k : ℕ) (τ : ι → ℝ) (a : Mat_100 (fun _ : tower_index ι φ s => n)) : ℕ :=
  Finsupp.weight (fun v : RelationTerm (fun _ : tower_index ι φ s => n) =>
    extended_weight_3 n k τ v.1.1 * p ^ v.1.2) a

def weighted_homogenization_2 (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (N : ℕ)
    (F : Pol_101 K (fun _ : tower_index ι φ s => n)) : Pol_101 K (fun _ : tower_index ι φ s => n) :=
  ∑ a ∈ F.support,
    monomial (a + Finsupp.single (uniform_relation_term n hn) (N - weighted_degree_1 p n k τ a)) (F.coeff a)

def tower_atlas (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (E : ℕ)
    (F : Pol_101 K (fun _ : tower_index ι φ s => n)) : Pol_101 K (fun _ : tower_index ι φ s => n) :=
  weighted_homogenization_2 p K n k hn τ (p ^ (n - 1) * E) F

def tower_witt_vector (n : ℕ) : WittVector p (Pol_101 K (fun _ : tower_index ι φ s => n)) :=
  WittVector.mk p fun j => if h : 0 < j ∧ j < n then X ⟨(distinguished_tower_index, j), h.2⟩ else 0

def tower_witt_polynomial (n m : ℕ) : WittVector p (Pol_101 K (fun _ : tower_index ι φ s => n)) :=
  ∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((m + i - 1).choose i : ℤ) : ℤ) : WittVector p _) *
    tower_witt_vector (ι := ι) (φ := φ) (s := s) p K n ^ i

def specialize_option_vars (n k : ℕ) (τ : ι → ℝ) :
    Pol_101 K (fun _ : ι => n) →ₐ[K] Pol_101 K (fun _ : tower_index ι φ s => n) :=
  ev K (fun _ : ι => n) (fun l =>
    exists_universal_support_polynomial p (fun _ : tower_index ι φ s => n) K (Sum.inl l) *
      tower_witt_polynomial p K n (weighted_coordinate_degree n k τ l))

def weight_index_bound (n k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℕ := ⌈(monomial_count_1 n k : ℝ) * γ j⌉₊ + n * k

def indexed_padic_subspace (n : ℕ) (ρ : κ → MvPolynomial ι ℤ) :
    WittCoordinateLift p κ (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n) :=
  fun i => aeval (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (ρ i)

def tower_polynomial_family (n : ℕ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) :
    ℕ → φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n :=
  fun j f => disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f

def tower_witt_lift (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) :
    WittCoordinateLift p (homogeneous_extension_parameter_space κ φ s) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : tower_index ι φ s => n) :=
  fun i => aeval (exists_universal_support_polynomial p (fun _ : tower_index ι φ s => n) (PrimeLocalAnalysis.padic_matrix_set_transform p))
    (weighted_coordinate_polynomial n k τ ρ u i)

def tower_polynomial_atlas (n : ℕ) (g : ℕ → φ → ℕ) :
    ℕ → φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : tower_index ι φ s => n :=
  fun j f => disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.map (Int.castRingHom _) (X (tower_generator_index s j f))) ^ g j f

end

section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

def weighted_polynomial_atlas_submodule (n k : ℕ) (τ : ι → ℝ) (N : ℕ) :
    Submodule K (Pol_101 K (fun _ : tower_index ι φ s => n)) :=
  restrictSupport K {a | weighted_degree_1 p n k τ a ≤ N}

def tower_polynomial_subspace (n k : ℕ) (τ : ι → ℝ) (N : ℕ) :
    Submodule K (Pol_101 K (fun _ : tower_index ι φ s => n)) :=
  restrictSupport K {a | weighted_degree_1 p n k τ a = N}

open Classical in
def atlas_endomorphism (n : ℕ) (hn : 0 < n) :
    Pol_101 K (fun _ : tower_index ι φ s => n) →ₐ[K] Pol_101 K (fun _ : tower_index ι φ s => n) :=
  aeval fun v => if v = uniform_relation_term n hn then 1 else X v

def tower_last_indicator : tower_index ι φ s → ℝ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0

def constant_depth_atlas (n : ℕ) (hn : 0 < n) : Pol_101 K (fun _ : tower_index ι φ s => n) :=
  X (uniform_relation_term n hn) ^ p ^ (n - 1)

def tower_witt_coordinate_lift (n : ℕ) : WittCoordinateLift p (tower_index ι φ s) (Pol_101 K (fun _ : tower_index ι φ s => n))
  | Sum.inr (Sum.inl _) => 1 + tower_witt_vector p K n
  | l => exists_universal_support_polynomial p (fun _ : tower_index ι φ s => n) K l

end

def atlas_endomorphism_degree_bound (n k : ℕ) : ℕ := 3 * monomial_count_1 n k * k ^ 3

end ExplicitBounds_1.polynomial_lifting_property

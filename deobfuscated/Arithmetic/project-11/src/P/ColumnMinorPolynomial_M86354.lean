import P.BlockMemLieAlgebraIff_M45749
import P.DisjointAverageNormDistBounds_M58801
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section Witt
variable (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S]

def witt_vector_transform (n : ℕ) (y : WittVector p S) : WittVector p S :=
  ∑ i ∈ Finset.range n, WittVector.teichmuller p (y.coeff 0) ^ (n - 1 - i) *
    (-(y - WittVector.teichmuller p (y.coeff 0))) ^ i

def witt_vector_transform_1 (r m : ℕ) (u : WittVector p S) : WittVector p S :=
  ∑ i ∈ Finset.range (m + 1), (r.choose i : WittVector p S) * WittVector.teichmuller p (u.coeff
      0) ^ (m - i) *
    (u - WittVector.teichmuller p (u.coeff 0)) ^ i
end Witt

def witt_mul_transform_coeff_eq_teichmuller_pow_coeff : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (n : ℕ) (y : WittVector p
      S), ∀ j < n,
    (y * witt_vector_transform p n y).coeff j = (WittVector.teichmuller p (y.coeff 0) ^ n).coeff j

section Bin
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type}

def witt_coordinate_extension (m N : ℕ) (y : Fin (N - 1) → Fin N → ι) (a : Fin (N - 1) → WittVector p K) :
    WittCoordinateLift p (Fin N) (Pol_101 K fun _ : ι => m + 1) :=
  fun i => ∑ b, WittVector.map (C : K →+* Pol_101 K fun _ : ι => m + 1) (a b) * exists_universal_support_polynomial p (fun _ : ι => m +
      1) K (y b i)

def column_minor_polynomial {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) : MvPolynomial ι K :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => (X (y b (skip_index j i)) :
      MvPolynomial ι K))
end Bin

def polynomial_dimension_bound_2 (m LieDirectSumDecomposition : ℕ) : ℕ := (LieDirectSumDecomposition + 2 * m + 4) ^ (4 * m + 2) + (m + 1) * LieDirectSumDecomposition
def decomposition_bound (N m LieDirectSumDecomposition : ℕ) : ℕ := 4 * N * (m + 1) * (polynomial_dimension_bound_2 m LieDirectSumDecomposition + LieDirectSumDecomposition + 1)

def indexed_polynomial_condition_1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype
      ι] [DecidableEq ι]
    (N m LieDirectSumDecomposition : ℕ) (y : Fin (N - 1) → Fin N → ι), 2 ≤ N →
    Function.Injective (fun x : Fin (N - 1) × Fin N => y x.1 x.2) → polynomial_dimension_bound_2 m LieDirectSumDecomposition < p →
  ∀ (P₀ : Pol_101 K fun _ : Fin N => m + 1) (γ : ℝ), P₀ ≠ 0 → P₀ ∈ weighted_polynomial_subspace p (fun _ : Fin N => m +
      1) K 1 γ → γ ≤ LieDirectSumDecomposition →
  ∀ (coordinate_linear_map_2 : Submodule K (Pol_101 K fun _ : ι => m + 1)),
    (∀ (a : Fin (N - 1) → WittVector p K) (I : Mat_100 fun _ : Fin N => m + 1), finrank_adjoin_le_card_of_galois_labels p 1 I ≤ 4 * m + 3 →
      ev K (fun _ : Fin N => m + 1) (witt_coordinate_extension p K m N y a) (D p K I P₀) ∈ coordinate_linear_map_2) →
  ∀ j₁ j₂ : Fin N, j₁ ≠ j₂ →
    ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ polynomial_dimension_bound_2 m LieDirectSumDecomposition ∧
      disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (aeval ![column_minor_polynomial K y j₁, column_minor_polynomial K y j₂] h) ∈
        coordinate_linear_map_2 * weight_filtration_1 p (fun _ : ι => m + 1) K 1 (decomposition_bound N m LieDirectSumDecomposition)

end ExplicitBounds_1.EffectiveSubspace_1

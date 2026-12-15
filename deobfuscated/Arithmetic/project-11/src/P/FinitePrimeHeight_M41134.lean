import P.ColumnMinorPolynomial_M86354
import P.MemIffSupportWeightLe_M28137
import Q.LinearFactorPowDvdOfWeightGap_M32042
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section Defs
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type}

def witt_column {N : ℕ} (m : ℕ) (y : Fin (N - 1) → Fin N → ι) (j : Fin N) : WittVector p (Pol_101 K fun _
    : ι => m + 1) :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => exists_universal_support_polynomial p (fun _ : ι => m + 1) K (y
      b (skip_index j i)))

def witt_coordinate_lift_of_rows (σ : Type) (m N : ℕ) (y : Fin (N - 1) → Fin N → ι)
    (a : Fin (N - 1) → WittVector p (MvPolynomial σ (Pol_101 K fun _ : ι => m + 1))) :
    WittCoordinateLift p (Fin N) (MvPolynomial σ (Pol_101 K fun _ : ι => m + 1)) :=
  fun i => ∑ b, a b * WittVector.map (C : Pol_101 K (fun _ : ι => m + 1) →+* _) (exists_universal_support_polynomial p (fun _ : ι => m +
      1) K (y b i))
end Defs

section Two
variable {N : ℕ} (m : ℕ) (j₁ j₂ : Fin N)

def extend_binary_relation_term (v : RelationTerm fun _ : Fin 2 => m + 1) : RelationTerm fun _ : Fin N => m + 1 :=
  ⟨(![j₁, j₂] v.1.1, v.1.2), v.2⟩

variable (p : ℕ)

def relation_term_degree_2 (v : RelationTerm fun _ : Fin N => m + 1) : ℕ := if v.1.1 = j₁ ∨ v.1.1 = j₂ then 0 else p ^ v.1.2

def finite_prime_height_1 (a : Mat_100 fun _ : Fin N => m + 1) : ℕ := Finsupp.weight (relation_term_degree_2 m j₁ j₂ p) a

variable (K : Type) [Field K]

def relation_polynomial_map :
    Pol_101 K (fun _ : Fin N => m + 1) →ₐ[K] MvPolynomial (RelationTerm fun _ : Fin N => m + 1) (Pol_101 K fun _ : Fin
              2 => m + 1) :=
  aeval fun v => if v.1.1 = j₁ then C (X ⟨(0, v.1.2), v.2⟩) else if v.1.1 = j₂ then C (X ⟨(1,
      v.1.2), v.2⟩) else X v

def binary_polynomial_atlas (b : Mat_100 fun _ : Fin N => m + 1) (P : Pol_101 K fun _ : Fin N => m +
    1) : Pol_101 K fun _ : Fin 2 => m + 1 :=
  (relation_polynomial_map m j₁ j₂ K P).coeff b
end Two

def polynomial_weight_condition_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq
      ι] (N m : ℕ)
    (y : Fin (N - 1) → Fin N → ι) (Q : Pol_101 K fun _ : Fin N => m + 1) (γ : ℝ) (coordinate_linear_map_2 : Submodule K (Pol_101 K
        fun _ : ι => m + 1)),
    Q ∈ weight_filtration_1 p (fun _ : Fin N => m + 1) K 1 γ →
    (∀ a : Fin (N - 1) → WittVector p K, ev K (fun _ : Fin N => m + 1) (witt_coordinate_extension p K m N y a) Q ∈
        coordinate_linear_map_2) →
  ∀ (σ : Type) (c : ℕ) (a : Fin (N - 1) → WittVector p (MvPolynomial σ (Pol_101 K fun _ : ι => m + 1))),
    (∀ b, ∀ j ≤ m, ∀ β, ((a b).coeff j).coeff β ∈
      (witt_coefficient_filtration p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F ((c : ℤ) * (p : ℤ) ^ j)) →
  ∀ β, (ev K (fun _ : Fin N => m + 1) (witt_coordinate_lift_of_rows p K σ m N y a) Q).coeff β ∈
    coordinate_linear_map_2 * weight_filtration_1 p (fun _ : ι => m + 1) K 1 (c * γ)

def polynomial_support_condition_15 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq
      ι] (N m : ℕ)
    (y : Fin (N - 1) → Fin N → ι), 2 ≤ N → Function.Injective (fun x : Fin (N - 1) × Fin N => y
        x.1 x.2) →
    (∀ l, MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m (exists_universal_support_polynomial p (fun _ : ι => m
        + 1) K l)) ∧
    (∀ j, MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m
        (witt_column p K m y j)) ∧
    (∀ j, disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (column_minor_polynomial K y j) = ((witt_column p K m y j).coeff 0) ^ p ^ m) ∧
    ∀ j₁ j : Fin N, j ≠ j₁ → ∃ c : Fin (N - 1) → WittVector p (Pol_101 K fun _ : ι => m + 1),
      (∀ b, MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m (c
          b)) ∧
      (∀ i, i ≠ j₁ → ∑ b, c b * exists_universal_support_polynomial p (fun _ : ι => m + 1) K (y b i) = if i = j then witt_column p K
          m y j₁ else 0) ∧
      (∑ b, c b * exists_universal_support_polynomial p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 = -(witt_column p K m y j).coeff 0

def polynomial_substitution_condition_39 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (S : Type) [CommRing S] [Algebra K S] (N m :
      ℕ) (j₁ j₂ : Fin N),
    j₁ ≠ j₂ → ∀ (P : Pol_101 K fun _ : Fin N => m + 1) (b : Mat_100 fun _ : Fin N => m + 1),
    (∀ v ∈ b.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) →
    (∀ a ∈ P.support, finite_prime_height_1 m j₁ j₂ p b ≤ finite_prime_height_1 m j₁ j₂ p a) →
  ∀ (u : Fin 2 → WittVector p S) (t : S) (z : WittCoordinateLift p (Fin N) (MvPolynomial (RelationTerm fun _ : Fin N => m +
      1) S)),
    WittVector.map constantCoeff (z j₁) = u 0 → z j₂ = WittVector.map C (u 1) →
    (∀ v : RelationTerm (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v) →
  ∀ I : Mat_100 fun _ : Fin 2 => m + 1,
    (ev K (fun _ : Fin N => m + 1) z (D p K (Finsupp.mapDomain (extend_binary_relation_term m j₁ j₂) I)
        P)).coeff b =
      t ^ ((m + 1) * finite_prime_height_1 m j₁ j₂ p b) * ev K (fun _ : Fin 2 => m + 1) u (D p K I
          (binary_polynomial_atlas m j₁ j₂ K b P))


def polynomial_degree_condition_105 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (N m : ℕ) (j₁ j₂ : Fin N), j₁ ≠ j₂ →
  ∀ P : Pol_101 K fun _ : Fin N => m + 1,
    (∀ (b : Mat_100 fun _ : Fin N => m + 1) (γ : ℝ), (∀ v ∈ b.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) →
      P ∈ weighted_polynomial_subspace p (fun _ : Fin N => m + 1) K 1 γ →
      binary_polynomial_atlas m j₁ j₂ K b P ∈
        weighted_polynomial_subspace p (fun _ : Fin 2 => m + 1) K 1 (γ - (finite_prime_height_1 m j₁ j₂ p b : ℝ) * p / (p : ℝ) ^ (m +
                1))) ∧
    (P ≠ 0 → ∃ b : Mat_100 fun _ : Fin N => m + 1, (∀ v ∈ b.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) ∧
      (∀ a ∈ P.support, finite_prime_height_1 m j₁ j₂ p b ≤ finite_prime_height_1 m j₁ j₂ p
          a) ∧ binary_polynomial_atlas m j₁ j₂ K b P ≠ 0)

end ExplicitBounds_1.EffectiveSubspace_1

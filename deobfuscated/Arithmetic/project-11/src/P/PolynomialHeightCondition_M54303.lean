import P.WittMatrixEntry_M92893
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

def polynomial_atlas_witt_coordinate_lift (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m N : ℕ) :
    WittCoordinateLift p (Fin N) (Pol_101 K fun _ : Fin (N + 1) => m + 1) :=
  fun i => witt_vector_transform p (m + 1) (exists_universal_support_polynomial p (fun _ : Fin (N + 1) => m + 1) K 0) *
    exists_universal_support_polynomial p (fun _ : Fin (N + 1) => m + 1) K i.succ

def polynomial_height_condition_59 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (n : ℕ) (β : Type) [Fintype β]
    (c : β → WittVector p K) (l : β → ι), ∀ j < n,
    ∀ a ∈ ((∑ b, WittVector.map (C : K →+* Pol_101 K fun _ : ι => n) (c b) *
        exists_universal_support_polynomial p (fun _ : ι => n) K (l b)).coeff j).support,
      (∀ v ∈ a.support, v.1.1 ∈ Set.range l) ∧ finrank_adjoin_le_card_of_galois_labels p 1 a = (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n

def polynomial_growth_condition_9 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m N : ℕ) (i : Fin N), ∀ j < m + 1,
    ∀ a ∈ ((polynomial_atlas_witt_coordinate_lift p K m N i).coeff j).support,
      exists_ring_maps_with_nilpotent_images p a 0 = m * p ^ j ∧ exists_ring_maps_with_nilpotent_images p a i.succ = p ^ j ∧ ∀ k : Fin N, k ≠ i → exists_ring_maps_with_nilpotent_images p a k.succ = 0

def multivariate_polynomial_relation_condition_1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) [DecidableEq ι] (n N : ℕ) (c : Fin N →
      WittVector p K)
    (u e : ι) (y : Fin N → ι), u ≠ e → (∀ k, y k ≠ u ∧ y k ≠ e) → Function.Injective y → ∀ j < n,
    ∀ a ∈ ((exists_universal_support_polynomial p (fun _ : ι => n) K u - exists_universal_support_polynomial p (fun _ : ι => n) K e *
        ∑ k, WittVector.map (C : K →+* Pol_101 K fun _ : ι => n) (c k) * exists_universal_support_polynomial p (fun _ : ι => n) K (y
            k)).coeff j).support,
      (∀ v ∈ a.support, v.1.1 = u ∨ v.1.1 = e ∨ v.1.1 ∈ Set.range y) ∧
      exists_ring_maps_with_nilpotent_images p a u + exists_ring_maps_with_nilpotent_images p a e = p ^ j ∧ exists_ring_maps_with_nilpotent_images p a u + ∑ k, exists_ring_maps_with_nilpotent_images p a (y k) = p ^ j

def elimination_principle : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (N m : ℕ) (P : Pol_101 K fun _ : Fin N => m + 1) (γ : ℝ),
    P ∈ weighted_polynomial_subspace p (fun _ : Fin N => m + 1) K 1 γ → ∃ W : ℕ, (P ≠ 0 → (W : ℝ) = γ * (p : ℝ) ^ m) ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] (z : WittCoordinateLift p (Fin N) S) (x : S),
        ev K (fun _ : Fin N => m + 1) (fun i => WittVector.teichmuller p x * z i) P =
          x ^ W * ev K (fun _ : Fin N => m + 1) z P

def multivariate_polynomial_family_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m N : ℕ) (pair_indexed_matrix : Matrix (Fin N) (Fin N)
      (WittVector p K)),
    pair_indexed_matrix.det.coeff 0 ≠ 0 → ∀ (S : Type) [CommRing S] [Algebra K S] (z : WittCoordinateLift p (Fin N) S)
      (P : Pol_101 K fun _ : Fin N => m + 1),
      ev K (fun _ : Fin N => m + 1) (fun i => ∑ j, WittVector.map (algebraMap K S) (pair_indexed_matrix i j) * z j)
          (ev K (fun _ : Fin N => m + 1) (matrix_witt_coordinates p K m N pair_indexed_matrix⁻¹) P) = ev K (fun _ : Fin N => m +
              1) z P

end ExplicitBounds_1.EffectiveSubspace_1

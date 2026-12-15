import P.CharacteristicPhaseAction_M55994

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V
open Fintype (card)

def diagonal_index_lower_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m N j T y : ℕ)
  (I : Mat_100 fun _ : Fin N × Fin N => m + 1), (∀ v ∈ I.support, v.1.1.1 ≤ v.1.1.2) →
  2 * Finsupp.weight (fun q => q.1.2 * p ^ q.1.2) I < p ^ m →
  (∀ i, ∑ k, exists_ring_maps_with_nilpotent_images p I (i, k) ≤ T * p ^ m) → (∀ k, ∑ i, exists_ring_maps_with_nilpotent_images p I (i, k) ≤ T * p ^ m) →
  (N - j) * T * p ^ m ≤ ∑ i : Fin N with j ≤ i.val, ∑ k, exists_ring_maps_with_nilpotent_images p I (i, k) + y * p ^ m →
    ∀ i : Fin N, j ≤ i.val → (T - 2 * y - 1) * p ^ m ≤ I ⟨((i, i), 0), Nat.succ_pos m⟩

def scaled_witt_coeff_mem_evaluation_submodule : Prop := ∀ (p : ℕ) [Fact p.Prime] (m σ : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (w : η → WittVector p S) (o o' : η) (a : WittVector p S),
  (w o).coeff 0 ≠ 0 → a * w o ^ σ = w o' → ∀ j ≤ m,
    (w o).coeff 0 ^ (σ * (j + 1) * p ^ j) * a.coeff j ∈
      SeparatingFormFamily.witt_evaluation_submodule p K (m + 1) w (((1 + σ * j) * p ^ j : ℕ) / p ^ m : ℝ)

def homogeneous_polynomial_condition_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m N : ℕ) (K S : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (a b : Fin N × Fin N → WittVector p S) (v : WittVector p S) (σ : Fin N → ℕ)
  (J : Mat_100 fun _ : Fin N × Fin N => m + 1) (E : ℕ), v.coeff 0 ≠ 0 → (∀ q, a q * v ^ σ q.2 = b q) →
  Finsupp.weight (fun q => σ q.1.1.2 * (q.1.2 + 1) * p ^ q.1.2) J ≤ E →
    v.coeff 0 ^ E * ev K _ a (monomial J 1) ∈ SeparatingFormFamily.witt_evaluation_submodule p K (m + 1)
      (fun o : Option (Fin N × Fin N) => o.elim v b)
      ((E + Finsupp.weight (fun q => p ^ q.1.2) J : ℕ) / p ^ m : ℝ)

def polynomial_embedding_condition : Prop := scaled_witt_coeff_mem_evaluation_submodule → homogeneous_polynomial_condition_3
def polynomial_height_condition_5 : Prop := diagonal_index_lower_bound → homogeneous_polynomial_condition_3 → phase_action_polynomial_atlas_condition

end w_arith.FixedDegree_1

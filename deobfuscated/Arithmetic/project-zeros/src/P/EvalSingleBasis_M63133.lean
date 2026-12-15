module

public import P.ModularMatrixBound_M34014
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.DerivationEmbeddingInvariance_M21443

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
open ExtendedRiemannHypothesis_1.PrimeReduction_3 Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101

namespace modular_matrix_bound_2

variable {p : ℕ} [Fact p.Prime]

theorem witt_invariant_eq_sum {A : Type} [Fintype A] (r : A → witt_vector_ring p) (l : ℕ) :
    witt_family_invariant r l = ∑ k, if split_two_indices A k = l then r k else 0 := by
  unfold witt_family_invariant
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finsupp.single_apply]

theorem witt_invariant_zero {A : Type} [Fintype A] (r : A → witt_vector_ring p) : witt_family_invariant r 0 = 0 := by
  rw [witt_invariant_eq_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  have : split_two_indices A k ≠ 0 := by simp [split_two_indices]
  simp [this]

theorem eval_single_basis {A : Type} [Fintype A] (r : A → witt_vector_ring p) (k : A) : witt_family_invariant r (split_two_indices A k) = r k := by
  rw [witt_invariant_eq_sum, Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    simp [(split_two_indices A).injective.ne hb]
  · simp

theorem witt_family_invariant_congr {A : Type} [Fintype A] (n : ℕ) (r r' : A → witt_vector_ring p)
    (h : ∀ k, (p : witt_vector_ring p) ^ n ∣ r k - r' k) : (witt_family_invariant r).SubmodulePreorder n (witt_family_invariant r') := by
  intro l
  rw [witt_invariant_eq_sum, witt_invariant_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k _ => ?_
  split_ifs
  · exact h k
  · simp

theorem admissible_residue_of_row {A σ : Type} [Fintype A] {w : Matrix σ A (witt_vector_ring p)} (hw : IntegralDifferentialBasis w) (α : σ) :
    (witt_family_invariant (w α)).admissible_residue := by
  have eva_108 : (fun l => (w α l).coeff 0) ≠ 0 := hw.ne_zero α
  obtain ⟨l, hl⟩ := Function.ne_iff.mp eva_108
  exact ⟨split_two_indices A l, by rw [eval_single_basis]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩

end modular_matrix_bound_2

open modular_matrix_bound_2 in
theorem modular_matrix_estimate_1 : modular_matrix_bound_2 := by
  intro p _ _ _ _ _ S U lam m _ _ _ R A σ _ _ _ Z w w' a _ hw hc
  have h_loc_17868 : ∀ α (j : Fin (m + 1)), R.Λ.line (witt_family_invariant (w α)) ((j : ℕ) + 1) =
      R.Λ.line (witt_family_invariant (w' α)) ((j : ℕ) + 1) := fun α j =>
    R.Λ.congr _ _ _ (witt_invariant_zero _) (witt_invariant_zero _) (admissible_residue_of_row hw α) (by omega)
      (witt_family_invariant_congr _ _ _ (hc α))
  unfold theta_residue_matrix
  simp only [h_loc_17868]

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds

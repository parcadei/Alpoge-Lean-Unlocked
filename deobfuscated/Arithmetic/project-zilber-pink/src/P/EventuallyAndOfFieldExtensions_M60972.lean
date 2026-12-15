module
public import P.FlatUltrafilterModel_M04735

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace com_125
namespace PrimeLevelSets
variable (ω : indexed_polynomial_family_parameter_condition)

theorem sum_weights_of_support_subset {T : Finset Nat.Primes} (h : ω.S ⊆ T) : ∑ P ∈ T, ω.w P = 1 := by
  rw [← Finset.sum_subset h (fun P _ hP => ω.supp P hP)]
  exact ω.sum_fiber_eq_sum_sigma

theorem hol_101.mono {ε ε' : ℝ} {Q Q' : Nat.Primes → Prop} (h : ω.hol_101 ε Q) (hε : ε ≤ ε')
    (hQ : ∀ P ∈ ω.S, Q P → Q' P) : ω.hol_101 ε' Q' := by
  unfold indexed_polynomial_family_parameter_condition.hol_101 at h ⊢
  rw [Finset.sum_filter] at h ⊢
  refine le_trans (Finset.sum_le_sum fun P hP => ?_) (h.trans hε)
  have h0 := ω.nonneg P
  have h1 := hQ P hP
  split_ifs <;> first | linarith | (exfalso; tauto)

theorem holds_outside_small_exception_of_forall {Q : Nat.Primes → Prop} (h : ∀ P ∈ ω.S, Q P) : ω.hol_101 0 Q := by
  unfold indexed_polynomial_family_parameter_condition.hol_101
  rw [Finset.sum_filter]
  refine (Finset.sum_eq_zero fun P hP => ?_).le
  simp [h P hP]

theorem hol_101.eve_100 {ε ε' : ℝ} {Q Q' : Nat.Primes → Prop} (h : ω.hol_101 ε Q) (h' : ω.hol_101 ε' Q') :
    ω.hol_101 (ε + ε') fun P => Q P ∧ Q' P := by
  unfold indexed_polynomial_family_parameter_condition.hol_101 at h h' ⊢
  rw [Finset.sum_filter] at h h' ⊢
  have hs := add_le_add h h'
  rw [← Finset.sum_add_distrib] at hs
  refine le_trans (Finset.sum_le_sum fun P _ => ?_) hs
  have h0 := ω.nonneg P
  split_ifs <;> first | linarith | (exfalso; tauto)

theorem holds_outside_small_exception_finset {ι : Type} (s : Finset ι) (ε : ι → ℝ) (Q : ι → Nat.Primes → Prop)
    (h : ∀ i ∈ s, ω.hol_101 (ε i) (Q i)) : ω.hol_101 (∑ i ∈ s, ε i) fun P => ∀ i ∈ s, Q i P := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.sum_empty]
    exact holds_outside_small_exception_of_forall ω fun P _ i hi => by simp at hi
  · intro a s ha ih h
    rw [Finset.sum_insert ha]
    refine hol_101.mono ω (hol_101.eve_100 ω (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))) le_rfl fun P _ hP i hi => ?_
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact hP.1
    · exact hP.2 i hi'

theorem weighted_prime_sum_le {g : Nat.Primes → ℝ} {B : ℝ} (h : ∀ P ∈ ω.S, g P ≤ B) : ∑ P ∈ ω.S, ω.w P * g P ≤ B := by
  calc ∑ P ∈ ω.S, ω.w P * g P ≤ ∑ P ∈ ω.S, ω.w P * B :=
        Finset.sum_le_sum fun P hP => mul_le_mul_of_nonneg_left (h P hP) (ω.nonneg P)
    _ = B := by rw [← Finset.sum_mul, ω.sum_fiber_eq_sum_sigma, one_mul]

end PrimeLevelSets
end com_125

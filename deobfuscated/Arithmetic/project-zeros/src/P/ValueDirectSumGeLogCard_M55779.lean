module

public import P.RelEqMapAddKernel_M41945

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialMatrixMinors

open Ari_102

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def value_direct_sum_ge_log_card (T : Closed_1) (S : T.Sub ι) (r : ℕ → Matrix κ ι ℤ) : ℕ → T.Sub ι
  | 0 => S
  | t + 1 => value_direct_sum_ge_log_card T S r t ⊓ int_102.Sub.exi_108 (r t) ⊥

theorem direct_sum_value_mem (T : Closed_1) {S : T.Sub ι} (hS : S ∈ T.C ι) (r : ℕ → Matrix κ ι ℤ) (t : ℕ) :
    value_direct_sum_ge_log_card T S r t ∈ T.C ι := by
  induction t with
  | zero => exact hS
  | succ t ih => exact T.subspace_correspondence_inf_matrix (r t) (value_direct_sum_ge_log_card T S r t) ih ⊥ (T.bot_mem' κ)

theorem projective_kobayashi_chain_mono (T : Closed_1) {S S' : T.Sub ι} (h : S' ≤ S) (r : ℕ → Matrix κ ι ℤ) (t : ℕ) :
    value_direct_sum_ge_log_card T S' r t ≤ value_direct_sum_ge_log_card T S r t := by
  induction t with
  | zero => exact h
  | succ t ih => exact inf_le_inf_right _ ih

theorem relative_sum_with_remainder (T : Closed_1) {S S' : T.Sub ι} (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι)
    (h : S' ≤ S) (r : ℕ → Matrix κ ι ℤ) (n : ℕ) :
    ∑ t ∈ Finset.range n, T.rel ((value_direct_sum_ge_log_card T S r t).map (r t)) ((value_direct_sum_ge_log_card T S' r t).map (r t)) +
      T.rel (value_direct_sum_ge_log_card T S r n) (value_direct_sum_ge_log_card T S' r n) = T.rel S S' := by
  induction n with
  | zero => simp [value_direct_sum_ge_log_card]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc, ← ih]
    congr 1
    exact (rel_eq_map_add_kernel T (direct_sum_value_mem T hS r n) (direct_sum_value_mem T hS' r n) (projective_kobayashi_chain_mono T h r n) (r n)).symm

theorem relative_sum_le_relative_value (T : Closed_1) {S S' : T.Sub ι} (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι)
    (h : S' ≤ S) (r : ℕ → Matrix κ ι ℤ) (n : ℕ) :
    ∑ t ∈ Finset.range n, T.rel ((value_direct_sum_ge_log_card T S r t).map (r t)) ((value_direct_sum_ge_log_card T S' r t).map (r t)) ≤
      T.rel S S' := by
  rw [← relative_sum_with_remainder T hS hS' h r n]
  exact le_self_add

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialMatrixMinors

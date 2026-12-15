module
public import Mathlib
public import P.RationalUltrascale_M24752
public import P.ConjugateProjectorIntertwining_M38376
public import P.HomCongruenceOfTraceNondegenerate_M37907

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory

noncomputable section
namespace com_125.FiniteMeasureConstraints

open com_125.ValuativeRankOneBounds

theorem interval_index_unique_1 {g : com_125.FiniteSetWithZeroAndFinset} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.tendsto_centered_value_log i) (hj : μ ∈ g.tendsto_centered_value_log j) :
    i = j := by
  have key : ∀ p q : ℕ, p < q → μ ∈ g.tendsto_centered_value_log p → μ ∈ g.tendsto_centered_value_log q → False := by
    intro p q hpq hp hq
    unfold FiniteSetWithZeroAndFinset.tendsto_centered_value_log at hp hq
    have hpq' : ((p : ℝ) + 1) ≤ q := by exact_mod_cast hpq
    have he : Real.exp (((p : ℝ) + 1) * g.η) ≤ Real.exp (q * g.η) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hpq' g.inv_sq_pos.le)
    have := mul_le_mul_of_nonneg_left he g.beta_condition.le
    linarith [hp.2, hq.1]
  rcases lt_trichotomy i j with h | h | h
  · exact (key i j h hi hj).elim
  · exact h
  · exact (key j i h hj hi).elim

theorem projector_mem_unit_interval (A a : ℕ) (x : ℝ) : 0 ≤ com_125.conjugate_projector_intertwining A a x ∧ com_125.conjugate_projector_intertwining A a x ≤ 1 := by
  unfold com_125.conjugate_projector_intertwining
  exact ⟨le_min zero_le_one (le_max_right _ _), min_le_left _ _⟩

theorem index_lt_cutoff_of_mass_gt {B : ℕ} (hB : 2 ≤ B) {c y : ℝ} (hc : 0 ≤ c) (hy : 0 < y) {d : ℕ}
    (h : c < indexed_mass_bound B y d) : d < hom_congruence_of_trace_nondegenerate B c y := by
  have h_loc_4118 : d < finite_measure_bound_3 B := by
    by_contra hd
    rw [not_lt] at hd
    have h_loc_10909 : (finite_measure_bound_3 B : ℝ) / 8 + 2 ≤ d := by
      have h12 : (12 : ℝ) ≤ finite_measure_bound_3 B := by
        unfold finite_measure_bound_3
        push_cast
        have : (2 : ℝ) ≤ B := by exact_mod_cast hB
        linarith
      have : (finite_measure_bound_3 B : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    rw [indexed_mass_bound_eq_zero hy h_loc_10909] at h
    linarith
  have hsub : Finset.range (d + 1) ⊆ (Finset.range (finite_measure_bound_3 B)).filter fun i => c < indexed_mass_bound B y i := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, h.trans_le (indexed_mass_bound_antitone B y (by omega))⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  unfold hom_congruence_of_trace_nondegenerate scale_cutoff_2
  exact lt_of_lt_of_le (Nat.lt_succ_self d) (hcard.trans (le_max_right _ _))

theorem lt_indexed_mass_of_lt_cutoff {B : ℕ} {c y : ℝ} {d : ℕ} (hd : 1 ≤ d) (h : d < hom_congruence_of_trace_nondegenerate B c y) :
    c < indexed_mass_bound B y d := by
  by_contra hW
  rw [not_lt] at hW
  have hsub : ((Finset.range (finite_measure_bound_3 B)).filter fun i => c < indexed_mass_bound B y i) ⊆ Finset.range d := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_range]
    by_contra local_valuation_transfer_of_variable_family
    rw [not_lt] at local_valuation_transfer_of_variable_family
    have := indexed_mass_bound_antitone B y local_valuation_transfer_of_variable_family
    linarith [hi.2]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  unfold hom_congruence_of_trace_nondegenerate scale_cutoff_2 at h
  rcases le_total 1 (((Finset.range (finite_measure_bound_3 B)).filter fun i => c < indexed_mass_bound B y i).card) with h1 | h1
  · rw [max_eq_right h1] at h
    omega
  · rw [max_eq_left h1] at h
    omega

end com_125.FiniteMeasureConstraints

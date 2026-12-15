module
public import P.FlatUltrafilterModel_M04735
public import P.EventuallyAndOfFieldExtensions_M60972
public import P.LeSumLogPrimes_M52725

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace com_125
namespace indexed_polynomial_family_parameter_condition
variable (ω : indexed_polynomial_family_parameter_condition)

theorem sum_weights_of_support_subset {T : Finset Nat.Primes} (h : ω.S ⊆ T) : ∑ P ∈ T, ω.w P = 1 := by
  exact PrimeLevelSets.sum_weights_of_support_subset ω h

theorem hol_101.mono {ε ε' : ℝ} {Q Q' : Nat.Primes → Prop} (h : ω.hol_101 ε Q) (hε : ε ≤ ε')
    (hQ : ∀ P ∈ ω.S, Q P → Q' P) : ω.hol_101 ε' Q' := by
  exact PrimeLevelSets.hol_101.mono ω h hε hQ

theorem holds_outside_small_exception_of_forall {Q : Nat.Primes → Prop} (h : ∀ P ∈ ω.S, Q P) : ω.hol_101 0 Q := by
  exact PrimeLevelSets.holds_outside_small_exception_of_forall ω h

theorem hol_101.eve_100 {ε ε' : ℝ} {Q Q' : Nat.Primes → Prop} (h : ω.hol_101 ε Q) (h' : ω.hol_101 ε' Q') :
    ω.hol_101 (ε + ε') fun P => Q P ∧ Q' P := by
  exact PrimeLevelSets.hol_101.eve_100 ω h h'

theorem holds_outside_small_exception_finset {ι : Type} (s : Finset ι) (ε : ι → ℝ) (Q : ι → Nat.Primes → Prop)
    (h : ∀ i ∈ s, ω.hol_101 (ε i) (Q i)) : ω.hol_101 (∑ i ∈ s, ε i) fun P => ∀ i ∈ s, Q i P := by
  exact PrimeLevelSets.holds_outside_small_exception_finset ω s ε Q h

theorem weighted_markov_bound (f : Nat.Primes → ℝ) (hf : ∀ P, 0 ≤ f P) {B K : ℝ} (hK : 0 < K)
    (hB : ∑ P ∈ ω.S, f P * Real.log P ≤ B) : ω.hol_101 (B / (K * ω.Λ)) fun P => f P < K := by
  classical
  unfold hol_101
  have h_le_72 : 0 < K * ω.Λ := mul_pos hK ω.lambda_pos
  have exh_100 : ∀ P : Nat.Primes, 0 ≤ Real.log P := fun P =>
    Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  refine le_trans (Finset.sum_le_sum (g := fun P => f P * Real.log P / (K * ω.Λ)) fun P hP => ?_) ?_
  · rw [Finset.mem_filter] at hP
    have hfK : K ≤ f P := not_lt.mp hP.2
    calc ω.w P ≤ Real.log P / ω.Λ := ω.weighted_value_le_log_bound P hP.1
      _ = K * Real.log P / (K * ω.Λ) := by field_simp
      _ ≤ f P * Real.log P / (K * ω.Λ) := by gcongr
  · rw [← Finset.sum_div]
    gcongr
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_) hB
    intro P _ _
    exact mul_nonneg (hf P) (exh_100 P)

theorem hol_101.exists {ε : ℝ} {Q : Nat.Primes → Prop} (h : ω.hol_101 ε Q) (hε : ε < 1) : ∃ P ∈ ω.S, Q P := by
  classical
  by_contra eva_108
  push_neg at eva_108
  unfold hol_101 at h
  rw [Finset.filter_true_of_mem (fun P hP => eva_108 P hP), ω.sum_fiber_eq_sum_sigma] at h
  linarith

theorem hol_101.exists_good_point_le_mean_bound {ε B : ℝ} {Q : Nat.Primes → Prop} (h : ω.hol_101 ε Q) (hε : ε < 1)
    (g : Nat.Primes → ℝ) (hg : ∀ P, 0 ≤ g P) (hB : ∑ P ∈ ω.S, ω.w P * g P ≤ B) :
    ∃ P ∈ ω.S, Q P ∧ g P ≤ B / (1 - ε) := by
  classical
  by_contra eva_108
  push_neg at eva_108
  unfold hol_101 at h
  have hsplit := Finset.sum_filter_add_sum_filter_not ω.S Q ω.w
  rw [ω.sum_fiber_eq_sum_sigma] at hsplit
  have h_loc_9509 : ∑ P ∈ ω.S.filter (fun P => ¬ Q P), ω.w P ≤ ε := by convert h
  have hlo_168 : 1 - ε ≤ ∑ P ∈ ω.S.filter Q, ω.w P := by linarith
  have h_loc_6180 : 0 < 1 - ε := by linarith
  have hsub : ∑ P ∈ ω.S.filter Q, ω.w P * g P ≤ ∑ P ∈ ω.S, ω.w P * g P :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ =>
      mul_nonneg (ω.nonneg P) (hg P)
  rcases lt_or_ge B 0 with hB0 | hB0
  · have : 0 ≤ ∑ P ∈ ω.S, ω.w P * g P := Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (hg P)
    linarith
  · obtain ⟨P₀, hP₀, hw₀⟩ : ∃ P ∈ ω.S.filter Q, 0 < ω.w P := by
      by_contra szp_100
      push_neg at szp_100
      have : ∑ P ∈ ω.S.filter Q, ω.w P ≤ 0 := Finset.sum_nonpos szp_100
      linarith
    have hlt : ∑ P ∈ ω.S.filter Q, ω.w P * (B / (1 - ε)) < ∑ P ∈ ω.S.filter Q, ω.w P * g P := by
      apply Finset.sum_lt_sum
      · intro P hP
        rw [Finset.mem_filter] at hP
        exact mul_le_mul_of_nonneg_left (eva_108 P hP.1 hP.2).le (ω.nonneg P)
      · refine ⟨P₀, hP₀, ?_⟩
        rw [Finset.mem_filter] at hP₀
        exact mul_lt_mul_of_pos_left (eva_108 P₀ hP₀.1 hP₀.2) hw₀
    have hc : B ≤ ∑ P ∈ ω.S.filter Q, ω.w P * (B / (1 - ε)) := by
      rw [← Finset.sum_mul]
      calc B = (1 - ε) * (B / (1 - ε)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hlo_168 (div_nonneg hB0 h_loc_6180.le)
    linarith

theorem weighted_prime_sum_le {g : Nat.Primes → ℝ} {B : ℝ} (h : ∀ P ∈ ω.S, g P ≤ B) : ∑ P ∈ ω.S, ω.w P * g P ≤ B := by
  exact PrimeLevelSets.weighted_prime_sum_le ω h

end indexed_polynomial_family_parameter_condition

theorem exists_bounded_prime_filtration {x : ℝ} (hx : 10 ^ 6 ≤ x) : ∃ ω : indexed_polynomial_family_parameter_condition,
    ω.S = primes_in_interval x (4 * x) ∧ ω.Λ = ∑ P ∈ primes_in_interval x (4 * x), Real.log P ∧ x ≤ ω.Λ ∧
    (∀ P ∈ ω.S, ω.w P = Real.log P / ω.Λ) ∧ ω.BoundedFiltration x (4 * x) ∧
    ∀ (ε : ℝ) (Q : Nat.Primes → Prop), ω.hol_101 ε Q ↔ prime_interval_estimate x (4 * x) ε Q := by
  classical
  set Λ₀ := ∑ P ∈ primes_in_interval x (4 * x), Real.log P with h_le_7423
  have exh_100 : ∀ P : Nat.Primes, 0 ≤ Real.log P := fun P =>
    Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have hmem : ∀ P : Nat.Primes, P ∈ primes_in_interval x (4 * x) ↔ (P : ℕ) < ⌊4 * x⌋₊ + 1 ∧ x ≤ (P : ℝ) := by
    intro P
    have h1 : P ∈ primes_in_range (4 * x) ↔ (P : ℕ) < ⌊4 * x⌋₊ + 1 :=
      (Finset.mem_subtype (p := Nat.Prime) (a := P)).trans Finset.mem_range
    exact (Finset.mem_filter (s := primes_in_range (4 * x)) (p := fun P : Nat.Primes => x ≤ (P : ℝ))).trans
      (and_congr_left' h1)
  have heq : Λ₀ = ∑ p ∈ (Finset.range (⌊4 * x⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)),
      Real.log p := by
    refine Finset.sum_bij' (fun P _ => (P : ℕ)) (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2.1⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro P hP
      rw [hmem] at hP
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hP.1, P.2, hP.2⟩
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_range] at hp
      exact (hmem _).2 ⟨hp.1, hp.2.2⟩
    · intro P _
      rfl
    · intro p _
      rfl
    · intro P _
      rfl
  have h_loc_18941 : x ≤ Λ₀ := by
    rw [heq]
    exact com_125.ChebyshevIntervals.le_sum_log_primes hx
  have h_lt_1291 : 0 < Λ₀ := by linarith
  refine ⟨⟨primes_in_interval x (4 * x), fun P => if P ∈ primes_in_interval x (4 * x) then Real.log P / Λ₀ else 0, Λ₀, h_lt_1291,
    ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, h_loc_18941, ?_, ?_, ?_⟩
  · intro P hP
    rw [hmem] at hP
    have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by linarith [hP.2]
    exact_mod_cast h7
  · intro P
    split_ifs
    · exact div_nonneg (exh_100 P) h_lt_1291.le
    · exact le_refl 0
  · intro P hP
    rw [if_neg hP]
  · show ∑ P ∈ primes_in_interval x (4 * x), (if P ∈ primes_in_interval x (4 * x) then Real.log P / Λ₀ else 0) = 1
    rw [Finset.sum_ite_of_true (fun P hP => hP), ← Finset.sum_div, ← h_le_7423, div_self h_lt_1291.ne']
  · intro P hP
    rw [if_pos hP]
  · intro P hP
    exact if_pos hP
  · intro P hP
    rw [hmem] at hP
    refine ⟨hP.2, ?_⟩
    have h1 : (P : ℕ) ≤ ⌊4 * x⌋₊ := by omega
    have h2 : ((P : ℕ) : ℝ) ≤ (⌊4 * x⌋₊ : ℝ) := by exact_mod_cast h1
    have h3 := Nat.floor_le (show (0 : ℝ) ≤ 4 * x by linarith)
    linarith
  · intro ε Q
    unfold indexed_polynomial_family_parameter_condition.hol_101 prime_interval_estimate
    show ∑ P ∈ (primes_in_interval x (4 * x)).filter (fun P => ¬ Q P),
        (if P ∈ primes_in_interval x (4 * x) then Real.log P / Λ₀ else 0) ≤ ε ↔
      ∑ P ∈ (primes_in_interval x (4 * x)).filter (fun P => ¬ Q P), Real.log P ≤ ε * Λ₀
    rw [Finset.sum_ite_of_true (fun P hP => (Finset.mem_filter.mp hP).1), ← Finset.sum_div,
      div_le_iff₀ h_lt_1291]

end com_125

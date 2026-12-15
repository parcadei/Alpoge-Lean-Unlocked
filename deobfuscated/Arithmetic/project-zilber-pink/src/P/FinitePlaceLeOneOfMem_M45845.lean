module

public import P.ExistsLipschitzWeightedSequence_M20616

@[expose] public section

namespace com_125

open Real MeasureTheory Filter

variable {Γ : Type*} [Fintype Γ] {sh : Γ → ℕ → ℝ}

theorem measure_profile_condition.finite_place_le_one_of_mem (h : measure_profile_condition sh) (c : Γ) (p : ℕ) : sh c p ≤ 1 :=
  (Finset.single_le_sum (fun c' _ => h.1 c' p) (Finset.mem_univ c)).trans (h.2.1 p)

theorem truncated_weighted_sum_congr {a b : ℕ → ℝ} (hab : ∀ p, p.Prime → a p = b p) :
    truncated_weighted_sum a = truncated_weighted_sum b := by
  funext X
  unfold truncated_weighted_sum
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [hab p (Finset.mem_filter.1 hp).2]

theorem real_sequence_profile_congr {a b : ℕ → ℝ} (α : ℝ) (hab : ∀ p, p.Prime → a p = b p) :
    real_sequence_profile a α = real_sequence_profile b α := by
  unfold real_sequence_profile weighted_sequence_sum
  rw [truncated_weighted_sum_congr hab]

theorem profile_one_eq_prime_weight : real_sequence_profile (fun _ => 1) 1 = prime_weight_function := by
  unfold real_sequence_profile prime_weight_function weighted_sequence_sum window_kernel
    truncated_weighted_sum prime_count_scale
  simp only [one_mul]

theorem measure_profile_condition.prime_remainder_mem_unit_interval (h : measure_profile_condition sh) (p : ℕ) :
    0 ≤ (if p.Prime then 1 - ∑ c, sh c p else 0) ∧
      (if p.Prime then 1 - ∑ c, sh c p else 0) ≤ 1 := by
  split_ifs
  · exact ⟨by linarith [h.2.1 p], by linarith [Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) => h.1 c p]⟩
  · exact ⟨le_rfl, zero_le_one⟩

theorem measure_profile_condition.finite_support_prime_remainder (h : measure_profile_condition sh) :
    (Function.support fun p : ℕ => if p.Prime then 1 - ∑ c, sh c p else 0).Finite := by
  refine h.2.2.subset fun p hp => ?_
  simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hp
  exact ⟨hp.1, fun h1 => hp.2 (by rw [h1]; ring)⟩

theorem prime_weight_eq_sum_profiles [Nonempty Γ] (h : measure_profile_condition sh) {t : ℝ} (ht : 0 ≤ t) :
    prime_weight_function t = ∑ c, real_sequence_profile (sh c) (1 / Fintype.card Γ) t +
      real_sequence_profile (fun p => if p.Prime then 1 - ∑ c, sh c p else 0) 0 t := by
  have hn : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 Fintype.card_pos
  have hsum := real_sequence_profile_sum (ι := Option Γ) Finset.univ
    (a := fun i => Option.elim i (fun p => if p.Prime then 1 - ∑ c, sh c p else 0) sh)
    (α := fun i => Option.elim i 0 fun _ => 1 / (Fintype.card Γ : ℝ))
    (fun i p => by cases i <;> simp only [Option.elim] <;> first | exact (h.prime_remainder_mem_unit_interval p).1 | exact h.1 _ p)
    (fun i p => by cases i <;> simp only [Option.elim] <;> first | exact (h.prime_remainder_mem_unit_interval p).2 | exact h.finite_place_le_one_of_mem _ p)
    (fun i => by cases i <;> simp only [Option.elim] <;> first | exact le_rfl | positivity)
    (fun i => by
      cases i <;> simp only [Option.elim]
      · exact zero_le_one
      · rw [div_le_one hn]
        exact_mod_cast Fintype.card_pos)
    ht
  simp only [Fintype.sum_option, Option.elim] at hsum
  have hα : (0 : ℝ) + ∑ _c : Γ, 1 / (Fintype.card Γ : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, zero_add, mul_one_div_cancel hn.ne']
  rw [hα, real_sequence_profile_congr 1 (b := fun _ => 1) (fun p hp => by simp [hp]),
    profile_one_eq_prime_weight] at hsum
  rw [hsum, add_comm]

end com_125

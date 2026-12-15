module

public import P.ExistsBoundedLocalIdealExpansion_M50631

@[expose] public section

namespace Ari_102.PolynomialEliminationData.ResidueCoordinates
open Finset FiniteCombinatorics_1 Classical
open Fintype (card)
noncomputable section

section
variable {k k' : ℤ} {a b : ℚ} {ι : Type}

lemma support_condition_of_le (h : rational_weight_condition_1 k a) (hk : k' ≤ k) : rational_weight_condition_1 k' a := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨n, rfl⟩ := Int.le.dest hk
  exact ⟨2 ^ n * z, by rw [zpow_add₀ two_ne_zero, zpow_natCast]; push_cast; ring⟩

lemma rational_weight_zero : rational_weight_condition_1 k 0 := ⟨0, by simp⟩

lemma rational_weight_add (h : rational_weight_condition_1 k a) (h' : rational_weight_condition_1 k b) : rational_weight_condition_1 k (a + b) := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨z', rfl⟩ := h'
  exact ⟨z + z', by push_cast; ring⟩

lemma rational_weight_sub (h : rational_weight_condition_1 k a) (h' : rational_weight_condition_1 k b) : rational_weight_condition_1 k (a - b) := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨z', rfl⟩ := h'
  exact ⟨z - z', by push_cast; ring⟩

lemma rational_weight_mul (h : rational_weight_condition_1 k a) (h' : rational_weight_condition_1 k' b) : rational_weight_condition_1 (k + k') (a * b) := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨z', rfl⟩ := h'
  exact ⟨z * z', by rw [zpow_add₀ two_ne_zero]; push_cast; ring⟩

lemma rational_weight_indicator (p : Prop) : rational_weight_condition_1 0 (algebraic_independent_of_adjoin_eq_top p) := by
  by_cases hp : p
  exacts [⟨1, by simp [hp]⟩, ⟨0, by simp [hp]⟩]

lemma rational_weight_sum {s : Finset ι} {f : ι → ℚ} (h : ∀ j ∈ s, rational_weight_condition_1 k (f j)) : rational_weight_condition_1 k (∑ j ∈ s, f j) :=
  sum_induction _ _ (fun _ _ => rational_weight_add) rational_weight_zero h

lemma rational_weight_prod (s : Finset ι) {k : ι → ℤ} {f : ι → ℚ} (h : ∀ j, rational_weight_condition_1 (k j) (f j)) :
    rational_weight_condition_1 (∑ j ∈ s, k j) (∏ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert j s hj ih => rw [sum_insert hj, prod_insert hj]; exact rational_weight_mul (h j) ih
end

lemma eval_residual_proposition (p : Prop) : ev (algebraic_independent_of_adjoin_eq_top p) = algebraic_independent_of_adjoin_eq_top p := by
  by_cases hp : p
  · simpa [hp] using evaluation_int_cast 1
  · simpa [hp] using evaluation_int_cast 0

lemma coeff_prod_linear_apply {ι : Type} (s : Finset ι) (f : ι → DifferentialHeightData) : ev (∏ j ∈ s, f j) = ∏ j ∈ s, ev (f j) := by
  induction s using Finset.induction_on with
  | empty => simpa using evaluation_int_cast 1
  | insert j s hj ih => rw [prod_insert hj, prod_insert hj, ev_mul_congr, ih]

variable {U : Type} [Fintype U] {σ : ℕ}

lemma sum_option_bool {K : Type} [AddCommMonoid K] (f : finite_support_data → K) :
    ∑ t, f t = f none + (f (some true) + f (some false)) := by
  rw [Fintype.sum_option, Fintype.sum_bool]

lemma sum_product_boolean_expansion (w : (U → Bool) → ℚ) (g : U → finite_support_data → ℚ) :
    ∑ st : U → finite_support_data, w (fun u => decide (st u = some false)) * ∏ u, g u (st u) =
      ∑ S : U → Bool, w S * ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false)) := by
  have hfac : ∀ (u : U) (v : Bool), cond v (g u (some false)) (∑ t, g u t - g u (some false)) =
      ∑ t, algebraic_independent_of_adjoin_eq_top (v = decide (t = some false)) * g u t := fun u v => by
    rw [sum_option_bool, sum_option_bool]
    cases v
    · simp [← add_assoc]
    · simp
  simp only [hfac, ← sum_pi_prod_eq_prod_sum, prod_mul_distrib, prod_indicator_eq_indicator_forall, ← funext_iff, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun st _ => ?_
  simp only [mul_left_comm (w _), sum_indicator_eq_mul]

lemma abs_weighted_state_sum_le {e : ℕ} (g : U → finite_support_data → ℚ) (hI : ∀ u, |∑ t, g u t| ≤ 1)
    (hE : ∀ u, |g u (some false)| ≤ 1 / 2 ^ e) :
    |∑ st : U → finite_support_data, algebraic_independent_of_adjoin_eq_top (σ < #{u | st u = some false}) * ∏ u, g u (st u)| ≤ 2 ^ (2 * card U) / 2 ^ (e * σ) := by
  have he : (1 : ℚ) / 2 ^ e ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ one_le_two)
  have hS := sum_product_boolean_expansion (fun S => algebraic_independent_of_adjoin_eq_top (σ < #{u | S u = true})) g
  simp only [decide_eq_true_eq] at hS
  have h_loc_5629 : ∀ S : U → Bool, |algebraic_independent_of_adjoin_eq_top (σ < #{u | S u = true}) *
      ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false))| ≤ 2 ^ card U * (1 / 2 ^ e) ^ σ := by
    intro S
    by_cases hσ : σ < #{u | S u = true}
    swap
    · rw [indicator_eq_zero_of_not hσ, zero_mul, abs_zero]; positivity
    rw [indicator_eq_one_of_true hσ, one_mul, abs_prod]
    calc _ ≤ ∏ u, 2 * (if S u = true then (1 : ℚ) / 2 ^ e else 1) := by
          refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun u _ => ?_
          have h1 := hI u
          have h2 := hE u
          have h3 := abs_nonneg (g u (some false))
          cases S u
          · simp only [Bool.cond_false, Bool.false_eq_true, ite_false]
            linarith [abs_sub (∑ t, g u t) (g u (some false))]
          · simp only [Bool.cond_true, ite_true]
            linarith
      _ = 2 ^ card U * (1 / 2 ^ e) ^ #{u | S u = true} := by
          rw [prod_mul_distrib, prod_const, card_univ, ← prod_filter, prod_const]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) he hσ.le) (by positivity)
  rw [hS]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun S _ => h_loc_5629 S).trans_eq ?_)
  have hcard : card (U → Bool) = 2 ^ card U := by simp
  rw [card_univ, hcard, nsmul_eq_mul, two_mul, pow_add, pow_mul, one_div_pow]
  push_cast
  ring

lemma rational_weight_of_card_gt {b ζ : ℕ} (g : U → finite_support_data → ℚ) (hI : ∀ u, rational_weight_condition_1 0 (∑ t, g u t))
    (hE : ∀ u, rational_weight_condition_1 (-b) (g u (some false))) (int_109 : ∀ u, rational_weight_condition_1 ζ (g u (some true))) (st : U → finite_support_data)
    (hσ : σ < #{u | st u = some true}) : rational_weight_condition_1 (ζ * σ - b * card U) (∏ u, g u (st u)) := by
  have hX : ∀ u, rational_weight_condition_1 (-b) (g u none) := fun u => by
    have := rational_weight_sub (support_condition_of_le (hI u) (by omega)) (rational_weight_add (support_condition_of_le (int_109 u) (by omega)) (hE u))
    rwa [sum_option_bool, add_sub_cancel_right] at this
  have hfac : ∀ u, rational_weight_condition_1 ((if st u = some true then (ζ : ℤ) else 0) - b) (g u (st u)) := fun u => by
    rcases st u with _ | _ | _
    · simpa using hX u
    · simpa using hE u
    · exact support_condition_of_le (int_109 u) (by simp)
  refine support_condition_of_le (rational_weight_prod univ hfac) ?_
  rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_comm _ (b : ℤ),
    mul_comm _ (ζ : ℤ)]
  gcongr

lemma one_eq_sum_threshold_indicators (n : Bool → ℕ) :
    (1 : ℚ) = algebraic_independent_of_adjoin_eq_top (∀ b, n b ≤ σ) + algebraic_independent_of_adjoin_eq_top (σ < n false) + algebraic_independent_of_adjoin_eq_top (n false ≤ σ ∧ σ < n true) := by
  rw [Bool.forall_bool]
  simp only [← not_le]
  by_cases h : n false ≤ σ <;> by_cases h' : n true ≤ σ <;> simp [h, h', -not_le]

end
end Ari_102.PolynomialEliminationData.ResidueCoordinates

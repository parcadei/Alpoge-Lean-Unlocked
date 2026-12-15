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
  · exact ⟨1, by simp [indicator_eq_one_of_true hp]⟩
  · exact ⟨0, by simp [indicator_eq_zero_of_not hp]⟩

lemma rational_weight_sum {s : Finset ι} {f : ι → ℚ} (h : ∀ j ∈ s, rational_weight_condition_1 k (f j)) : rational_weight_condition_1 k (∑ j ∈ s, f j) :=
  sum_induction f (rational_weight_condition_1 k) (fun _ _ => rational_weight_add) rational_weight_zero h

lemma rational_weight_prod (s : Finset ι) {k : ι → ℤ} {f : ι → ℚ} (h : ∀ j, rational_weight_condition_1 (k j) (f j)) :
    rational_weight_condition_1 (∑ j ∈ s, k j) (∏ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert j s hj ih => rw [prod_insert hj, sum_insert hj]; exact rational_weight_mul (h j) ih
end

private lemma valuation_degree_bound_aux : ev 1 = 1 := by exact_mod_cast evaluation_int_cast 1

private lemma finite_place_approximation : ev 0 = 0 := by exact_mod_cast evaluation_int_cast 0

lemma eval_residual_proposition (p : Prop) : ev (algebraic_independent_of_adjoin_eq_top p) = algebraic_independent_of_adjoin_eq_top p := by
  by_cases hp : p
  · rw [indicator_eq_one_of_true hp, indicator_eq_one_of_true hp, valuation_degree_bound_aux]
  · rw [indicator_eq_zero_of_not hp, indicator_eq_zero_of_not hp, finite_place_approximation]

lemma coeff_prod_linear_apply {ι : Type} (s : Finset ι) (f : ι → DifferentialHeightData) : ev (∏ j ∈ s, f j) = ∏ j ∈ s, ev (f j) := by
  induction s using Finset.induction_on with
  | empty => simp [valuation_degree_bound_aux]
  | insert j s hj ih => rw [prod_insert hj, prod_insert hj, ev_mul_congr, ih]

variable {U : Type} [Fintype U] {σ : ℕ}

lemma sum_option_bool {K : Type} [AddCommMonoid K] (f : finite_support_data → K) :
    ∑ t, f t = f none + (f (some true) + f (some false)) := by
  rw [Fintype.sum_option, Fintype.sum_bool]

lemma sum_product_boolean_expansion (w : (U → Bool) → ℚ) (g : U → finite_support_data → ℚ) :
    ∑ st : U → finite_support_data, w (fun u => decide (st u = some false)) * ∏ u, g u (st u) =
      ∑ S : U → Bool, w S * ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false)) := by
  have key : ∀ S : U → Bool, ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false)) =
      ∑ st : U → finite_support_data, algebraic_independent_of_adjoin_eq_top (S = fun u => decide (st u = some false)) * ∏ u, g u (st u) := by
    intro S
    have hf : ∀ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false)) =
        ∑ t, algebraic_independent_of_adjoin_eq_top (S u = decide (t = some false)) * g u t := by
      intro u
      rw [sum_option_bool, sum_option_bool (fun t => algebraic_independent_of_adjoin_eq_top (S u = decide (t = some false)) * g u t)]
      cases S u <;> simp; ring
    simp_rw [hf]
    rw [← sum_pi_prod_eq_prod_sum]
    refine sum_congr rfl fun st _ => ?_
    rw [prod_mul_distrib, prod_indicator_eq_indicator_forall]
    congr 1
    exact indicator_congr funext_iff.symm
  symm
  simp_rw [key, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun st _ => ?_
  simp_rw [mul_left_comm (w _)]
  exact sum_indicator_eq_mul _ (fun S => w S * ∏ u, g u (st u))

lemma abs_weighted_state_sum_le {e : ℕ} (g : U → finite_support_data → ℚ) (hI : ∀ u, |∑ t, g u t| ≤ 1)
    (hE : ∀ u, |g u (some false)| ≤ 1 / 2 ^ e) :
    |∑ st : U → finite_support_data, algebraic_independent_of_adjoin_eq_top (σ < #{u | st u = some false}) * ∏ u, g u (st u)| ≤ 2 ^ (2 * card U) / 2 ^ (e * σ) := by
  have hw := sum_product_boolean_expansion (fun S : U → Bool => (algebraic_independent_of_adjoin_eq_top (σ < #{u | S u = true}) : ℚ)) g
  simp only [decide_eq_true_eq] at hw
  rw [hw]
  set ε : ℚ := 1 / 2 ^ e with hε
  have hε0 : 0 ≤ ε := by positivity
  have congruent_one_pow : ε ≤ 1 := by rw [hε]; exact div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)
  have hfac : ∀ (S : U → Bool) u,
      |cond (S u) (g u (some false)) (∑ t, g u t - g u (some false))| ≤ 2 * cond (S u) ε 1 := by
    intro S u
    cases S u
    · simp only [cond_false, mul_one]
      linarith [abs_sub (∑ t, g u t) (g u (some false)), hI u, hE u]
    · simp only [cond_true]
      linarith [hE u]
  have h_loc_5629 : ∀ S : U → Bool,
      |(algebraic_independent_of_adjoin_eq_top (σ < #{u | S u = true}) : ℚ) * ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false))|
        ≤ 2 ^ card U * ε ^ σ := by
    intro S
    by_cases h : σ < #{u | S u = true}
    · rw [indicator_eq_one_of_true h, one_mul, abs_prod]
      calc ∏ u, |cond (S u) (g u (some false)) (∑ t, g u t - g u (some false))|
          ≤ ∏ u, 2 * cond (S u) ε 1 := by gcongr with u; exact hfac S u
        _ = 2 ^ card U * ε ^ #{u | S u = true} := by
          rw [prod_mul_distrib, prod_const, card_univ]
          congr 1
          simp [cond_eq_ite, prod_ite, prod_const]
        _ ≤ 2 ^ card U * ε ^ σ :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε0 congruent_one_pow h.le) (by positivity)
    · rw [indicator_eq_zero_of_not h, zero_mul, abs_zero]
      positivity
  calc _ ≤ ∑ S : U → Bool,
        |(algebraic_independent_of_adjoin_eq_top (σ < #{u | S u = true}) : ℚ) * ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false))| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S : U → Bool, 2 ^ card U * ε ^ σ := sum_le_sum fun S _ => h_loc_5629 S
    _ = 2 ^ (2 * card U) / 2 ^ (e * σ) := by
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, hε,
        show 2 * card U = card U + card U by ring, pow_add, pow_mul]
      push_cast
      ring

lemma rational_weight_of_card_gt {b ζ : ℕ} (g : U → finite_support_data → ℚ) (hI : ∀ u, rational_weight_condition_1 0 (∑ t, g u t))
    (hE : ∀ u, rational_weight_condition_1 (-b) (g u (some false))) (int_109 : ∀ u, rational_weight_condition_1 ζ (g u (some true))) (st : U → finite_support_data)
    (hσ : σ < #{u | st u = some true}) : rational_weight_condition_1 (ζ * σ - b * card U) (∏ u, g u (st u)) := by
  have hk : ∀ u, rational_weight_condition_1 ((if st u = some true then (ζ : ℤ) else 0) - b) (g u (st u)) := by
    intro u
    have hZ' : rational_weight_condition_1 (-b) (g u (some true)) := support_condition_of_le (int_109 u) (by omega)
    have hI' : rational_weight_condition_1 (-b) (∑ t, g u t) := support_condition_of_le (hI u) (by omega)
    match h : st u with
    | none =>
      rw [if_neg (by simp), zero_sub]
      have hn : g u none = ∑ t, g u t - (g u (some true) + g u (some false)) := by
        rw [sum_option_bool]; ring
      rw [hn]
      exact rational_weight_sub hI' (rational_weight_add hZ' (hE u))
    | some false =>
      rw [if_neg (by simp), zero_sub]
      exact hE u
    | some true =>
      rw [if_pos rfl]
      exact support_condition_of_le (int_109 u) (by omega)
  refine support_condition_of_le (rational_weight_prod univ hk) ?_
  rw [sum_sub_distrib, sum_const, card_univ, ← sum_filter, sum_const]
  have : (σ : ℤ) ≤ #{u | st u = some true} := by exact_mod_cast hσ.le
  simp only [nsmul_eq_mul]
  nlinarith

lemma one_eq_sum_threshold_indicators (n : Bool → ℕ) :
    (1 : ℚ) = algebraic_independent_of_adjoin_eq_top (∀ b, n b ≤ σ) + algebraic_independent_of_adjoin_eq_top (σ < n false) + algebraic_independent_of_adjoin_eq_top (n false ≤ σ ∧ σ < n true) := by
  rw [Bool.forall_bool]
  unfold algebraic_independent_of_adjoin_eq_top
  split_ifs <;> first | (exfalso; omega) | norm_num

end
end Ari_102.PolynomialEliminationData.ResidueCoordinates

module
public import P.FgAdjoinAndIsTranscendenceBasis_M02841
import P.FinitePlaceApproximation_M83253

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical ResidueCoordinates
open Fintype (card)
noncomputable section

structure FilteredNilpotentGenerators (X : Type) (J z : ℕ) where
  t : Fin J → X → ℤ
  h : Fin J → ℤ
  dg : Bool → Fin (z + 1) → X → SignType

abbrev AnalyticParametrization (J z : ℕ) := Fin J ⊕ Option (Fin 3 × Fin (z + 1))

variable {X polar_bilinear_form : Type} {J z : ℕ}
def FilteredNilpotentGenerators.filtered_sign_index (B : FilteredNilpotentGenerators X J z) (lo hi : ℕ) (c : Fin 3) (k : Fin (z + 1)) (x : X) : SignType × ℤ :=
  ![(B.dg false k x, (lo : ℤ) - k.1), (B.dg true k x, -((hi : ℤ) + k.1)), (-B.dg false k x, (lo : ℤ) - k.1)] c
def FilteredNilpotentGenerators.term (B : FilteredNilpotentGenerators X J z) (lo hi i : ℕ) (I : X → Prop) (x : X) : AnalyticParametrization J z → DifferentialHeightData :=
  Sum.elim (fun j => (B.t j x : DifferentialHeightData) * mono i (1, -B.h j)) fun o =>
    o.elim (algebraic_independent_of_adjoin_eq_top (I x)) fun d => mono i (B.filtered_sign_index lo hi d.1 d.2 x)
def FilteredNilpotentGenerators.Spec (B : FilteredNilpotentGenerators X J z) (lo hi acc : ℕ) (I : X → Prop) : Prop :=
  (∀ j, -(lo : ℤ) ≤ B.h j ∧ B.h j < hi) ∧ ∀ x, (algebraic_independent_of_adjoin_eq_top (I x) : ℚ) = ∑ j, (2 : ℚ) ^ B.h j * B.t j x +
      ∑ k, ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) + ∑ k, ((B.dg true k x : ℤ) : ℚ) * 2 ^ (hi + k.1) ∧
    |∑ k, ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)| ≤ 1 / 2 ^ acc

private lemma abs_integer_le_pow_of_dyadic_bound {E : ℤ} {lo acc : ℕ} (h : |(E : ℚ) / 2 ^ lo| ≤ 1 / 2 ^ acc) (hz : lo ≤ acc + z) :
    |E| ≤ 2 ^ z := by
  have h2 : (0 : ℚ) < 2 ^ acc := by positivity
  rw [abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ lo), div_le_div_iff₀ (by positivity) h2, one_mul] at h
  have h3 : (2 : ℚ) ^ lo ≤ 2 ^ z * 2 ^ acc := by
    rw [← pow_add, add_comm]; exact pow_le_pow_right₀ one_le_two hz
  have : |(E : ℚ)| ≤ 2 ^ z := le_of_mul_le_mul_right (h.trans h3) h2
  exact_mod_cast this

theorem exists_prime_window_generators {I : X → Prop} {_ : DecidablePred I} {Num_100 : (X → ℤ) → Prop} {lo hi acc : ℕ}
    (h : BoundedIntegralPolynomialData (fun x => if I x then 1 else 0) Num_100 J lo hi acc z) (hz : lo ≤ acc + z) :
    ∃ B : FilteredNilpotentGenerators X J z, (∀ j, Num_100 (B.t j)) ∧ B.Spec lo hi acc I := by
  obtain ⟨t, e, E, Z, h1, h2⟩ := h
  choose deriv_adjoint_exponential h_loc_4519 using fun x => exists_indep_uniform_split (abs_integer_le_pow_of_dyadic_bound (h2 x).2.1 hz)
  choose hermitian_coordinate_derivation h_loc_13288 using fun x => exists_indep_uniform_split (h2 x).2.2
  have affine_product_remainder_le : ∀ x, ∑ k : Fin (z + 1), ((deriv_adjoint_exponential x k : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) = (E x : ℚ) / 2 ^ lo := by
    intro x; rw [h_loc_4519 x]; push_cast; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast, mul_div_assoc]
  have sZ : ∀ x, ∑ k : Fin (z + 1), ((hermitian_coordinate_derivation x k : ℤ) : ℚ) * 2 ^ (hi + k.1) = 2 ^ hi * (Z x : ℚ) := by
    intro x; rw [h_loc_13288 x]; push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_add]; ring
  refine ⟨⟨t, e, fun c k x => cond c (hermitian_coordinate_derivation x k) (deriv_adjoint_exponential x k)⟩, fun j => (h1 j).1, fun j => (h1 j).2, fun x => ?_⟩
  dsimp only
  simp only [Bool.cond_false, Bool.cond_true, affine_product_remainder_le, sZ]
  refine ⟨?_, (h2 x).2.1⟩
  rw [← (h2 x).1]; by_cases hx : I x <;> simp [algebraic_independent_of_adjoin_eq_top, hx]

def faithful_killing_representation [Fintype polar_bilinear_form] (st : polar_bilinear_form → AnalyticParametrization J z) (c : Fin 3) : ℕ := #{b | ∃ k, st b = .inr (some (c, k))}
def parametrization_support_condition [Fintype polar_bilinear_form] (κ : ℕ) (s : finite_support_data) (st : polar_bilinear_form → AnalyticParametrization J z) : Prop :=
  s.elim ((∀ b, st b ≠ .inr none) ∧ faithful_killing_representation st 2 = 0 ∧ faithful_killing_representation st 0 ≤ κ ∧ faithful_killing_representation st 1 ≤ κ) fun c =>
    cond c ((∀ b, st b ≠ .inr none) ∧ faithful_killing_representation st 2 = 0 ∧ faithful_killing_representation st 0 ≤ κ ∧ κ < faithful_killing_representation st 1)
      ((∀ b j, st b ≠ .inl j) ∧ faithful_killing_representation st 1 = 0 ∧ κ < faithful_killing_representation st 0)
def FilteredNilpotentGenerators.exists_eventual_affine_exponent [Fintype polar_bilinear_form] (B : FilteredNilpotentGenerators X J z) (lo hi i κ : ℕ) (I : X → Prop) (x : polar_bilinear_form → X) (s : finite_support_data) : DifferentialHeightData :=
  ∑ st : polar_bilinear_form → AnalyticParametrization J z, algebraic_independent_of_adjoin_eq_top (parametrization_support_condition κ s st) * ∏ b, B.term lo hi i I (x b) (st b)

private def parametrization_case (c : Fin 3) (s : AnalyticParametrization J z) : Prop := ∃ k, s = .inr (some (c, k))
private def admissible_parametrization (s : AnalyticParametrization J z) : Prop := (∀ j, s ≠ .inl j) ∧ ¬ parametrization_case 1 s
private def parametrization_condition (s : AnalyticParametrization J z) : Prop := s ≠ .inr none ∧ ¬ parametrization_case 2 s

section values
variable {B : FilteredNilpotentGenerators X J z} {lo hi acc i : ℕ} {I : X → Prop}

private def FilteredNilpotentGenerators.neg_mul_error_bound (B : FilteredNilpotentGenerators X J z) (lo : ℕ) (x : X) : ℚ := ∑ k, ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)

private lemma eval_term_left (x : X) (j : Fin J) : ev (B.term lo hi i I x (.inl j)) = 2 ^ B.h j * B.t j x := by
  simp [FilteredNilpotentGenerators.term, ev_mul_congr, eval_mem_complexity_filtration_1, evaluation_int_cast, mul_comm]
private lemma eval_term_none (x : X) : ev (B.term lo hi i I x (.inr none)) = algebraic_independent_of_adjoin_eq_top (I x) := by
  simp [FilteredNilpotentGenerators.term, eval_residual_proposition]
private lemma eval_term_low (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (0, k)))) = ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) := by
  simp [FilteredNilpotentGenerators.term, FilteredNilpotentGenerators.filtered_sign_index, eval_mem_complexity_filtration_1]
private lemma eval_term_high (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (1, k)))) = ((B.dg true k x : ℤ) : ℚ) * 2 ^ (hi + k.1) := by
  simp [FilteredNilpotentGenerators.term, FilteredNilpotentGenerators.filtered_sign_index, eval_mem_complexity_filtration_1, ← zpow_natCast]
private lemma eval_term_neg_low (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (2, k)))) = -(((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)) := by
  simp [FilteredNilpotentGenerators.term, FilteredNilpotentGenerators.filtered_sign_index, eval_mem_complexity_filtration_1]

private lemma sum_split_three_fibers (f : AnalyticParametrization J z → ℚ) : ∑ s, f s = ∑ j, f (.inl j) + (f (.inr none) +
    (∑ k, f (.inr (some (0, k))) + ∑ k, f (.inr (some (1, k))) + ∑ k, f (.inr (some (2, k))))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_prod_type, Fin.sum_univ_three]

private lemma sum_case_indicator_eq_cond (x : X) (v : Bool) :
    ∑ s, algebraic_independent_of_adjoin_eq_top (v = decide (parametrization_case 0 s)) * (algebraic_independent_of_adjoin_eq_top (admissible_parametrization s) * ev (B.term lo hi i I x s)) =
      cond v (B.neg_mul_error_bound lo x) (algebraic_independent_of_adjoin_eq_top (I x) - B.neg_mul_error_bound lo x) := by
  rw [sum_split_three_fibers]
  simp only [eval_term_left, eval_term_none, eval_term_low, eval_term_high, eval_term_neg_low]
  cases v <;> simp [parametrization_case, admissible_parametrization, FilteredNilpotentGenerators.neg_mul_error_bound, algebraic_independent_of_adjoin_eq_top]
  ring

private lemma sum_case_indicator_eq_cond_of_spec (h : B.Spec lo hi acc I) (x : X) (v : Bool) :
    ∑ s, algebraic_independent_of_adjoin_eq_top (v = decide (parametrization_case 0 s)) * (algebraic_independent_of_adjoin_eq_top (parametrization_condition s) * ev (B.term lo hi i I x s)) =
      cond v (B.neg_mul_error_bound lo x) (algebraic_independent_of_adjoin_eq_top (I x) - B.neg_mul_error_bound lo x) := by
  rw [sum_split_three_fibers]
  simp only [eval_term_left, eval_term_none, eval_term_low, eval_term_high, eval_term_neg_low]
  cases v
  · have e := (h.2 x).1
    simp only [algebraic_independent_of_adjoin_eq_top] at e
    simp at e
    simp [parametrization_case, parametrization_condition, FilteredNilpotentGenerators.neg_mul_error_bound, algebraic_independent_of_adjoin_eq_top]
    linarith
  · simp [parametrization_case, parametrization_condition, FilteredNilpotentGenerators.neg_mul_error_bound, algebraic_independent_of_adjoin_eq_top]

private lemma rational_weight_term (x : X) {s : AnalyticParametrization J z} (hs : parametrization_case 1 s) : rational_weight_condition_1 hi (ev (B.term lo hi i I x s)) := by
  obtain ⟨k, rfl⟩ := hs
  rw [eval_term_high]
  refine ⟨(B.dg true k x : ℤ) * 2 ^ k.1, ?_⟩
  push_cast; rw [zpow_natCast, pow_add]; ring

private lemma term_eval_rational_weight (h : B.Spec lo hi acc I) (x : X) (s : AnalyticParametrization J z) :
    rational_weight_condition_1 (-lo) (ev (B.term lo hi i I x s)) := by
  have hE : ∀ k : Fin (z + 1), rational_weight_condition_1 (-lo) (((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)) := fun k =>
    ⟨(B.dg false k x : ℤ) * 2 ^ k.1, by push_cast; rw [zpow_sub₀ two_ne_zero, zpow_neg, zpow_natCast, zpow_natCast]; ring⟩
  rcases s with j | _ | ⟨c, k⟩
  · rw [eval_term_left]
    refine ⟨2 ^ (B.h j + lo).toNat * B.t j x, ?_⟩
    push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg (by linarith [(h.1 j).1]), ← mul_assoc, ← zpow_add₀ two_ne_zero]
    ring_nf
  · rw [eval_term_none]; exact support_condition_of_le (rational_weight_indicator _) (by simp)
  · fin_cases c
    · show rational_weight_condition_1 _ (ev (B.term lo hi i I x (.inr (some (0, k)))))
      exact (eval_term_low x k).symm ▸ hE k
    · show rational_weight_condition_1 _ (ev (B.term lo hi i I x (.inr (some (1, k)))))
      exact support_condition_of_le (rational_weight_term x ⟨k, rfl⟩) (by omega)
    · show rational_weight_condition_1 _ (ev (B.term lo hi i I x (.inr (some (2, k)))))
      rw [eval_term_neg_low]
      have := rational_weight_sub rational_weight_zero (hE k)
      rwa [zero_sub] at this

private lemma term_support_projector (x : X) (s : AnalyticParametrization J z) : LieSupportProjector i (i + 1) (B.term lo hi i I x s) := by
  rcases s with j | _ | d
  · exact (LieSupportProjector.power_series_condition_map _).mul (mono_mem_lie_window _ le_rfl (Nat.lt_succ_self i))
  · exact (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928
  · exact mono_mem_lie_window _ le_rfl (Nat.lt_succ_self i)

variable [Fintype polar_bilinear_form] {κ : ℕ}

private lemma eval_eq_sum_of_state_products (x : polar_bilinear_form → X) (s : finite_support_data) : ev (B.exists_eventual_affine_exponent lo hi i κ I x s) =
    ∑ st : polar_bilinear_form → AnalyticParametrization J z, algebraic_independent_of_adjoin_eq_top (parametrization_support_condition κ s st) * ∏ b, ev (B.term lo hi i I (x b) (st b)) := by
  rw [FilteredNilpotentGenerators.exists_eventual_affine_exponent, ev, differential_weight_sum]
  refine Finset.sum_congr rfl fun st _ => ?_
  change ev _ = _
  rw [ev_mul_congr, eval_residual_proposition, coeff_prod_linear_apply]

private lemma case_count_eq_card (st : polar_bilinear_form → AnalyticParametrization J z) (c : Fin 3) : faithful_killing_representation st c = #{b | parametrization_case c (st b)} := by
  unfold faithful_killing_representation parametrization_case; convert rfl

private lemma boolean_card_weight_expansion (w : ℕ → Prop) (L : AnalyticParametrization J z → Prop) (g : polar_bilinear_form → AnalyticParametrization J z → ℚ) :
    ∑ st : polar_bilinear_form → AnalyticParametrization J z, algebraic_independent_of_adjoin_eq_top ((∀ b, L (st b)) ∧ w (faithful_killing_representation st 0)) * ∏ b, g b (st b) =
      ∑ S : polar_bilinear_form → Bool, algebraic_independent_of_adjoin_eq_top (w #{b | S b = true}) *
        ∏ b, ∑ s, algebraic_independent_of_adjoin_eq_top (S b = decide (parametrization_case 0 s)) * (algebraic_independent_of_adjoin_eq_top (L s) * g b s) := by
  simp_rw [← sum_pi_prod_eq_prod_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun st _ => ?_
  simp_rw [Finset.prod_mul_distrib, prod_indicator_eq_indicator_forall]
  have e : ∀ S : polar_bilinear_form → Bool, (∀ b, S b = decide (parametrization_case 0 (st b))) ↔ S = fun b => decide (parametrization_case 0 (st b)) :=
    fun S => funext_iff.symm
  simp_rw [indicator_congr (e _), mul_left_comm _ (algebraic_independent_of_adjoin_eq_top (_ = _)), sum_indicator_eq_mul, ← mul_assoc, indicator_mul_indicator, case_count_eq_card]
  simp [and_comm]

private lemma case_count_eq_zero_iff {st : polar_bilinear_form → AnalyticParametrization J z} {c : Fin 3} : faithful_killing_representation st c = 0 ↔ ∀ b, ¬ parametrization_case c (st b) := by
  rw [case_count_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; simp

private lemma negative_error_product_expansion (x : polar_bilinear_form → X) : ev (B.exists_eventual_affine_exponent lo hi i κ I x (some false)) =
    ∑ S : polar_bilinear_form → Bool, algebraic_independent_of_adjoin_eq_top (κ < #{b | S b = true}) *
      ∏ b, cond (S b) (B.neg_mul_error_bound lo (x b)) (algebraic_independent_of_adjoin_eq_top (I (x b)) - B.neg_mul_error_bound lo (x b)) := by
  rw [eval_eq_sum_of_state_products]
  have e : ∀ st : polar_bilinear_form → AnalyticParametrization J z, parametrization_support_condition κ (some false) st ↔ (∀ b, admissible_parametrization (st b)) ∧ κ < faithful_killing_representation st 0 := by
    intro st
    simp only [parametrization_support_condition, Option.elim_some, Bool.cond_false, admissible_parametrization, case_count_eq_zero_iff, forall_and, and_assoc]
  simp_rw [indicator_congr (e _)]
  rw [boolean_card_weight_expansion (κ < ·) admissible_parametrization fun b s => ev (B.term lo hi i I (x b) s)]
  simp_rw [sum_case_indicator_eq_cond]

private lemma sum_boolean_product_expansion (h : B.Spec lo hi acc I) (x : polar_bilinear_form → X) :
    ev (B.exists_eventual_affine_exponent lo hi i κ I x none) + ev (B.exists_eventual_affine_exponent lo hi i κ I x (some true)) =
    ∑ S : polar_bilinear_form → Bool, algebraic_independent_of_adjoin_eq_top (#{b | S b = true} ≤ κ) *
      ∏ b, cond (S b) (B.neg_mul_error_bound lo (x b)) (algebraic_independent_of_adjoin_eq_top (I (x b)) - B.neg_mul_error_bound lo (x b)) := by
  rw [eval_eq_sum_of_state_products, eval_eq_sum_of_state_products, ← Finset.sum_add_distrib]
  have e : ∀ st : polar_bilinear_form → AnalyticParametrization J z, (algebraic_independent_of_adjoin_eq_top (parametrization_support_condition κ none st) : ℚ) + algebraic_independent_of_adjoin_eq_top (parametrization_support_condition κ (some true) st) =
      algebraic_independent_of_adjoin_eq_top ((∀ b, parametrization_condition (st b)) ∧ faithful_killing_representation st 0 ≤ κ) := by
    intro st
    by_cases hc : faithful_killing_representation st 1 ≤ κ
    · rw [indicator_eq_zero_of_not (p := parametrization_support_condition κ (some true) st) fun ha => absurd ha.2.2.2 (not_lt.mpr hc), add_zero]
      exact indicator_congr (by simp [parametrization_support_condition, parametrization_condition, hc, case_count_eq_zero_iff, forall_and, and_assoc])
    · rw [indicator_eq_zero_of_not (p := parametrization_support_condition κ none st) fun ha => hc ha.2.2.2, zero_add]
      exact indicator_congr (by simp [parametrization_support_condition, parametrization_condition, not_le.mp hc, case_count_eq_zero_iff, forall_and, and_assoc])
  simp_rw [← add_mul, e]
  rw [boolean_card_weight_expansion (· ≤ κ) parametrization_condition fun b s => ev (B.term lo hi i I (x b) s)]
  simp_rw [sum_case_indicator_eq_cond_of_spec h]

private lemma exists_eval_eq_universal_indicator (h : B.Spec lo hi acc I) (x : polar_bilinear_form → X) :
    ∑ s, ev (B.exists_eventual_affine_exponent lo hi i κ I x s) = algebraic_independent_of_adjoin_eq_top (∀ b, I (x b)) := by
  rw [sum_option_bool, ← add_assoc, sum_boolean_product_expansion h, negative_error_product_expansion, ← Finset.sum_add_distrib]
  have e : ∀ n : ℕ, (algebraic_independent_of_adjoin_eq_top (n ≤ κ) : ℚ) + algebraic_independent_of_adjoin_eq_top (κ < n) = 1 := fun n => by
    rcases le_or_gt n κ with hn | hn
    · simp [algebraic_independent_of_adjoin_eq_top, hn, hn.not_gt]
    · simp [algebraic_independent_of_adjoin_eq_top, hn, hn.not_ge]
  simp_rw [← add_mul, e, one_mul]
  rw [sum_pi_prod_eq_prod_sum (fun b v => cond v (B.neg_mul_error_bound lo (x b)) (algebraic_independent_of_adjoin_eq_top (I (x b)) - B.neg_mul_error_bound lo (x b)))]
  simp [prod_indicator_eq_indicator_forall]

private lemma indicator_approximation_error_bound (h : B.Spec lo hi acc I) (x : polar_bilinear_form → X) :
    |ev (B.exists_eventual_affine_exponent lo hi i κ I x (some false))| ≤ 2 ^ (2 * card polar_bilinear_form) / 2 ^ (acc * κ) := by
  set g : polar_bilinear_form → finite_support_data → ℚ := fun b t => t.elim (algebraic_independent_of_adjoin_eq_top (I (x b)) - B.neg_mul_error_bound lo (x b)) fun c => cond c 0 (B.neg_mul_error_bound lo (x b))
  have hs : ∀ b, ∑ t, g b t = algebraic_independent_of_adjoin_eq_top (I (x b)) := fun b => by simp [g]
  have e := sum_product_boolean_expansion (fun S : polar_bilinear_form → Bool => (algebraic_independent_of_adjoin_eq_top (κ < #{b | S b = true}) : ℚ)) g
  simp only [hs, decide_eq_true_eq] at e
  rw [negative_error_product_expansion]
  refine (congrArg abs e).symm.le.trans (abs_weighted_state_sum_le g (fun b => ?_) fun b => (h.2 (x b)).2)
  rw [hs]; unfold algebraic_independent_of_adjoin_eq_top; split_ifs <;> simp

private lemma rational_weight_exponent_bound (h : B.Spec lo hi acc I) (x : polar_bilinear_form → X) (s : finite_support_data) {n : ℕ}
    (hn : ∀ st : polar_bilinear_form → AnalyticParametrization J z, parametrization_support_condition κ s st → n ≤ faithful_killing_representation st 1) :
    rational_weight_condition_1 (hi * n - lo * card polar_bilinear_form) (ev (B.exists_eventual_affine_exponent lo hi i κ I x s)) := by
  rw [eval_eq_sum_of_state_products]
  refine rational_weight_sum fun st _ => ?_
  by_cases ha : parametrization_support_condition κ s st
  · rw [indicator_eq_one_of_true ha, one_mul]
    have hk : ∀ b, rational_weight_condition_1 ((if parametrization_case 1 (st b) then (hi : ℤ) else 0) - lo) (ev (B.term lo hi i I (x b) (st b))) := by
      intro b
      split_ifs with hb
      · exact support_condition_of_le (rational_weight_term _ hb) (by omega)
      · rw [zero_sub]; exact term_eval_rational_weight h _ _
    refine support_condition_of_le (rational_weight_prod _ hk) ?_
    have hn' := hn st ha
    rw [case_count_eq_card] at hn'
    rw [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
    have : (hi : ℤ) * n ≤ #{b | parametrization_case 1 (st b)} * hi := by rw [mul_comm]; gcongr
    linarith
  · rw [indicator_eq_zero_of_not ha, zero_mul]; exact rational_weight_zero
end values

theorem nilpotent_generator_interval_bound [Fintype polar_bilinear_form] {B : FilteredNilpotentGenerators X J z} {lo hi acc D i κ : ℕ} {I : X → Prop} (h : B.Spec lo hi acc I)
    {p : MonomialParameters} (h1 : p.e + 2 * card polar_bilinear_form ≤ acc * κ) (h2 : lo * card polar_bilinear_form ≤ p.b) (h3 : p.ζ + lo * card polar_bilinear_form ≤ hi * κ)
    (x : polar_bilinear_form → X) (h4 : ∀ s, isi_100 D (B.exists_eventual_affine_exponent lo hi i κ I x s) ≤ 2 ^ p.m) :
    IndicatorDecomposition D i p (∀ b, I (x b)) (B.exists_eventual_affine_exponent lo hi i κ I x) := by
  have h2' : (lo : ℤ) * card polar_bilinear_form ≤ p.b := by exact_mod_cast h2
  have h_loc_24669 : (p.ζ : ℤ) + lo * card polar_bilinear_form ≤ hi * κ := by exact_mod_cast h3
  refine ⟨fun s => LieSupportProjector.pol_100 fun st _ => (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928.mul (LieSupportProjector.witt_filtration_finset_prod fun b _ => term_support_projector _ _),
    by rw [exists_eval_eq_universal_indicator h x]; rfl, (indicator_approximation_error_bound h x).trans ?_,
    support_condition_of_le (rational_weight_exponent_bound h x _ fun _ _ => Nat.zero_le _) (by push_cast; linarith),
    support_condition_of_le (rational_weight_exponent_bound h x _ fun st hst => hst.2.2.2.le) (by linarith), h4⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ one_le_two (by omega)

end
end Ari_102.PolynomialEliminationData

module

public import P.EtaleSolutionProductRatio_M76094

@[expose] public section

namespace Ari_102.PolynomialEliminationData.IndexedFunctionCompatibility
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aeval_zero_of_universal_vanishing

def intertwining_operator_comparison (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | κ + 1 => 2 ^ κ * a + 1

def PolynomialListBounds (a κ n : ℕ) : Prop := intertwining_operator_comparison a κ ≤ n ∧ n < intertwining_operator_comparison a (κ + 1)

variable {a j k n κ w : ℕ}

lemma PolynomialListBounds.le (h : PolynomialListBounds a κ n) : n ≤ 2 ^ κ * a := Nat.le_of_lt_succ h.2

lemma exists_dyadic_index (h : n ≤ 2 ^ j * a) : ∃ κ : Fin (j + 1), PolynomialListBounds a κ n := by
  have ex : ∃ κ, n < intertwining_operator_comparison a (κ + 1) := ⟨j, Nat.lt_succ_of_le h⟩
  refine ⟨⟨Nat.find ex, Nat.lt_succ_of_le (Nat.find_min' ex (Nat.lt_succ_of_le h))⟩, ?_, Nat.find_spec ex⟩
  show intertwining_operator_comparison a (Nat.find ex) ≤ n
  rcases e : Nat.find ex with _ | κ
  · exact Nat.zero_le _
  · exact not_lt.1 (Nat.find_min ex (by omega))

lemma field_bound_le_log_discriminant (hκ : κ ≤ j + 1) (ha : a ≤ 2 ^ k) : intertwining_operator_comparison a κ < 2 ^ (j + k + 1 + 1) := by
  rcases κ with _ | κ
  · exact Nat.two_pow_pos _
  · have h1 : 2 ^ κ * a ≤ 2 ^ j * 2 ^ k := Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (by omega)) ha
    have h2 : 0 < 2 ^ j * 2 ^ k := by positivity
    show 2 ^ κ * a + 1 < _
    rw [pow_succ, pow_succ, pow_add]; omega

section
variable {G Q J ι : Type} [Fintype G] [Fintype Q] [Fintype J]

lemma weight_equals_sum_over_fibers (S : G × Q × J → F) : wt S = ∑ p : G × Q, wt fun i => S (p.1, p.2, i) := by
  simp only [wt, card_filter, Fintype.sum_prod_type]

lemma abs_weighted_coefficient_le {N : ℕ} (a0 : 0 < a) (hN : card G * card Q ≤ N) (S : G × Q × J → F) (h : wt S ≤ a * N) :
    2 ^ κ * wt (fun p : G × Q => (algebraic_independent_of_adjoin_eq_top (PolynomialListBounds a κ (wt fun i => S (p.1, p.2, i))) : F)) ≤ 2 * N := by
  rcases κ with _ | κ
  · have : wt (fun p : G × Q => (algebraic_independent_of_adjoin_eq_top (PolynomialListBounds a 0 (wt fun i => S (p.1, p.2, i))) : F)) ≤ card G * card Q :=
      (card_le_univ _).trans (by simp)
    omega
  have key : wt (fun p : G × Q => (algebraic_independent_of_adjoin_eq_top (PolynomialListBounds a (κ + 1) (wt fun i => S (p.1, p.2, i))) : F)) * (2 ^ κ * a) ≤ wt S := by
    rw [weight_equals_sum_over_fibers S, wt, card_filter, sum_mul]
    refine sum_le_sum fun p _ => ?_
    split_ifs with c
    · rw [one_mul]; exact Nat.le_of_succ_le (indicator_eq_one_iff_2.1 c).1
    · simp
  refine Nat.le_of_mul_le_mul_left ?_ a0
  rw [pow_succ]; nlinarith

lemma configuration_weight_complexity_bound {act : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ i, depends_on_one_coordinate (act · i)) (ho : depends_on_one_coordinate o)
    (blo_104 : card J < 2 ^ (w + 1)) (hn : n < 2 ^ (w + 1)) :
    joint_weight_filtration (20 * (card J + 1) * (w + 1)) fun x => algebraic_independent_of_adjoin_eq_top (o x = algebraic_independent_of_adjoin_eq_top (wt (act x) < n)) := by
  have v : ∀ t, depends_on_one_coordinate fun x : ι ⊕ Fin (card J + 1) × Fin (w + 1) → F => x (.inr t) := fun t => depends_on_one_coordinate.exists_complex_lattice_realization _
  have hc : ∀ (p : J → Prop) t, integral_field_realization_norm_of_coords (valuation_nat_cast_eq_one_of_ne_zero (w + 1) (matrix_reduction_of_auxiliary_bounds p t)) = matrix_reduction_of_auxiliary_bounds p t := fun p t =>
    decode_encode_of_lt_two_pow ((card_le_univ _).trans_lt blo_104)
  have hw : ∀ x, wt (act x) = matrix_reduction_of_auxiliary_bounds (act x · = 1) (card J) := fun x => by rw [reduction_eq_filter_card, wt]; congr
  refine growth_le_of_power_bound (joint_weight_of_graph (joint_weight_filtration_and (joint_weight_of_coordinate_dependence (fun j => (ha j).exists_polynomial_lift_with_support Sum.inl) fun t k => v (t, k))
    (PolynomialEliminationData.h_arg_4220.carry_predicate_weight_bound (w + 1) (fun k => v (.last _, k)) (fun k => depends_on_one_coordinate.const (valuation_nat_cast_eq_one_of_ne_zero (w + 1) n k))
      (depends_on_one_coordinate.const 0) (ho.exists_polynomial_lift_with_support Sum.inl))) (fun x p => valuation_nat_cast_eq_one_of_ne_zero (w + 1) (matrix_reduction_of_auxiliary_bounds (act x · = 1) p.1) p.2) fun x b => ?_)
    (by simp; nlinarith [Nat.zero_le (card J * w)])
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, decode_encode_of_lt_two_pow hn, eq_indicator_iff_1, hw]
  refine ⟨fun h => ⟨funext fun p => congrFun (binary_encoding_injective ((h.1 p.1).trans (hc _ _).symm)) p.2, ?_⟩, ?_⟩
  · have := h.2
    rwa [h.1 (.last _)] at this
  · rintro ⟨rfl, h⟩
    refine ⟨fun t => hc (act x · = 1) t, ?_⟩
    exact h.trans (by rw [← hc (act x · = 1) (card J)]; rfl)

lemma indicator_equality_filtration_bound {act : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ i, depends_on_one_coordinate (act · i)) (ho : depends_on_one_coordinate o)
    (blo_104 : card J ≤ 2 ^ j * a) (hk : a ≤ 2 ^ k) (hκ : κ ≤ j) :
    joint_weight_filtration (50 * (card J + 1) * (j + k + 2)) fun x => algebraic_independent_of_adjoin_eq_top (o x = algebraic_independent_of_adjoin_eq_top (PolynomialListBounds a κ (wt (act x)))) := by
  have v : ∀ t, depends_on_one_coordinate fun x : ι ⊕ Bool → F => x (.inr t) := fun t => depends_on_one_coordinate.exists_complex_lattice_realization _
  have hJ' : card J < 2 ^ (j + k + 1 + 1) :=
    lt_trans (Nat.lt_succ_of_le blo_104) (field_bound_le_log_discriminant (κ := j + 1) le_rfl hk)
  refine growth_le_of_power_bound (joint_weight_of_graph (joint_weight_filtration_and (joint_weight_filtration_and
    (configuration_weight_complexity_bound (fun i => (ha i).exists_polynomial_lift_with_support Sum.inl) (v false) hJ' (field_bound_le_log_discriminant (κ := κ) (by omega) hk))
    (configuration_weight_complexity_bound (fun i => (ha i).exists_polynomial_lift_with_support Sum.inl) (v true) hJ' (field_bound_le_log_discriminant (κ := κ + 1) (by omega) hk)))
    (joint_weight_filtration_ternary (ho.exists_polynomial_lift_with_support Sum.inl) (v false) (v true) fun o p q => o = 1 ↔ p ≠ 1 ∧ q = 1))
    (fun x b => algebraic_independent_of_adjoin_eq_top (wt (act x) < intertwining_operator_comparison a (cond b (κ + 1) κ))) fun x b => ?_)
    (by simp; nlinarith [Nat.zero_le (card J * (j + k))])
  simp only [Sum.elim_inl, Sum.elim_inr, funext_iff, Bool.forall_bool, cond]
  refine and_congr_right fun h => ?_
  rw [h.1, h.2, eq_indicator_iff_1, ne_eq, indicator_eq_one_iff_2, indicator_eq_one_iff_2, not_lt, PolynomialListBounds]

end

end
end Ari_102.PolynomialEliminationData.IndexedFunctionCompatibility

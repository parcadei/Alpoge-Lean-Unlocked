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

lemma PolynomialListBounds.le (h : PolynomialListBounds a κ n) : n ≤ 2 ^ κ * a := by
  exact Nat.lt_succ_iff.mp h.2

lemma exists_dyadic_index (h : n ≤ 2 ^ j * a) : ∃ κ : Fin (j + 1), PolynomialListBounds a κ n := by
  have hex : ∃ κ, n < intertwining_operator_comparison a (κ + 1) := ⟨j, Nat.lt_succ_of_le h⟩
  refine ⟨⟨Nat.find hex, Nat.lt_succ_of_le (Nat.find_min' hex (Nat.lt_succ_of_le h))⟩, ?_, Nat.find_spec hex⟩
  show intertwining_operator_comparison a (Nat.find hex) ≤ n
  rcases hκ : Nat.find hex with _ | m
  · exact Nat.zero_le _
  · exact Nat.le_of_not_lt (Nat.find_min hex (show m < Nat.find hex by omega))

lemma field_bound_le_log_discriminant (hκ : κ ≤ j + 1) (ha : a ≤ 2 ^ k) : intertwining_operator_comparison a κ < 2 ^ (j + k + 1 + 1) := by
  cases κ with
  | zero => show 0 < _; positivity
  | succ m =>
    have h1 : 2 ^ m * a ≤ 2 ^ (j + k) := by
      rw [pow_add]; exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega)) ha
    have h2 : 2 ^ (j + k + 1 + 1) = 4 * 2 ^ (j + k) := by ring
    have h3 : 0 < 2 ^ (j + k) := by positivity
    simp only [intertwining_operator_comparison]; omega

section
variable {G Q J ι : Type} [Fintype G] [Fintype Q] [Fintype J]

lemma weight_equals_sum_over_fibers (S : G × Q × J → F) : wt S = ∑ p : G × Q, wt fun i => S (p.1, p.2, i) := by
  simp only [wt, Finset.card_filter, Fintype.sum_prod_type]

lemma abs_weighted_coefficient_le {N : ℕ} (a0 : 0 < a) (hN : card G * card Q ≤ N) (S : G × Q × J → F) (h : wt S ≤ a * N) :
    2 ^ κ * wt (fun p : G × Q => (algebraic_independent_of_adjoin_eq_top (PolynomialListBounds a κ (wt fun i => S (p.1, p.2, i))) : F)) ≤ 2 * N := by
  have hw : ∀ P : G × Q → Prop, wt (fun p : G × Q => (algebraic_independent_of_adjoin_eq_top (P p) : F)) = #{p | P p} := by
    intro P; simp only [wt, indicator_eq_one_iff_2]
  rw [hw]
  cases κ with
  | zero =>
    have h1 := Finset.card_le_univ ({p | PolynomialListBounds a 0 (wt fun i => S (p.1, p.2, i))} : Finset (G × Q))
    rw [Fintype.card_prod] at h1
    simp only [pow_zero, one_mul]; omega
  | succ m =>
    set T := ({p | PolynomialListBounds a (m + 1) (wt fun i => S (p.1, p.2, i))} : Finset (G × Q))
    have key : #T * (2 ^ m * a) ≤ a * N := calc
      #T * (2 ^ m * a) = ∑ p ∈ T, 2 ^ m * a := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ p ∈ T, wt fun i => S (p.1, p.2, i) := Finset.sum_le_sum fun p hp => by
            have := (Finset.mem_filter.mp hp).2.1; simp only [intertwining_operator_comparison] at this; omega
      _ ≤ wt S := by
        rw [weight_equals_sum_over_fibers S]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
      _ ≤ a * N := h
    have h2 : #T * 2 ^ m ≤ N := by
      have : a * (#T * 2 ^ m) ≤ a * N := by rw [show a * (#T * 2 ^ m) = #T * (2 ^ m * a) by ring]; exact key
      exact Nat.le_of_mul_le_mul_left this a0
    calc 2 ^ (m + 1) * #T = 2 * (#T * 2 ^ m) := by ring
      _ ≤ 2 * N := by omega

lemma configuration_weight_complexity_bound {act : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ i, depends_on_one_coordinate (act · i)) (ho : depends_on_one_coordinate o)
    (blo_104 : card J < 2 ^ (w + 1)) (hn : n < 2 ^ (w + 1)) :
    joint_weight_filtration (20 * (card J + 1) * (w + 1)) fun x => algebraic_independent_of_adjoin_eq_top (o x = algebraic_independent_of_adjoin_eq_top (wt (act x) < n)) := by
  classical
  let B := Fin (card J + 1) × Fin (w + 1)
  have : Nonempty (ι ⊕ B) := ⟨.inr (0, 0)⟩
  have hct : ∀ (x : ι → F) (t : ℕ), matrix_reduction_of_auxiliary_bounds (act x · = 1) t < 2 ^ (w + 1) := fun x t => by
    have : matrix_reduction_of_auxiliary_bounds (act x · = 1) t ≤ card J := by unfold matrix_reduction_of_auxiliary_bounds; exact Finset.card_le_univ _
    omega
  have szp_100 : ∀ x : ι → F, #{j | act x j = 1} < 2 ^ (w + 1) := fun x =>
    (Finset.card_le_univ _).trans_lt blo_104
  have h1 := joint_weight_of_coordinate_dependence (ι := ι ⊕ B) (act := fun y => act fun i => y (.inl i))
    (r := fun y t k => y (.inr (t, k)))
    (fun j => by obtain ⟨i, φ, e⟩ := ha j; exact ⟨.inl i, φ, fun y => e _⟩)
    (fun t k => ⟨.inr (t, k), id, fun _ => rfl⟩)
  have h2 := h_arg_4220.carry_predicate_weight_bound (w + 1) (ι := ι ⊕ B) (a := fun y k => y (.inr (Fin.last _, k)))
    (b := fun _ => valuation_nat_cast_eq_one_of_ne_zero (w + 1) n) (ci := fun _ => 0) (co := fun y => o fun i => y (.inl i))
    (fun k => ⟨.inr (Fin.last _, k), id, fun _ => rfl⟩)
    (fun k => ⟨.inr (0, 0), fun _ => valuation_nat_cast_eq_one_of_ne_zero (w + 1) n k, fun _ => rfl⟩)
    ⟨.inr (0, 0), fun _ => 0, fun _ => rfl⟩
    (by obtain ⟨i, φ, e⟩ := ho; exact ⟨.inl i, φ, fun y => e _⟩)
  refine growth_le_of_power_bound (joint_weight_of_graph (joint_weight_filtration_and h1 h2) (fun x p => valuation_nat_cast_eq_one_of_ne_zero (w + 1) (matrix_reduction_of_auxiliary_bounds (act x · = 1) p.1) p.2) fun x b => ?_) ?_
  · have h_loc_21909 : ∀ t : ℕ, integral_field_realization_norm_of_coords (valuation_nat_cast_eq_one_of_ne_zero (w + 1) (matrix_reduction_of_auxiliary_bounds (act x · = 1) t)) = matrix_reduction_of_auxiliary_bounds (act x · = 1) t :=
      fun t => decode_encode_of_lt_two_pow (hct x t)
    simp only [Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨hb, ho'⟩
      have hb' : b = fun p => valuation_nat_cast_eq_one_of_ne_zero (w + 1) (matrix_reduction_of_auxiliary_bounds (act x · = 1) p.1) p.2 := by
        funext ⟨t, k⟩
        exact congrFun (tuple_eq_of_code (hb t)) k
      refine ⟨hb', ?_⟩
      subst hb'
      rw [eq_indicator_iff_1, ho']
      simp [reduction_eq_filter_card, decode_encode_of_lt_two_pow hn, wt]
      convert Iff.rfl using 2
      rw [decode_encode_of_lt_two_pow]
      · congr
      · exact (Finset.card_le_univ _).trans_lt blo_104
    · rintro ⟨rfl, hq⟩
      refine ⟨fun t => h_loc_21909 t, ?_⟩
      rw [eq_indicator_iff_1] at hq
      rw [hq]; simp [reduction_eq_filter_card, decode_encode_of_lt_two_pow hn, wt]
      convert Iff.rfl using 2
      rw [decode_encode_of_lt_two_pow]
      · congr
      · exact (Finset.card_le_univ _).trans_lt blo_104
  · simp only [B, Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (card J), Nat.zero_le w]

lemma indicator_equality_filtration_bound {act : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ i, depends_on_one_coordinate (act · i)) (ho : depends_on_one_coordinate o)
    (blo_104 : card J ≤ 2 ^ j * a) (hk : a ≤ 2 ^ k) (hκ : κ ≤ j) :
    joint_weight_filtration (50 * (card J + 1) * (j + k + 2)) fun x => algebraic_independent_of_adjoin_eq_top (o x = algebraic_independent_of_adjoin_eq_top (PolynomialListBounds a κ (wt (act x)))) := by
  classical
  have : Nonempty (ι ⊕ Bool) := ⟨.inr false⟩
  have hJ' : card J < 2 ^ (j + k + 1 + 1) := by
    have : 2 ^ j * a ≤ 2 ^ (j + k) := by rw [pow_add]; exact Nat.mul_le_mul_left _ hk
    have h2 : 2 ^ (j + k + 1 + 1) = 4 * 2 ^ (j + k) := by ring
    have h3 : 0 < 2 ^ (j + k) := by positivity
    omega
  have ha' : ∀ i, depends_on_one_coordinate fun y : ι ⊕ Bool → F => act (fun l => y (.inl l)) i := fun i => by
    obtain ⟨l, φ, e⟩ := ha i; exact ⟨.inl l, φ, fun y => e _⟩
  have h1 := configuration_weight_complexity_bound (o := fun y => y (.inr false)) (n := intertwining_operator_comparison a κ) ha' ⟨.inr false, id, fun _ => rfl⟩ hJ'
    (field_bound_le_log_discriminant (by omega) hk)
  have h2 := configuration_weight_complexity_bound (o := fun y => y (.inr true)) (n := intertwining_operator_comparison a (κ + 1)) ha' ⟨.inr true, id, fun _ => rfl⟩ hJ'
    (field_bound_le_log_discriminant (by omega) hk)
  have h3 := joint_weight_filtration_ternary (f := fun y : ι ⊕ Bool → F => o fun i => y (.inl i)) (g := fun y => y (.inr false))
    (k := fun y => y (.inr true)) (by obtain ⟨l, φ, e⟩ := ho; exact ⟨.inl l, φ, fun y => e _⟩)
    ⟨.inr false, id, fun _ => rfl⟩ ⟨.inr true, id, fun _ => rfl⟩ (fun o p q => (o = 1 ↔ p ≠ 1 ∧ q = 1))
  refine growth_le_of_power_bound (joint_weight_of_graph (joint_weight_filtration_and (joint_weight_filtration_and h1 h2) h3)
    (fun x b => if b then algebraic_independent_of_adjoin_eq_top (wt (act x) < intertwining_operator_comparison a (κ + 1)) else algebraic_independent_of_adjoin_eq_top (wt (act x) < intertwining_operator_comparison a κ)) fun x b => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨⟨hf, ht⟩, hc⟩
      refine ⟨funext fun b' => ?_, ?_⟩
      · cases b' <;> simp [hf, ht]
      · rw [eq_indicator_iff_1, hc, hf, ht]
        simp only [ne_eq, indicator_eq_one_iff_2, PolynomialListBounds, not_lt]
    · rintro ⟨rfl, hq⟩
      rw [eq_indicator_iff_1] at hq
      simp only [Bool.false_eq_true, ↓reduceIte, true_and, hq, ne_eq, indicator_eq_one_iff_2, PolynomialListBounds, not_lt]
  · simp only [Fintype.card_bool]
    nlinarith [Nat.zero_le (card J), Nat.zero_le (j + k)]

end

end
end Ari_102.PolynomialEliminationData.IndexedFunctionCompatibility

module

public import P.PowerSeriesMapOfDerivations_M42852

@[expose] public section

namespace Ari_102.PolynomialEliminationData.Place_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aeval_zero_of_universal_vanishing

variable {J : Type} [Fintype J] {b : ℕ}

def arithmetic_action_joint_weight_bound (c : ℕ) : Prop := ∀ (J coordinate_bilinear_form Kv : Type) [Fintype J] [Fintype coordinate_bilinear_form] [Fintype Kv] (q : ℕ), 0 < q →
  ∃ μ : (Bool × J × Option coordinate_bilinear_form → F) → J → Option J,
    (∀ k a b s, μ k a = some s → μ k b = some s → a = b) ∧
    (∀ k a s, μ k a = some s → k (false, a, none) = 1 ∧ k (true, s, none) = 1 ∧
      ∀ t, k (false, a, some t) = k (true, s, some t)) ∧
    (∀ k (γ : coordinate_bilinear_form → F), q * #{a | k (false, a, none) = 1 ∧ (∀ t, k (false, a, some t) = γ t) ∧ μ k a = none} ≤ card J ∨
      q * #{s | k (true, s, none) = 1 ∧ (∀ t, k (true, s, some t) = γ t) ∧ ∀ a, μ k a ≠ some s} ≤ card J) ∧
    joint_weight_filtration (c * q ^ 2 * card J * (card coordinate_bilinear_form + card Kv + 1)) fun x : Bool × J × Option coordinate_bilinear_form ⊕ J ⊕ Bool × J × Kv → F =>
      algebraic_independent_of_adjoin_eq_top ((∀ a, x (.inr (.inl a)) = algebraic_independent_of_adjoin_eq_top (μ (fun p => x (.inl p)) a ≠ none)) ∧
        ∀ s v, x (.inr (.inr (true, s, v))) = exists_full_root_presentation (fun _ => 1) (μ fun p => x (.inl p))
          (fun a => x (.inr (.inr (false, a, v)))) (some s))

def arithmeticAction_1 (γ : Fin b → F) (t : Option (Fin b)) : F := t.elim 1 γ

lemma eq_arithmetic_action_iff {r : Option (Fin b) → F} {γ : Fin b → F} : r = arithmeticAction_1 γ ↔ r none = 1 ∧ ∀ t, r (some t) = γ t := by
  simp [funext_iff, Option.forall, arithmeticAction_1]

def common_zero_iff_of_span_eq (p : J → Prop) : ℕ := #{a | p a}
lemma card_filter_eq_count (p : J → Prop) [DecidablePred p] : #{a | p a} = common_zero_iff_of_span_eq p := by unfold common_zero_iff_of_span_eq; congr

lemma unmatched_fiber_card_le {R : Type} (c k : J → R) (μ : J → Option J) (hμ : ∀ a s, μ a = some s → c a = k s) (r : R) :
    common_zero_iff_of_span_eq (fun a => c a = r ∧ μ a = none) + common_zero_iff_of_span_eq (k · = r) ≤ common_zero_iff_of_span_eq (c · = r) + common_zero_iff_of_span_eq fun s => k s = r ∧ ∀ a, μ a ≠ some s := by
  have h1 := card_filter_add_card_filter_not (s := ({a | c a = r} : Finset J)) fun a => μ a = none
  have h2 := card_filter_add_card_filter_not (s := ({s | k s = r} : Finset J)) fun s => ∀ a, μ a ≠ some s
  have h3 : #{s | k s = r ∧ ¬ ∀ a, μ a ≠ some s} ≤ #{a | c a = r ∧ ¬ μ a = none} := by
    refine card_le_card_of_surjOn (fun a => (μ a).getD a) fun s hs => ?_
    obtain ⟨e, n⟩ := (mem_filter.1 hs).2
    obtain ⟨a, ha⟩ := not_forall.1 n
    have ha := not_not.1 ha
    exact ⟨a, by simp [hμ a s ha, e, ha], by simp [ha]⟩
  simp only [filter_filter, card_filter_eq_count] at h1 h2 h3
  omega

lemma weighted_card_le_of_fiber_bound {B q m : ℕ} (S : J → Prop) (key : J → Fin b → F) (h1 : ∀ a, S a → integral_field_realization_norm_of_coords (key a) < B)
    (h2 : ∀ γ, integral_field_realization_norm_of_coords γ < B → q * common_zero_iff_of_span_eq (fun a => S a ∧ key a = γ) ≤ m) : q * common_zero_iff_of_span_eq S ≤ B * m := by
  rw [common_zero_iff_of_span_eq, card_eq_sum_card_fiberwise (f := key) (t := {γ | integral_field_realization_norm_of_coords γ < B}) fun a ha => by
    simpa using h1 a (by simpa using ha), mul_sum]
  simp only [filter_filter, card_filter_eq_count]
  refine (sum_le_card_nsmul _ _ m fun γ hγ => h2 γ (mem_filter.1 hγ).2).trans (Nat.mul_le_mul_right _ ?_)
  exact (card_le_card_of_injOn integral_field_realization_norm_of_coords (fun γ hγ => by simpa using hγ) binary_encoding_injective.injOn).trans (card_range B).le

lemma rank_one_comparison_bound_1 {N B q : ℕ} (hq : 0 < q) (hB : 0 < B) (hN : q ≤ N) : ∃ a ≤ N, N ≤ 2 ^ (Nat.log 2 q + 1) * a ∧
    q * a ≤ 3 * (B * N) ∧ ∀ n ≤ N, q * n ≤ B * (2 * N) → n ≤ a := by
  have h1 := Nat.lt_pow_succ_log_self one_lt_two q
  have h2 := Nat.div_mul_le_self (B * (2 * N)) q
  have h3 := Nat.lt_mul_div_succ (B * (2 * N)) hq
  have h4 := Nat.le_mul_of_pos_left N hB
  refine ⟨min N (B * (2 * N) / q + 1), min_le_left .., ?_, ?_, fun n h h' => le_min h ?_⟩
  · rcases min_choice N (B * (2 * N) / q + 1) with e | e <;> rw [e]
    · exact Nat.le_mul_of_pos_left _ (by positivity)
    · exact le_trans (by nlinarith) (h3.le.trans (Nat.mul_le_mul_right _ h1.le))
  · nlinarith [Nat.mul_le_mul_left q (min_le_right N (B * (2 * N) / q + 1))]
  · exact ((Nat.le_div_iff_mul_le hq).2 (by rwa [mul_comm])).trans (Nat.le_succ _)

structure TranslatedFrame {J' : Type} (k c : J → Option (Fin b) → F) (φ : J → Option (J ⊕ J')) : Prop where
  inj : admissible_partial_map φ
  total : ∀ a, c a none = 1 → φ a ≠ none
  key : ∀ a s, φ a = some (.inl s) → c a = k s ∧ c a none = 1

def translated_frame_condition (B q : ℕ) (k c : J → Option (Fin b) → F) : Prop := (∀ a, c a none = 1 → integral_field_realization_norm_of_coords (fun t => c a (some t)) < B) ∧
  ∀ γ, integral_field_realization_norm_of_coords γ < B → q * common_zero_iff_of_span_eq (c · = arithmeticAction_1 γ) ≤ q * common_zero_iff_of_span_eq (k · = arithmeticAction_1 γ) + card J

def plane_label_condition {J' : Type} (Kv : Type) (s : ℕ) (Num_100 : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop)
    (φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')) : Prop :=
  joint_weight_filtration s fun x : (J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b) → F =>
    algebraic_independent_of_adjoin_eq_top (Num_100 (fun a t => x (.inr (a, t))) (fun a t => x (.inl (.inl a, .inl t))) ∧ ∀ p r, x (.inl (.inr p, r)) =
      aeval_preserves_congruence (φ (fun a t => x (.inr (a, t))) fun a t => x (.inl (.inl a, .inl t))) (fun a => x (.inl (.inl a, r))) p)

def port_permutation_bound {J' : Type} (μ : J → Option J) (l : J → F) (ν : J → J') (a : J) : Option (J ⊕ J') :=
  (μ a).elim (if l a = 1 then some (.inr (ν a)) else none) fun s => some (.inl s)

section
variable {J' : Type} {μ : J → Option J} {l : J → F} {ν : J → J'} {a : J}
lemma lookup_inl_iff {s : J} : port_permutation_bound μ l ν a = some (.inl s) ↔ μ a = some s := by
  unfold port_permutation_bound
  cases μ a <;> simp
lemma label_eq_some_inr_iff (h : l a = 1 → μ a = none) {j : J'} : port_permutation_bound μ l ν a = some (.inr j) ↔ l a = 1 ∧ ν a = j := by
  unfold port_permutation_bound
  cases e : μ a <;> simp_all
lemma pushforward_inl (v : J → F) (s : J) : aeval_preserves_congruence (port_permutation_bound μ l ν) v (.inl s) = aeval_preserves_congruence μ v s := congruence_eval_eq_of_lookup fun _ => lookup_inl_iff
lemma pushforward_inr (h : ∀ a, l a = 1 → μ a = none) (v : J → F) (j : J') :
    aeval_preserves_congruence (port_permutation_bound μ l ν) v (.inr j) = ∑ a, algebraic_independent_of_adjoin_eq_top (l a = 1 ∧ ν a = j) * v a := by
  simp only [fiber_sum_eq_sum_indicator, label_eq_some_inr_iff (h _)]
end

theorem exp_bound_of_based_comparison {c₁ : ℕ} (hM : arithmetic_action_joint_weight_bound c₁) : ∃ c, ∀ (J Kv : Type) [Fintype J] [Fintype Kv] (b B q T w : ℕ), 0 < q →
    0 < B → q ≤ card J → card J ≤ 2 ^ T → card Kv + b + T + 1 ≤ w →
    ∃ (J' : Type) (_ : Fintype J') (Num_100 : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop)
      (φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')),
      q * card J' ≤ c * (Nat.log 2 q + 1) * B * card J ∧ card J' ≤ c * q * card J ∧
      (∀ k c, translated_frame_condition B q k c → Num_100 k c) ∧ (∀ k c, Num_100 k c → TranslatedFrame k c (φ k c)) ∧
      plane_label_condition Kv (c * q ^ 2 * card J * w) Num_100 φ := by
  obtain ⟨c₂, hC⟩ := estimate_of_single_depth_weight
  refine ⟨2 * c₁ + 20 * c₂ + 4, fun J Kv _ _ b B q T w hq hB h_le_6852 blo_104 hw => ?_⟩
  obtain ⟨μ, μ1, μ2, h_loc_14053, h_arg_5560⟩ := hM J (Fin b) (Option (Fin b) ⊕ Kv) q hq
  obtain ⟨a, a1, a2, a3, le_one_sub_inv_mul⟩ := rank_one_comparison_bound_1 hq hB h_le_6852
  obtain ⟨J', _, ν, denominator_ne_zero_and_spec, h_loc_23940, h_le_8749⟩ := hC J (Option (Fin b) ⊕ Kv) _ a T a2 (a1.trans blo_104)
  have hl : Nat.log 2 q < q := Nat.log_lt_self 2 hq.ne'
  let μ' := fun (k c : J → Option (Fin b) → F) => μ fun p => cond p.1 (k p.2.1 p.2.2) (c p.2.1 p.2.2)
  let l := fun (k c : J → Option (Fin b) → F) (a : J) => (algebraic_independent_of_adjoin_eq_top (c a none = 1 ∧ μ' k c a = none) : F)
  have hlo_102 : ∀ k c a s, μ' k c a = some s → c a = k s ∧ c a none = 1 := fun k c a s e =>
    have := μ2 _ _ _ e
    ⟨funext fun t => t.rec (this.1.trans this.2.1.symm) this.2.2, this.1⟩
  have level_ne_one : ∀ k c a, l k c a = 1 → μ' k c a = none := fun k c a e => (indicator_eq_one_iff_2.1 e).2
  refine ⟨J', inferInstance, fun k c => wt (l k c) ≤ a, fun k c => port_permutation_bound (μ' k c) (l k c) (ν (l k c)), ?_, ?_,
    fun k c ⟨h1, h2⟩ => ?_, fun k c h => ⟨?_, fun a e => ?_, fun a s e => hlo_102 _ _ _ _ (lookup_inl_iff.1 e)⟩, ?_⟩
  · calc q * card J' ≤ q * (c₂ * (Nat.log 2 q + 1 + 1) * a) := by gcongr
      _ = c₂ * (Nat.log 2 q + 1 + 1) * (q * a) := by ring
      _ ≤ c₂ * (2 * (Nat.log 2 q + 1)) * (3 * (B * card J)) := by gcongr; omega
      _ = 6 * c₂ * (Nat.log 2 q + 1) * B * card J := by ring
      _ ≤ _ := by gcongr; omega
  · calc card J' ≤ c₂ * (2 * q) * card J := denominator_ne_zero_and_spec.trans (by gcongr; omega)
      _ = 2 * c₂ * q * card J := by ring
      _ ≤ _ := by gcongr; omega
  · refine le_one_sub_inv_mul _ (card_le_univ _) ?_
    rw [wt, card_filter_eq_count]
    refine weighted_card_le_of_fiber_bound _ (fun a t => c a (some t)) (fun a e => h1 a (indicator_eq_one_iff_2.1 e).1) fun γ hγ => ?_
    have e1 := Nat.mul_le_mul_left q (unmatched_fiber_card_le c k (μ' k c) (fun a s e => (hlo_102 _ _ _ _ e).1) (arithmeticAction_1 γ))
    have e2 := h2 γ hγ
    have spe_100 := h_loc_14053 (fun p => cond p.1 (k p.2.1 p.2.2) (c p.2.1 p.2.2)) γ
    simp only [card_filter_eq_count, Bool.cond_true, Bool.cond_false, ← and_assoc, ← eq_arithmetic_action_iff] at spe_100
    have finite_prime_condition_of_max_valuation_diff : (fun a => l k c a = 1 ∧ (fun t => c a (some t)) = γ) = fun a => c a = arithmeticAction_1 γ ∧ μ' k c a = none := by
      ext a; simp only [l, indicator_eq_one_iff_2, eq_arithmetic_action_iff, funext_iff (g := γ)]; tauto
    rw [finite_prime_condition_of_max_valuation_diff]
    simp only [μ', mul_add] at e1 ⊢
    omega
  · rintro a a' (s | j) e e'
    · exact μ1 _ _ _ _ (lookup_inl_iff.1 e) (lookup_inl_iff.1 e')
    · obtain ⟨e1, e2⟩ := (label_eq_some_inr_iff (level_ne_one k c a)).1 e
      obtain ⟨spe_100, finite_prime_condition_of_max_valuation_diff⟩ := (label_eq_some_inr_iff (level_ne_one k c a')).1 e'
      exact h_loc_23940 _ h e1 spe_100 (e2.trans finite_prime_condition_of_max_valuation_diff.symm)
  · unfold port_permutation_bound
    cases e' : μ' k c a <;> simp [l, e, e']
  have n1 := h_arg_5560.comp (g := fun (y : ((J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b)) ⊕ Bool × J → F) i =>
    y (i.elim (fun p => .inl (cond p.1 (.inr p.2) (.inl (.inl p.2.1, .inl p.2.2)))) (Sum.elim (fun a => .inr (false, a))
      fun p => .inl (.inl (cond p.1 (.inr (.inl p.2.1)) (.inl p.2.1), p.2.2))))) fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _
  have power_growth_estimate_of_le_pow := h_le_8749.comp (g := fun (y : ((J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b)) ⊕ Bool × J → F) i =>
    y (i.elim (fun a => .inr (true, a)) fun p => .inl (.inl (p.1.map id .inr, p.2)))) fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _
  have polynomial_bound_by_sixth_power := joint_weight_filtration_forall (ι := ((J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b)) ⊕ Bool × J) fun a : J =>
    joint_weight_filtration_ternary (depends_on_one_coordinate.exists_complex_lattice_realization (.inr (true, a))) (depends_on_one_coordinate.exists_complex_lattice_realization (.inl (.inl (.inl a, .inl none)))) (depends_on_one_coordinate.exists_complex_lattice_realization (.inr (false, a)))
      fun u v m => u = algebraic_independent_of_adjoin_eq_top (v = 1 ∧ m ≠ 1)
  refine growth_le_of_power_bound (joint_weight_of_graph (joint_weight_filtration_and n1 (joint_weight_filtration_and polynomial_bound_by_sixth_power power_growth_estimate_of_le_pow)) (fun x i => cond i.1
    (l (fun a t => x (.inr (a, t))) (fun a t => x (.inl (.inl a, .inl t))) i.2)
    (algebraic_independent_of_adjoin_eq_top (μ' (fun a t => x (.inr (a, t))) (fun a t => x (.inl (.inl a, .inl t))) i.2 ≠ none))) fun x u => ?_) ?_
  · have e : (fun p : Bool × J × Option (Fin b) => x (cond p.1 (.inr p.2) (.inl (.inl p.2.1, .inl p.2.2)))) =
        fun p => cond p.1 (x (.inr (p.2.1, p.2.2))) (x (.inl (.inl p.2.1, .inl p.2.2))) :=
      funext fun ⟨s, _⟩ => by cases s <;> rfl
    simp only [Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, Sum.map_inl, Sum.map_inr, id, e,
      Sum.forall (α := J) (β := J'), pushforward_inl, pushforward_inr (level_ne_one _ _)]
    set k := fun a t => x (.inr (a, t))
    set c := fun a t => x (.inl (.inl a, .inl t))
    change ((∀ a, u (false, a) = algebraic_independent_of_adjoin_eq_top (μ' k c a ≠ none)) ∧ ∀ s v, _ = aeval_preserves_congruence (μ' k c) _ s) ∧
      (∀ a, u (true, a) = algebraic_independent_of_adjoin_eq_top (c a none = 1 ∧ _)) ∧ _ ↔ _
    constructor
    · rintro ⟨⟨e1, e2⟩, spe_100, finite_prime_condition_of_max_valuation_diff⟩
      have integral_polynomial_hypothesis_of_aux_conditions : (fun a => u (true, a)) = l k c := funext fun a => by
        rw [spe_100, e1]; simp only [l, ne_eq, indicator_eq_one_iff_2, not_not]
      simp only [congrFun integral_polynomial_hypothesis_of_aux_conditions] at finite_prime_condition_of_max_valuation_diff
      exact ⟨funext fun ⟨s, a⟩ => s.rec (e1 a) (congrFun integral_polynomial_hypothesis_of_aux_conditions a), finite_prime_condition_of_max_valuation_diff.1, e2, finite_prime_condition_of_max_valuation_diff.2⟩
    · rintro ⟨rfl, e1, e2, spe_100⟩
      exact ⟨⟨fun _ => rfl, e2⟩, fun a => by simp only [l, Bool.cond_true, Bool.cond_false, ne_eq, indicator_eq_one_iff_2, not_not],
        e1, spe_100⟩
  · simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    have h1 : 2 ^ (Nat.log 2 q + 1) ≤ 2 * q := by
      rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hq.ne')
    have h2 : Nat.log 2 q ≤ T := (Nat.log_mono_right (h_le_6852.trans blo_104)).trans_eq (Nat.log_pow one_lt_two T)
    have h3 : card J * 1 ≤ card J * (q ^ 2 * w) := Nat.mul_le_mul_left _ (Nat.mul_pos (by positivity) (by omega))
    have h4 : c₁ * q ^ 2 * card J * (b + (b + 1 + card Kv) + 1) ≤ c₁ * q ^ 2 * card J * (2 * w) := by gcongr; omega
    have h5 : c₂ * (Nat.log 2 q + 1 + 1) * (2 ^ (Nat.log 2 q + 1) * a) * (b + 1 + card Kv + T + (Nat.log 2 q + 1) + 1) ≤
        c₂ * (2 * q) * (2 * q * card J) * (3 * w) := by gcongr <;> omega
    nlinarith [Nat.zero_le (c₂ * q ^ 2 * card J * w)]

end
end Ari_102.PolynomialEliminationData.Place_1

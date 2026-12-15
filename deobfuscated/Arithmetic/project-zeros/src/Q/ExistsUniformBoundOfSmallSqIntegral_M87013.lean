module
public import Q.PermutedRelationCompatibility_M01956
public import Mathlib.Algebra.CharP.Two

@[expose] public section

namespace FiniteModularCombinatorics.differential_height_data
open FiniteCombinatorics_1
set_option linter.unusedSectionVars false

abbrev residue_index_2 (u : ℕ) := List (modular_matrix_space u × Fin u)
def exists_uniform_bound_of_small_sq_integral {u} (b : ZMod 2) (p : modular_matrix_space u) : modular_matrix_space (u + 1) := Fin.cons b p
def lift {u} (L : residue_index_2 u) : residue_index_2 (u + 1) := L.map fun l => (exists_uniform_bound_of_small_sq_integral 0 l.1, l.2.succ)
def exists_common_support : ∀ u, residue_index_2 u
  | 0 => []
  | u + 1 => (exists_uniform_bound_of_small_sq_integral 1 0, 0) :: lift (exists_common_support u)
def exists_ordering_permutation : ∀ u, residue_index_2 u
  | 0 => []
  | u + 1 => lift (exists_ordering_permutation u) ++ (exists_uniform_bound_of_small_sq_integral 1 1, 0) :: lift (exists_common_support u)
def residue_index_list : ∀ u, residue_index_2 u
  | 0 => []
  | u + 1 => (exists_uniform_bound_of_small_sq_integral 1 1, 0) :: lift (residue_index_list u)
def val : ∀ {u}, modular_matrix_space u → ℕ
  | 0, _ => 0
  | u + 1, p => (p 0).val * 2 ^ u + val (Fin.tail p)

variable {u : ℕ} {α β : Type} [LinearOrder α] [LinearOrder β] {key : α → β}

private lemma zmod_two_eq_zero_or_one : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide

lemma add_combined_bounds (a b) (p q : modular_matrix_space u) : exists_uniform_bound_of_small_sq_integral a p + exists_uniform_bound_of_small_sq_integral b q = exists_uniform_bound_of_small_sq_integral (a + b) (p + q) := by
  funext i; induction i using Fin.cases <;> simp [exists_uniform_bound_of_small_sq_integral]
lemma binary_cases {P : modular_matrix_space (u + 1) → Prop} (h0 : ∀ p, P (exists_uniform_bound_of_small_sq_integral 0 p)) (h1 : ∀ p, P (exists_uniform_bound_of_small_sq_integral 1 p)) (p) : P p := by
  rw [← Fin.cons_self_tail p]
  rcases zmod_two_eq_zero_or_one (p 0) with h | h <;> rw [h]
  exacts [h0 _, h1 _]
lemma exists_scalar_same_valuation (p : modular_matrix_space u) : val (exists_uniform_bound_of_small_sq_integral 0 p) = val p := by
  simp [val, exists_uniform_bound_of_small_sq_integral]
lemma valuation_le_of_mul_mem (p : modular_matrix_space u) : val (exists_uniform_bound_of_small_sq_integral 1 p) = 2 ^ u + val p := by
  simp [val, exists_uniform_bound_of_small_sq_integral, show (1 : ZMod 2).val = 1 from rfl]
lemma one_add_one_mod_two : (1 + 1 : ZMod 2) = 0 := by
  decide
lemma val_100 (p : modular_matrix_space u) : val (p + 1) + val p + 1 = 2 ^ u := by
  induction u with
  | zero => simp [val]
  | succ u ih =>
    rw [show (1 : modular_matrix_space (u + 1)) = exists_uniform_bound_of_small_sq_integral 1 1 from (Fin.cons_self_tail 1).symm]
    induction p using binary_cases with
    | h0 p => rw [add_combined_bounds, zero_add, exists_scalar_same_valuation, valuation_le_of_mul_mem, pow_succ]; have := ih p; omega
    | h1 p => rw [add_combined_bounds, one_add_one_mod_two, exists_scalar_same_valuation, valuation_le_of_mul_mem, pow_succ]; have := ih p; omega
lemma place_val_zero : val (0 : modular_matrix_space u) = 0 := by
  induction u with
  | zero => rfl
  | succ u ih => rw [show (0 : modular_matrix_space (u + 1)) = exists_uniform_bound_of_small_sq_integral 0 0 from (Fin.cons_self_tail 0).symm, exists_scalar_same_valuation, ih]

noncomputable def exists_uniform_auxiliary_parameters : residue_index_2 u → (modular_matrix_space u → α) → modular_matrix_space u → α
  | [], it => it
  | l :: L, it => exists_uniform_auxiliary_parameters L (ordered_pivot_value l it)
lemma iterate_append (L L' : residue_index_2 u) (it : modular_matrix_space u → α) : exists_uniform_auxiliary_parameters (L ++ L') it = exists_uniform_auxiliary_parameters L' (exists_uniform_auxiliary_parameters L it) := by
  induction L generalizing it with
  | nil => rfl
  | cons l L ih => exact ih _
lemma compatible_append_right (L L' : residue_index_2 u) (it : modular_matrix_space u → α) (h : PermutedRelationCompatibility key (L ++ L') it) :
    PermutedRelationCompatibility key L' (exists_uniform_auxiliary_parameters L it) := by
  induction L generalizing it with
  | nil => exact h
  | cons l L ih => exact ih _ h.2
lemma ordered_pivot_comp (l : modular_matrix_space u × Fin u) (it : modular_matrix_space (u + 1) → α) (b) :
    (fun p => ordered_pivot_value (exists_uniform_bound_of_small_sq_integral 0 l.1, l.2.succ) it (exists_uniform_bound_of_small_sq_integral b p)) = ordered_pivot_value l fun p => it (exists_uniform_bound_of_small_sq_integral b p) := by
  funext p
  simp only [ordered_pivot_value, add_combined_bounds, add_zero, show exists_uniform_bound_of_small_sq_integral b p l.2.succ = p l.2 from Fin.cons_succ _ _ _]
lemma auxiliary_parameters_iteration (L : residue_index_2 u) (it : modular_matrix_space (u + 1) → α) (b p) :
    exists_uniform_auxiliary_parameters (lift L) it (exists_uniform_bound_of_small_sq_integral b p) = exists_uniform_auxiliary_parameters L (fun p => it (exists_uniform_bound_of_small_sq_integral b p)) p := by
  induction L generalizing it with
  | nil => rfl
  | cons l L ih =>
    simp only [lift, List.map_cons, exists_uniform_auxiliary_parameters] at ih ⊢
    rw [ih, ordered_pivot_comp]
lemma permuted_compatibility_comp (L : residue_index_2 u) (it : modular_matrix_space (u + 1) → α) (b) (h : PermutedRelationCompatibility key (lift L) it) :
    PermutedRelationCompatibility key L fun p => it (exists_uniform_bound_of_small_sq_integral b p) := by
  induction L generalizing it with
  | nil => trivial
  | cons l L ih =>
    refine And.intro (fun p hp => ?_) (by rw [← ordered_pivot_comp]; exact ih _ h.2)
    have := h.1 (exists_uniform_bound_of_small_sq_integral b p); simp only [add_combined_bounds, add_zero] at this; exact this hp
lemma valuation_comparison_of_relations (x p : modular_matrix_space u) (it : modular_matrix_space (u + 1) → α) :
    ordered_pivot_value (exists_uniform_bound_of_small_sq_integral 1 x, 0) it (exists_uniform_bound_of_small_sq_integral 0 p) = min (it (exists_uniform_bound_of_small_sq_integral 0 p)) (it (exists_uniform_bound_of_small_sq_integral 1 (p + x))) := by
  have h0 : exists_uniform_bound_of_small_sq_integral 0 p 0 = 0 := Fin.cons_zero _ _
  simp only [ordered_pivot_value]; rw [h0, if_pos rfl, add_combined_bounds, zero_add]
lemma rational_function_derivation_identity (x p : modular_matrix_space u) (it : modular_matrix_space (u + 1) → α) :
    ordered_pivot_value (exists_uniform_bound_of_small_sq_integral 1 x, 0) it (exists_uniform_bound_of_small_sq_integral 1 p) = max (it (exists_uniform_bound_of_small_sq_integral 1 p)) (it (exists_uniform_bound_of_small_sq_integral 0 (p + x))) := by
  have h0 : exists_uniform_bound_of_small_sq_integral 1 p 0 = 1 := Fin.cons_zero _ _
  simp only [ordered_pivot_value]; rw [h0, if_neg (by decide), add_combined_bounds, one_add_one_mod_two]

lemma exists_extension_covering_point (l) (it : modular_matrix_space u → α) (p) : ∃ q, ordered_pivot_value l it p = it q := by
  unfold ordered_pivot_value
  split_ifs
  · rcases min_choice (it p) (it (p + l.1)) with h | h <;> exact ⟨_, h⟩
  · rcases max_choice (it p) (it (p + l.1)) with h | h <;> exact ⟨_, h⟩
lemma exists_eval_eq_reindexed (L : residue_index_2 u) (it : modular_matrix_space u → α) (p) : ∃ q, exists_uniform_auxiliary_parameters L it p = it q := by
  induction L generalizing it with
  | nil => exact ⟨p, rfl⟩
  | cons l L ih =>
    obtain ⟨q, hq⟩ := ih (ordered_pivot_value l it)
    obtain ⟨r, hr⟩ := exists_extension_covering_point l it q
    exact ⟨r, hq.trans hr⟩
lemma exists_reindexed_eq_eval (L : residue_index_2 u) (hL : ∀ l ∈ L, l.1 l.2 = 1) (it : modular_matrix_space u → α) (p) :
    ∃ q, it p = exists_uniform_auxiliary_parameters L it q := by
  induction L generalizing it p with
  | nil => exact ⟨p, rfl⟩
  | cons l L ih =>
    have hl := hL l (by simp)
    have e : p + l.1 + l.1 = p := funext fun i => by simp [add_assoc, CharTwo.add_self_eq_zero]
    obtain ⟨r, hr⟩ : ∃ r, ordered_pivot_value l it r = it p := by
      rcases le_total (it p) (it (p + l.1)) with h' | h' <;> rcases zmod_two_eq_zero_or_one (p l.2) with h | h <;>
        [use p; use p + l.1; use p + l.1; use p] <;> simp +decide [ordered_pivot_value, h, hl, h', e]
    obtain ⟨q, hq⟩ := ih (fun l' h' => hL l' (by simp [h'])) (ordered_pivot_value l it) r
    exact ⟨q, hr.symm.trans hq⟩

def modular_iteration_condition (it : modular_matrix_space u → α) : Prop := ∀ p q, val p ≤ val q → it p ≤ it q
def indexed_three_by_three_matrix (it : modular_matrix_space u → α) : Prop := ∀ t, ∃ a b, (∀ p, t ≤ it p ↔ a ≤ val p ∧ val p < b) ∨
  ∀ p, t ≤ it p ↔ ¬ (a ≤ val p ∧ val p < b)

lemma polynomial_matrix_induction_step {L : residue_index_2 u} (ih : ∀ it : modular_matrix_space u → α, indexed_three_by_three_matrix it → modular_iteration_condition (exists_uniform_auxiliary_parameters L it)) (it : modular_matrix_space (u + 1) → α)
    (h0 : indexed_three_by_three_matrix fun p => it (exists_uniform_bound_of_small_sq_integral 0 p)) (h1 : indexed_three_by_three_matrix fun p => it (exists_uniform_bound_of_small_sq_integral 1 p))
    (h : ∀ t p q, t ≤ it (exists_uniform_bound_of_small_sq_integral 0 p) → t ≤ it (exists_uniform_bound_of_small_sq_integral 1 q)) : modular_iteration_condition (exists_uniform_auxiliary_parameters (lift L) it) := by
  intro P Q hPQ
  induction P using binary_cases <;> induction Q using binary_cases <;>
    simp only [auxiliary_parameters_iteration, exists_scalar_same_valuation, valuation_le_of_mul_mem] at hPQ ⊢ <;> rename_i p q
  · exact ih _ h0 p q hPQ
  · obtain ⟨p', hp⟩ := exists_eval_eq_reindexed L (fun p => it (exists_uniform_bound_of_small_sq_integral 0 p)) p
    obtain ⟨q', hq⟩ := exists_eval_eq_reindexed L (fun p => it (exists_uniform_bound_of_small_sq_integral 1 p)) q
    rw [hp, hq]; exact h _ p' q' le_rfl
  · have := val_100 q; omega
  · exact ih _ h1 p q (by omega)

lemma common_support_preserves_order (u) : ∀ it : modular_matrix_space u → α, indexed_three_by_three_matrix it → modular_iteration_condition (exists_uniform_auxiliary_parameters (exists_common_support u) it) := by
  induction u with
  | zero => intro it _ p q _; rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it hb
    simp only [exists_common_support, exists_uniform_auxiliary_parameters]
    refine polynomial_matrix_induction_step ih _ ?_ ?_ ?_ <;> simp only [valuation_comparison_of_relations, rational_function_derivation_identity, add_zero]
    rotate_right
    · intro t p q hpq
      rcases hb t with ⟨a, b, hS | hS⟩ <;>
        simp only [le_min_iff, le_max_iff, hS, exists_scalar_same_valuation, valuation_le_of_mul_mem] at hpq ⊢ <;>
        have := val_100 p <;> have := val_100 q <;> omega
    all_goals
      intro t
      rcases hb t with ⟨a, b, hS | hS⟩ <;> simp only [le_min_iff, le_max_iff, hS, exists_scalar_same_valuation, valuation_le_of_mul_mem] <;>
        by_cases h1 : 2 ^ u ≤ a <;> by_cases h2 : b ≤ 2 ^ u <;>
        first
        | exact ⟨a, b - 2 ^ u, .inl fun p => by have := val_100 p; omega⟩
        | exact ⟨a, b - 2 ^ u, .inr fun p => by have := val_100 p; omega⟩
        | exact ⟨a - 2 ^ u, b - 2 ^ u, .inl fun p => by have := val_100 p; omega⟩
        | exact ⟨a - 2 ^ u, b - 2 ^ u, .inr fun p => by have := val_100 p; omega⟩
        | exact ⟨a, b, .inl fun p => by have := val_100 p; omega⟩
        | exact ⟨a, b, .inr fun p => by have := val_100 p; omega⟩
        | exact ⟨b - 2 ^ u, a, .inl fun p => by have := val_100 p; omega⟩
        | exact ⟨b - 2 ^ u, a, .inr fun p => by have := val_100 p; omega⟩

lemma modular_iteration_condition.intertwining_operator_comparison {it : modular_matrix_space u → α} (h : modular_iteration_condition it) (t : α) : ∃ a, ∀ p, t ≤ it p ↔ a ≤ val p := by
  classical
  by_cases hex : ∃ n p, val p = n ∧ t ≤ it p
  · refine ⟨Nat.find hex, fun p => ⟨fun hp => Nat.find_min' hex ⟨p, rfl, hp⟩, fun hp => ?_⟩⟩
    obtain ⟨p0, h0, ht⟩ := Nat.find_spec hex
    exact ht.trans (h p0 p (by omega))
  · refine ⟨2 ^ u, fun p => ⟨fun hp => (hex ⟨_, p, rfl, hp⟩).elim, fun hp => ?_⟩⟩
    have := val_100 p; omega

lemma finite_network_orders_keys (u) : ∀ it : modular_matrix_space u → α, modular_iteration_condition (exists_uniform_auxiliary_parameters (exists_ordering_permutation u) it) := by
  induction u with
  | zero => intro it p q _; rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it
    simp only [exists_ordering_permutation, iterate_append, exists_uniform_auxiliary_parameters]
    refine polynomial_matrix_induction_step (common_support_preserves_order u) _ ?_ ?_ ?_ <;> simp only [valuation_comparison_of_relations, rational_function_derivation_identity, auxiliary_parameters_iteration] <;> intro t <;>
      obtain ⟨a, ha⟩ := (ih fun p => it (exists_uniform_bound_of_small_sq_integral 0 p)).intertwining_operator_comparison t <;>
      obtain ⟨b, hb⟩ := (ih fun p => it (exists_uniform_bound_of_small_sq_integral 1 p)).intertwining_operator_comparison t <;>
      simp only [le_min_iff, le_max_iff, ha, hb]
    · exact ⟨a, 2 ^ u - b, .inl fun p => by have := val_100 p; omega⟩
    · exact ⟨2 ^ u - a, b, .inr fun p => by have := val_100 p; omega⟩
    · intro p q hpq
      have := val_100 p; have := val_100 q; omega

lemma equal_of_compatible_keys (hk : Monotone key) (u) : ∀ it : modular_matrix_space u → α, modular_iteration_condition it → PermutedRelationCompatibility key (residue_index_list u) it →
    ∀ p q, key (it p) = key (it q) → it p = it q := by
  induction u with
  | zero => intro it _ _ p q _; rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it hs hp
    simp only [residue_index_list, PermutedRelationCompatibility] at hp
    obtain ⟨h1, hp⟩ := hp
    have hfix : ordered_pivot_value (exists_uniform_bound_of_small_sq_integral 1 1, 0) it = it := by
      funext P
      induction P using binary_cases with
      | h0 p =>
        rw [valuation_comparison_of_relations, min_eq_left (hs _ _ ?_)]; rw [exists_scalar_same_valuation, valuation_le_of_mul_mem]; have := val_100 p; omega
      | h1 p =>
        rw [rational_function_derivation_identity, max_eq_left (hs _ _ ?_)]; rw [exists_scalar_same_valuation, valuation_le_of_mul_mem]; have := val_100 (p + 1); omega
    rw [hfix] at hp
    have hh (b : ZMod 2) := ih (fun p => it (exists_uniform_bound_of_small_sq_integral b p))
      (fun p q h => hs _ _ (by simpa [val, exists_uniform_bound_of_small_sq_integral] using h)) (permuted_compatibility_comp _ _ b hp)
    have cross p q (hk' : key (it (exists_uniform_bound_of_small_sq_integral 0 p)) = key (it (exists_uniform_bound_of_small_sq_integral 1 q))) : it (exists_uniform_bound_of_small_sq_integral 0 p) = it (exists_uniform_bound_of_small_sq_integral 1 q) := by
      have h0 := val_100 (0 : modular_matrix_space u); have := val_100 p
      rw [zero_add, place_val_zero] at h0
      have shifted_commutator_sandwich_eq_zero := hk (hs (exists_uniform_bound_of_small_sq_integral 0 p) (exists_uniform_bound_of_small_sq_integral 0 1) (by rw [exists_scalar_same_valuation, exists_scalar_same_valuation]; omega))
      have mul_106 := hk (hs (exists_uniform_bound_of_small_sq_integral 0 1) (exists_uniform_bound_of_small_sq_integral 1 0) (by rw [exists_scalar_same_valuation, valuation_le_of_mul_mem]; omega))
      have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := hk (hs (exists_uniform_bound_of_small_sq_integral 1 0) (exists_uniform_bound_of_small_sq_integral 1 q) (by rw [valuation_le_of_mul_mem, valuation_le_of_mul_mem, place_val_zero]; omega))
      have finite_intersection_property := h1 (exists_uniform_bound_of_small_sq_integral 0 1)
      rw [add_combined_bounds, zero_add, show (1 + 1 : modular_matrix_space u) = 0 from funext fun _ => one_add_one_mod_two] at finite_intersection_property
      rw [hh 0 p 1 (by order), finite_intersection_property (by order), hh 1 0 q (by order)]
    intro P Q hPQ
    induction P using binary_cases <;> induction Q using binary_cases
    exacts [hh 0 _ _ hPQ, cross _ _ hPQ, (cross _ _ hPQ.symm).symm, hh 1 _ _ hPQ]

private lemma support_values_eq_one (u) : (∀ l ∈ exists_common_support u, l.1 l.2 = 1) ∧ ∀ l ∈ exists_ordering_permutation u, l.1 l.2 = 1 := by
  induction u <;> simp only [exists_common_support, exists_ordering_permutation, lift, List.forall_mem_map, List.forall_mem_cons,
    List.forall_mem_append, exists_uniform_bound_of_small_sq_integral, Fin.cons_succ, Fin.cons_zero] at * <;> simp_all

theorem exists_joint_weight_filtration : FiniteCombinatorics_1.exists_short_permuted_relation_test := by
  have hm : ∀ u, (exists_common_support u).length = u ∧ (residue_index_list u).length = u := fun u => by
    induction u <;> simp_all [exists_common_support, residue_index_list, lift]
  have hs : ∀ u, (exists_ordering_permutation u).length ≤ u ^ 2 := fun u => by
    induction u <;> simp_all [exists_ordering_permutation, lift]; nlinarith
  intro u
  refine ⟨exists_ordering_permutation u ++ residue_index_list u, by simp [hm]; nlinarith [hs u], ?_⟩
  intro α β _ _ key hk it
  constructor
  · intro hp p q hpq
    have hinj := equal_of_compatible_keys hk u _ (finite_network_orders_keys u it) (compatible_append_right _ _ _ hp)
    obtain ⟨p', hp'⟩ := exists_reindexed_eq_eval _ (support_values_eq_one u).2 it p
    obtain ⟨q', hq'⟩ := exists_reindexed_eq_eval _ (support_values_eq_one u).2 it q
    rw [hp', hq'] at hpq ⊢; exact hinj _ _ hpq
  · intro h
    suffices ∀ (L : residue_index_2 u) (it : modular_matrix_space u → α), (∀ p q, key (it p) = key (it q) → it p = it q) →
        PermutedRelationCompatibility key L it from this _ _ h
    intro L
    induction L with
    | nil => intros; trivial
    | cons l L ih =>
      intro it h
      refine And.intro (fun p => h _ _) (ih _ fun p q => ?_)
      obtain ⟨p', hp⟩ := exists_extension_covering_point l it p
      obtain ⟨q', hq⟩ := exists_extension_covering_point l it q
      rw [hp, hq]; exact h _ _

end FiniteModularCombinatorics.differential_height_data

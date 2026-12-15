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
lemma add_combined_bounds (a b) (p q : modular_matrix_space u) : exists_uniform_bound_of_small_sq_integral a p + exists_uniform_bound_of_small_sq_integral b q = exists_uniform_bound_of_small_sq_integral (a + b) (p + q) := by
  ext i; cases i using Fin.cases <;> rfl
lemma binary_cases {P : modular_matrix_space (u + 1) → Prop} (h0 : ∀ p, P (exists_uniform_bound_of_small_sq_integral 0 p)) (h1 : ∀ p, P (exists_uniform_bound_of_small_sq_integral 1 p)) (p) : P p := by
  have : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rw [← Fin.cons_self_tail p]
  rcases this (p 0) with e | e <;> rw [e]; exacts [h0 _, h1 _]
lemma exists_scalar_same_valuation (p : modular_matrix_space u) : val (exists_uniform_bound_of_small_sq_integral 0 p) = val p := by simp [val, exists_uniform_bound_of_small_sq_integral]
lemma valuation_le_of_mul_mem (p : modular_matrix_space u) : val (exists_uniform_bound_of_small_sq_integral 1 p) = 2 ^ u + val p := by simp [val, exists_uniform_bound_of_small_sq_integral, ZMod.val_one]
lemma one_add_one_mod_two : (1 + 1 : ZMod 2) = 0 := by decide
lemma val_100 (p : modular_matrix_space u) : val (p + 1) + val p + 1 = 2 ^ u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    have e : (1 : modular_matrix_space (u + 1)) = exists_uniform_bound_of_small_sq_integral 1 1 := by ext i; cases i using Fin.cases <;> rfl
    induction p using binary_cases <;> simp only [e, add_combined_bounds, one_add_one_mod_two, zero_add, exists_scalar_same_valuation, valuation_le_of_mul_mem, pow_succ] <;>
      grind
lemma place_val_zero : val (0 : modular_matrix_space u) = 0 := by
  induction u with
  | zero => rfl
  | succ u ih => simp only [val, Pi.zero_apply, ZMod.val_zero, zero_mul, zero_add]; exact ih

noncomputable def exists_uniform_auxiliary_parameters : residue_index_2 u → (modular_matrix_space u → α) → modular_matrix_space u → α
  | [], it => it
  | l :: L, it => exists_uniform_auxiliary_parameters L (ordered_pivot_value l it)
lemma iterate_append (L L' : residue_index_2 u) (it : modular_matrix_space u → α) : exists_uniform_auxiliary_parameters (L ++ L') it = exists_uniform_auxiliary_parameters L' (exists_uniform_auxiliary_parameters L it) := by
  induction L generalizing it <;> simp [exists_uniform_auxiliary_parameters, *]
lemma compatible_append_right (L L' : residue_index_2 u) (it : modular_matrix_space u → α) (h : PermutedRelationCompatibility key (L ++ L') it) :
    PermutedRelationCompatibility key L' (exists_uniform_auxiliary_parameters L it) := by
  induction L generalizing it with
  | nil => exact h
  | cons l L ih => exact ih _ h.2
lemma ordered_pivot_comp (l : modular_matrix_space u × Fin u) (it : modular_matrix_space (u + 1) → α) (b) :
    (fun p => ordered_pivot_value (exists_uniform_bound_of_small_sq_integral 0 l.1, l.2.succ) it (exists_uniform_bound_of_small_sq_integral b p)) = ordered_pivot_value l fun p => it (exists_uniform_bound_of_small_sq_integral b p) := by
  ext p; simp only [ordered_pivot_value, add_combined_bounds, add_zero]; rfl
lemma auxiliary_parameters_iteration (L : residue_index_2 u) (it : modular_matrix_space (u + 1) → α) (b p) :
    exists_uniform_auxiliary_parameters (lift L) it (exists_uniform_bound_of_small_sq_integral b p) = exists_uniform_auxiliary_parameters L (fun p => it (exists_uniform_bound_of_small_sq_integral b p)) p := by
  induction L generalizing it with
  | nil => rfl
  | cons l L ih => rw [exists_uniform_auxiliary_parameters, ← ordered_pivot_comp]; exact ih _
lemma permuted_compatibility_comp (L : residue_index_2 u) (it : modular_matrix_space (u + 1) → α) (b) (h : PermutedRelationCompatibility key (lift L) it) :
    PermutedRelationCompatibility key L fun p => it (exists_uniform_bound_of_small_sq_integral b p) := by
  induction L generalizing it with
  | nil => trivial
  | cons l L ih =>
    exact ⟨fun p => by simpa only [add_combined_bounds, add_zero] using h.1 (exists_uniform_bound_of_small_sq_integral b p), ordered_pivot_comp l it b ▸ ih _ h.2⟩
lemma valuation_comparison_of_relations (x p : modular_matrix_space u) (it : modular_matrix_space (u + 1) → α) :
    ordered_pivot_value (exists_uniform_bound_of_small_sq_integral 1 x, 0) it (exists_uniform_bound_of_small_sq_integral 0 p) = min (it (exists_uniform_bound_of_small_sq_integral 0 p)) (it (exists_uniform_bound_of_small_sq_integral 1 (p + x))) := by
  simp only [ordered_pivot_value, add_combined_bounds, zero_add]; exact if_pos rfl
lemma rational_function_derivation_identity (x p : modular_matrix_space u) (it : modular_matrix_space (u + 1) → α) :
    ordered_pivot_value (exists_uniform_bound_of_small_sq_integral 1 x, 0) it (exists_uniform_bound_of_small_sq_integral 1 p) = max (it (exists_uniform_bound_of_small_sq_integral 1 p)) (it (exists_uniform_bound_of_small_sq_integral 0 (p + x))) := by
  simp only [ordered_pivot_value, add_combined_bounds, one_add_one_mod_two]; exact if_neg (one_ne_zero (α := ZMod 2))

lemma exists_extension_covering_point (l) (it : modular_matrix_space u → α) (p) : ∃ q, ordered_pivot_value l it p = it q := by
  unfold ordered_pivot_value; split_ifs
  exacts [(min_choice ..).elim (⟨_, ·⟩) (⟨_, ·⟩), (max_choice ..).elim (⟨_, ·⟩) (⟨_, ·⟩)]
lemma exists_eval_eq_reindexed (L : residue_index_2 u) (it : modular_matrix_space u → α) (p) : ∃ q, exists_uniform_auxiliary_parameters L it p = it q := by
  induction L generalizing it with
  | nil => exact ⟨p, rfl⟩
  | cons l L ih => obtain ⟨q, e⟩ := ih (ordered_pivot_value l it); exact (exists_extension_covering_point l it q).imp fun _ => e.trans
lemma exists_reindexed_eq_eval (L : residue_index_2 u) (hL : ∀ l ∈ L, l.1 l.2 = 1) (it : modular_matrix_space u → α) (p) :
    ∃ q, it p = exists_uniform_auxiliary_parameters L it q := by
  induction L generalizing it p with
  | nil => exact ⟨p, rfl⟩
  | cons l L ih =>
    obtain ⟨q, e⟩ : ∃ q, it p = ordered_pivot_value l it q := by
      have e : p + l.1 + l.1 = p := by ext; simp [add_assoc, CharTwo.add_self_eq_zero]
      have : ∀ a : ZMod 2, a + 1 = 0 ↔ ¬ a = 0 := by decide
      by_contra hc
      have h1 := not_exists.1 hc p; have h2 := not_exists.1 hc (p + l.1)
      simp only [ordered_pivot_value, e, Pi.add_apply, hL l (by simp), this] at h1 h2
      grind
    exact e ▸ ih (fun l h => hL l (by simp [h])) _ q

def modular_iteration_condition (it : modular_matrix_space u → α) : Prop := ∀ p q, val p ≤ val q → it p ≤ it q
def indexed_three_by_three_matrix (it : modular_matrix_space u → α) : Prop := ∀ t, ∃ a b, (∀ p, t ≤ it p ↔ a ≤ val p ∧ val p < b) ∨
  ∀ p, t ≤ it p ↔ ¬ (a ≤ val p ∧ val p < b)

lemma polynomial_matrix_induction_step {L : residue_index_2 u} (ih : ∀ it : modular_matrix_space u → α, indexed_three_by_three_matrix it → modular_iteration_condition (exists_uniform_auxiliary_parameters L it)) (it : modular_matrix_space (u + 1) → α)
    (h0 : indexed_three_by_three_matrix fun p => it (exists_uniform_bound_of_small_sq_integral 0 p)) (h1 : indexed_three_by_three_matrix fun p => it (exists_uniform_bound_of_small_sq_integral 1 p))
    (h : ∀ t p q, t ≤ it (exists_uniform_bound_of_small_sq_integral 0 p) → t ≤ it (exists_uniform_bound_of_small_sq_integral 1 q)) : modular_iteration_condition (exists_uniform_auxiliary_parameters (lift L) it) := by
  intro p q
  induction p using binary_cases with
  | h0 p =>
    induction q using binary_cases with
    | h0 q => simpa only [exists_scalar_same_valuation, auxiliary_parameters_iteration] using ih _ h0 p q
    | h1 q =>
      obtain ⟨_, e⟩ := exists_eval_eq_reindexed L (fun p => it (exists_uniform_bound_of_small_sq_integral 0 p)) p
      obtain ⟨_, e'⟩ := exists_eval_eq_reindexed L (fun p => it (exists_uniform_bound_of_small_sq_integral 1 p)) q
      rw [auxiliary_parameters_iteration, auxiliary_parameters_iteration, e, e']; exact fun _ => h _ _ _ le_rfl
  | h1 p =>
    induction q using binary_cases with
    | h0 q => rw [exists_scalar_same_valuation, valuation_le_of_mul_mem]; have := val_100 q; omega
    | h1 q => simpa only [valuation_le_of_mul_mem, auxiliary_parameters_iteration, add_le_add_iff_left] using ih _ h1 p q

lemma common_support_preserves_order (u) : ∀ it : modular_matrix_space u → α, indexed_three_by_three_matrix it → modular_iteration_condition (exists_uniform_auxiliary_parameters (exists_common_support u) it) := by
  induction u with
  | zero => exact fun it _ p q _ => by rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it h
    have key : ∀ a b, ∃ a' b', (∀ v < 2 ^ u, (a ≤ v ∧ v < b ∨ a ≤ 2 ^ u + v ∧ 2 ^ u + v < b) ↔
        a' ≤ v ∧ v < b') ∨ ∀ v < 2 ^ u, (a ≤ v ∧ v < b ∨ a ≤ 2 ^ u + v ∧ 2 ^ u + v < b) ↔
        ¬ (a' ≤ v ∧ v < b') := fun a b => by
      by_cases 2 ^ u ≤ a
      · exact ⟨a - 2 ^ u, b - 2 ^ u, Or.inl (by omega)⟩
      by_cases b ≤ 2 ^ u
      · exact ⟨a, b, Or.inl (by omega)⟩
      · exact ⟨b - 2 ^ u, a, Or.inr (by omega)⟩
    have lt : ∀ p : modular_matrix_space u, val p < 2 ^ u := fun p => by have := val_100 p; omega
    refine polynomial_matrix_induction_step ih _ (fun t => ?_) (fun t => ?_) fun t p q => ?_ <;>
      obtain ⟨a, b, H | H⟩ := h t <;>
      simp only [valuation_comparison_of_relations, rational_function_derivation_identity, add_zero, le_min_iff, le_max_iff, H, exists_scalar_same_valuation, valuation_le_of_mul_mem]
    · exact ⟨a, b - 2 ^ u, Or.inl fun p => by have := lt p; omega⟩
    · obtain ⟨a', b', e⟩ := key a b
      exact ⟨a', b', e.symm.imp (fun e p => by have := e _ (lt p); omega)
        fun e p => by have := e _ (lt p); omega⟩
    · obtain ⟨a', b', e⟩ := key a b
      exact ⟨a', b', e.imp (fun e p => by have := e _ (lt p); omega)
        fun e p => by have := e _ (lt p); omega⟩
    · exact ⟨a, b - 2 ^ u, Or.inr fun p => by have := lt p; omega⟩
    all_goals have := lt p; have := lt q; omega

lemma modular_iteration_condition.intertwining_operator_comparison {it : modular_matrix_space u → α} (h : modular_iteration_condition it) (t : α) : ∃ a, ∀ p, t ≤ it p ↔ a ≤ val p := by
  classical
  by_cases e : ∃ n p, val p = n ∧ t ≤ it p
  · obtain ⟨q, e1, e2⟩ := Nat.find_spec e
    exact ⟨_, fun p => ⟨fun h => Nat.find_min' e ⟨p, rfl, h⟩, fun H => e2.trans (h _ _ (e1 ▸ H))⟩⟩
  · exact ⟨2 ^ u, fun p => iff_of_false (fun h => e ⟨_, p, rfl, h⟩) (by have := val_100 p; omega)⟩

lemma finite_network_orders_keys (u) : ∀ it : modular_matrix_space u → α, modular_iteration_condition (exists_uniform_auxiliary_parameters (exists_ordering_permutation u) it) := by
  induction u with
  | zero => exact fun it p q _ => by rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it
    rw [exists_ordering_permutation, iterate_append]
    refine polynomial_matrix_induction_step (common_support_preserves_order u) _ (fun t => ?_) (fun t => ?_) fun t p q => ?_ <;>
      obtain ⟨a, A⟩ := (ih fun p => it (exists_uniform_bound_of_small_sq_integral 0 p)).intertwining_operator_comparison t <;>
      obtain ⟨b, B⟩ := (ih fun p => it (exists_uniform_bound_of_small_sq_integral 1 p)).intertwining_operator_comparison t <;>
      simp only [valuation_comparison_of_relations, rational_function_derivation_identity, le_min_iff, le_max_iff, auxiliary_parameters_iteration, A, B]
    · exact ⟨a, 2 ^ u - b, Or.inl fun p => by have := val_100 p; omega⟩
    · exact ⟨2 ^ u - a, b, Or.inr fun p => by have := val_100 p; omega⟩
    · have := val_100 p; have := val_100 q; omega

lemma equal_of_compatible_keys (hk : Monotone key) (u) : ∀ it : modular_matrix_space u → α, modular_iteration_condition it → PermutedRelationCompatibility key (residue_index_list u) it →
    ∀ p q, key (it p) = key (it q) → it p = it q := by
  induction u with
  | zero => exact fun it _ _ p q _ => by rw [Subsingleton.elim p q]
  | succ u ih =>
    rintro it h ⟨h1, h2⟩
    have le : ∀ p q, it (exists_uniform_bound_of_small_sq_integral 0 p) ≤ it (exists_uniform_bound_of_small_sq_integral 1 q) := fun p q => h _ _ (by
      rw [exists_scalar_same_valuation, valuation_le_of_mul_mem]; have := val_100 p; omega)
    rw [show ordered_pivot_value (exists_uniform_bound_of_small_sq_integral 1 1, 0) it = it from funext (binary_cases (fun p => by rw [valuation_comparison_of_relations, min_eq_left (le ..)])
      fun p => by rw [rational_function_derivation_identity, max_eq_left (le ..)])] at h2
    have symmetric_shear_conjugation := ih _ (fun p q e => h _ _ (by rwa [exists_scalar_same_valuation, exists_scalar_same_valuation])) (permuted_compatibility_comp _ _ 0 h2)
    have g1 := ih _ (fun p q e => h _ _ (by rw [valuation_le_of_mul_mem, valuation_le_of_mul_mem]; omega)) (permuted_compatibility_comp _ _ 1 h2)
    have cr : ∀ p q, key (it (exists_uniform_bound_of_small_sq_integral 0 p)) = key (it (exists_uniform_bound_of_small_sq_integral 1 q)) → it (exists_uniform_bound_of_small_sq_integral 0 p) = it (exists_uniform_bound_of_small_sq_integral 1 q) :=
      fun p q e => by
        have a := hk (h (exists_uniform_bound_of_small_sq_integral 0 p) (exists_uniform_bound_of_small_sq_integral 0 (0 + 1)) (by
          rw [exists_scalar_same_valuation, exists_scalar_same_valuation]; have := val_100 p; have := val_100 (0 : modular_matrix_space u); rw [place_val_zero] at this
          omega))
        have b := hk (le (0 + 1) 0)
        have c := hk (h (exists_uniform_bound_of_small_sq_integral 1 0) (exists_uniform_bound_of_small_sq_integral 1 q) (by rw [valuation_le_of_mul_mem, valuation_le_of_mul_mem, place_val_zero]; omega))
        have d := h1 (exists_uniform_bound_of_small_sq_integral 1 0)
        simp only [add_combined_bounds, one_add_one_mod_two] at d
        exact (symmetric_shear_conjugation _ _ (by order)).trans ((d (by order)).symm.trans (g1 _ _ (by order)))
    exact binary_cases (fun p => binary_cases (symmetric_shear_conjugation p) (cr p)) fun p =>
      binary_cases (fun q e => (cr q p e.symm).symm) (g1 p)

theorem exists_joint_weight_filtration : FiniteCombinatorics_1.exists_short_permuted_relation_test := by
  intro u
  have lm : ∀ u, (exists_common_support u).length = u := fun u => by induction u <;> simp [exists_common_support, lift, *]
  have affine_lie_morphism_of_torsion_fixed : ∀ u, (residue_index_list u).length = u := fun u => by induction u <;> simp [residue_index_list, lift, *]
  have separating_coordinates_smul : ∀ u, (exists_ordering_permutation u).length ≤ u ^ 2 := fun u => by
    induction u <;> simp [exists_ordering_permutation, lift, lm]; nlinarith
  have eigenvalue_valuation_eq_of_integral_left_mul : ∀ {u} {L : residue_index_2 u}, (∀ l ∈ L, l.1 l.2 = 1) → ∀ l ∈ lift L, l.1 l.2 = 1 := fun h l hl => by
    obtain ⟨l, h2, rfl⟩ := List.mem_map.1 hl; exact h l h2
  have homogeneous_eval_ne_zero_and_place : ∀ u, ∀ l ∈ exists_common_support u, l.1 l.2 = 1 := fun u => by
    induction u with
    | zero => simp [exists_common_support]
    | succ u ih => exact List.forall_mem_cons.2 ⟨rfl, eigenvalue_valuation_eq_of_integral_left_mul ih⟩
  have abs_sum_le_of_forall_le : ∀ u, ∀ l ∈ exists_ordering_permutation u, l.1 l.2 = 1 := fun u => by
    induction u with
    | zero => simp [exists_ordering_permutation]
    | succ u ih => exact List.forall_mem_append.2 ⟨eigenvalue_valuation_eq_of_integral_left_mul ih, List.forall_mem_cons.2 ⟨rfl, eigenvalue_valuation_eq_of_integral_left_mul (homogeneous_eval_ne_zero_and_place u)⟩⟩
  refine ⟨exists_ordering_permutation u ++ residue_index_list u, by rw [List.length_append, affine_lie_morphism_of_torsion_fixed]; nlinarith [separating_coordinates_smul u],
    fun α β _ _ key hk it => ⟨fun h p q => ?_, ?_⟩⟩
  · obtain ⟨p, e⟩ := exists_reindexed_eq_eval _ (abs_sum_le_of_forall_le u) it p; obtain ⟨q, e'⟩ := exists_reindexed_eq_eval _ (abs_sum_le_of_forall_le u) it q
    rw [e, e']; exact equal_of_compatible_keys hk u _ (finite_network_orders_keys u it) (compatible_append_right _ _ _ h) p q
  · induction exists_ordering_permutation u ++ residue_index_list u generalizing it with
    | nil => exact fun _ => trivial
    | cons l L ih =>
      refine fun h => ⟨fun p => h _ _, ih _ fun p q => ?_⟩
      obtain ⟨p, e⟩ := exists_extension_covering_point l it p; obtain ⟨q, e'⟩ := exists_extension_covering_point l it q
      rw [e, e']; exact h p q

end FiniteModularCombinatorics.differential_height_data

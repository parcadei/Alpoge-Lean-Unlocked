module

public import P.BoundedLieFiltration_M25355

@[expose] public section

namespace Ari_102.PolynomialEliminationData.dedekind_bound_1.DirectionalValuationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aeval_zero_of_universal_vanishing
variable {𝓦 : EtaleSubstitutionSystem} {Λ : Type} {z : ℕ} [hz : Fact (2 ≤ z)]

lemma binary_row_index_le_eight (row s) : binary_row_index row s ≤ 8 := by rcases s with (_ | _) | _ <;> cases row <;> simp [binary_row_index]

def row_state_condition (row : Bool) (c : ℕ) (st : Fin z → Bool ⊕ Bool) (t : Fin z × Fin 8) : Prop :=
  t.1 < c ∧ t.2 < binary_row_index row (st t.1)
def indexed_coordinate_value {W : Type} (cl : Fin 4 → ℕ → Λ) (j : ℕ) (x : Fin 4 → Λ → W) (v r : Fin 4) : W := x v (cl v (r + 4 * j))
def conditional_height_data (ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝓦.W) → DifferentialHeightData) (c : ℕ) (cl : Fin 4 → ℕ → Λ) (st : Fin z → Bool ⊕ Bool)
    (ok : Prop) (x : Fin 4 → Λ → 𝓦.W) : DifferentialHeightData :=
  algebraic_independent_of_adjoin_eq_top ok * ∏ j : Fin z, if j < c then ψ (st j) (indexed_coordinate_value cl j x) else 1
def row_height_data (A : finite_family_type 𝓦.W) (row : Bool) (c : ℕ) (cl : Fin 4 → ℕ → Λ) (v : Fin 4) (j : Fin z) (s : Bool ⊕ Bool)
    (ρ : Fin 8 → ℕ) (w : Λ ⊕ Bool × Fin z → 𝓦.W) : DifferentialHeightData :=
  if (v = 0 ∨ v = 2) ∧ j < c then
    A row s (v = 2) fun t => w (t.elim
      (fun p => cond p.1 (.inl (cl v (p.2 + 4 * j))) (.inr (false, .ofNat z (p.2 + 4 * j))))
      fun i => .inr (true, .ofNat z (ρ (i.castLE (binary_row_index_le_eight ..)))))
  else 1
def in_row_window (c len : ℕ) (v : Fin 4) (u : Bool × Fin z) : Prop := (v = 0 ∨ v = 2) ∧ u.2 < cond u.1 len (c * 4)
def chain_label_condition {W : Type} (row : Bool) (c len : ℕ) (cl : Fin 4 → ℕ → Λ) (w : Fin 4 → Λ ⊕ Bool × Fin z → W) : Prop :=
  (∀ s (p : Fin z), p < c * 4 →
    w (block_corner_index row s true) (.inr (false, p)) = w (block_corner_index row s false) (.inl (cl (block_corner_index row s false) p))) ∧
  ∀ p : Fin z, p < len → w 0 (.inr (true, p)) = w 2 (.inr (true, p))

variable {row : Bool} {c : ℕ} {st : Fin z → Bool ⊕ Bool}

lemma row_state_eq_partial_sum : o097893 (row_state_condition row c st) = ∑ j : Fin z, if j < c then binary_row_index row (st j) else 0 := by
  rw [count_prod_eq_sum]
  refine sum_congr rfl fun j _ => ?_
  have := binary_row_index_le_eight row (st j)
  split_ifs with h
  · simp [row_state_condition, h, prime_index_count_eq_card, Fin.card_filter_val_lt, this]
  · simp [row_state_condition, h]
lemma sum_constant_below_cutoff (hc : c ≤ z) (m : ℕ) : (∑ j : Fin z, if j < c then m else 0) = m * c := by
  rw [← sum_filter, sum_const, Fin.card_filter_val_lt, smul_eq_mul, min_eq_right hc, mul_comm]
lemma row_state_size_le_eight_mul (hc : c ≤ z) : o097893 (row_state_condition row c st) ≤ 8 * c := by
  rw [row_state_eq_partial_sum, ← sum_constant_below_cutoff hc]
  exact sum_le_sum fun j _ => by split_ifs; exacts [binary_row_index_le_eight .., le_rfl]
lemma card_permuted_relations (hc : c ≤ z) (st : Fin z → Bool ⊕ Bool) : ∃ J : ℕ, J ≤ c ∧ o097893 (row_state_condition true c st) + J = 8 * c ∧
    o097893 (row_state_condition false c st) = 3 * c + 5 * J + 5 * o097893 fun j : Fin z => j < c ∧ (st j).isRight := by
  refine ⟨o097893 fun j : Fin z => j < c ∧ st j = .inl true,
    (bounded_lift_relation_mono fun _ h => h.1).trans (by simp [prime_index_count_eq_card, Fin.card_filter_val_lt]), ?_, ?_⟩ <;>
  · rw [row_state_eq_partial_sum]
    simp only [count_eq_sum_indicator, ← sum_constant_below_cutoff hc, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : j < c <;> rcases st j with (_ | _) | _ <;> simp [binary_row_index, h]

variable (row c st) in
abbrev PermutedRelationCompatibility := Σ j : {j : Fin z // j < c}, Fin (binary_row_index row (st j))
def slice_intersection_dimension_bound (t : PermutedRelationCompatibility row c st) : Fin z := .ofNat z (exi_111 (row_state_condition row c st) (t.1, t.2.castLE (binary_row_index_le_eight ..)))
lemma slice_dimension_bounds (hc : 8 * c ≤ z) (t : PermutedRelationCompatibility row c st) :
    slice_intersection_dimension_bound t = exi_111 (row_state_condition row c st) (t.1, t.2.castLE (binary_row_index_le_eight ..)) ∧ slice_intersection_dimension_bound t < o097893 (row_state_condition row c st) := by
  have h1 : _ < o097893 _ := submodule_indices_lt (S := row_state_condition row c st) (j := (t.1, t.2.castLE (binary_row_index_le_eight ..))) ⟨t.1.2, t.2.2⟩
  have h2 := row_state_size_le_eight_mul (row := row) (c := c) (st := st) (by omega)
  simp only [slice_intersection_dimension_bound, Fin.val_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]; exact ⟨rfl, h1⟩
lemma eq_of_slice_invariant_eq (hc : 8 * c ≤ z) : (slice_intersection_dimension_bound : PermutedRelationCompatibility row c st → Fin z).Injective := by
  rintro ⟨⟨j, hj⟩, i⟩ ⟨⟨j', hj'⟩, i'⟩ H
  have := index_eq_of_minor_eq (S := row_state_condition row c st) ⟨hj, i.2⟩ ⟨hj', i'.2⟩
    ((slice_dimension_bounds hc _).1.symm.trans ((congrArg _ H).trans (slice_dimension_bounds hc _).1))
  obtain ⟨rfl, h⟩ := Prod.ext_iff.1 this
  congr 1; exact Fin.ext (congrArg Fin.val h :)
lemma slice_exists_iff_lt_row_count (hc : 8 * c ≤ z) (p : Fin z) : (∃ t : PermutedRelationCompatibility row c st, slice_intersection_dimension_bound t = p) ↔ p < o097893 (row_state_condition row c st) :=
  ⟨fun ⟨t, h⟩ => h ▸ (slice_dimension_bounds hc t).2, fun h => by
    obtain ⟨⟨j, i⟩, a, b⟩ := exists_index_of_rank_lt_card h
    exact ⟨⟨⟨j, a.1⟩, ⟨i, a.2⟩⟩, Fin.ext ((slice_dimension_bounds hc _).1.trans b)⟩⟩

def filtration_polynomial_data (cl : Fin 4 → ℕ → Λ) (x : Fin 4 → Λ → 𝓦.W) (θ : PermutedRelationCompatibility row c st → 𝓦.W) (v : Fin 4) (u : Bool × Fin z) : 𝓦.W :=
  if v = 0 ∨ v = 2 then
    cond u.1 (Function.extend slice_intersection_dimension_bound θ 0 u.2)
      (if u.2 < c * 4 then x (block_corner_index row (v = 2) false) (cl (block_corner_index row (v = 2) false) u.2) else 0)
  else 0
variable {cl : Fin 4 → ℕ → Λ} {x : Fin 4 → Λ → 𝓦.W}
lemma filtration_polynomial_data_injective (hc : 8 * c ≤ z) : (filtration_polynomial_data cl x : (PermutedRelationCompatibility row c st → 𝓦.W) → _).Injective := fun θ θ' H =>
  funext fun t => by simpa [filtration_polynomial_data, (eq_of_slice_invariant_eq hc).extend_apply] using congrFun₂ H 0 (true, slice_intersection_dimension_bound t)
lemma filtration_polynomial_eq_zero_of_incompatible (hc : 8 * c ≤ z) (θ : PermutedRelationCompatibility row c st → 𝓦.W) (v u) (h : ¬ in_row_window c (o097893 (row_state_condition row c st)) v u) :
    filtration_polynomial_data cl x θ v u = 0 := by
  obtain ⟨b, p⟩ := u
  by_cases a : v = 0 ∨ v = 2
  swap; · exact ite_eq_right a
  refine (ite_eq_left a).trans ?_
  cases b
  exacts [ite_eq_right fun h' => h ⟨a, h'⟩,
    Function.extend_apply' _ (0 : Fin z → 𝓦.W) _ fun h' => h ⟨a, (slice_exists_iff_lt_row_count hc p).1 h'⟩]
lemma filtration_polynomial_compatibility (θ : PermutedRelationCompatibility row c st → 𝓦.W) :
    chain_label_condition row c (o097893 (row_state_condition row c st)) cl fun v => Sum.elim (x v) (filtration_polynomial_data cl x θ v) :=
  ⟨by rintro (_ | _) p hp <;> exact ite_eq_left hp, fun _ _ => rfl⟩
lemma exists_row_state_parameter (hc : 8 * c ≤ z) {y : Fin 4 → Bool × Fin z → 𝓦.W}
    (auxiliary_form_bound : ∀ v u, ¬ in_row_window c (o097893 (row_state_condition row c st)) v u → y v u = 0)
    (log_bound_of_nonneg : chain_label_condition row c (o097893 (row_state_condition row c st)) cl fun v => Sum.elim (x v) (y v)) :
    ∃ θ : PermutedRelationCompatibility row c st → 𝓦.W, filtration_polynomial_data cl x θ = y := by
  refine ⟨fun t => y 0 (true, slice_intersection_dimension_bound t), funext₂ fun v ⟨b, p⟩ => ?_⟩
  simp only [filtration_polynomial_data]
  by_cases wed_100 : v = 0 ∨ v = 2
  swap; · rw [ite_eq_right wed_100, auxiliary_form_bound _ _ fun h => wed_100 h.1]
  rw [ite_eq_left wed_100]
  cases b
  · simp only [cond]; split_ifs with hp
    · rcases wed_100 with rfl | rfl
      exacts [(log_bound_of_nonneg.1 false p hp).symm, (log_bound_of_nonneg.1 true p hp).symm]
    · exact (auxiliary_form_bound _ _ fun h => hp h.2).symm
  · by_cases hp : ∃ t : PermutedRelationCompatibility row c st, slice_intersection_dimension_bound t = p
    · obtain ⟨t, rfl⟩ := hp
      simp only [cond, (eq_of_slice_invariant_eq hc).extend_apply]
      rcases wed_100 with rfl | rfl
      exacts [rfl, log_bound_of_nonneg.2 _ (slice_dimension_bounds hc t).2]
    · rw [auxiliary_form_bound v (true, p) fun h => hp ((slice_exists_iff_lt_row_count hc p).2 h.2), Bool.cond_true]
      exact Function.extend_apply' _ (0 : Fin z → 𝓦.W) _ hp

variable {A : finite_family_type 𝓦.W} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝓦.W) → DifferentialHeightData}
lemma product_side_eval_eq (hc : 8 * c ≤ z) (θ : PermutedRelationCompatibility row c st → 𝓦.W) (j : {j : Fin z // j < c}) :
    ∏ v, row_height_data A row c cl v j (st j) (fun i => exi_111 (row_state_condition row c st) (j, i)) (Sum.elim (x v) (filtration_polynomial_data cl x θ v)) =
      ∏ side, A row (st j) side (Sum.elim (fun p => indexed_coordinate_value cl j x (block_corner_index row side p.1) p.2) fun i => θ ⟨j, i⟩) := by
  have lt : ∀ r : Fin 4, (r : ℕ) + 4 * j.1 < c * 4 := fun r => by have := r.2; have := j.2; omega
  have copy : ∀ r v : Fin 4, (if (Fin.ofNat z (r + 4 * j.1) : ℕ) < c * 4 then
      x v (cl v (Fin.ofNat z (r + 4 * j.1))) else 0) = x v (cl v (r + 4 * j.1)) := fun r v => by
    simp only [Fin.val_ofNat, Nat.mod_eq_of_lt ((lt r).trans_le (by omega : c * 4 ≤ z)), lt, ite_true]
  have pass := fun i => (eq_of_slice_invariant_eq hc).extend_apply θ 0 ⟨j, i⟩
  simp only [row_height_data, Fin.prod_univ_four, Fin.reduceEq, or_false, false_or, or_self, false_and, true_and, ite_false,
    j.2, ite_true, mul_one, Fintype.prod_bool]
  rw [mul_comm]
  refine congrArg₂ _ (congrArg (A row _ true) ?_) (congrArg (A row _ false) ?_) <;> ext (⟨_ | _, r⟩ | i)
  exacts [copy .., rfl, pass i, copy .., rfl, pass i]

def differential_height_family (A : finite_family_type 𝓦.W) (row : Bool) (c : ℕ) (cl : Fin 4 → ℕ → Λ) (st : Fin z → Bool ⊕ Bool) (ok : Prop) (v : Fin 4)
    (j : Option (Fin z)) : (Λ ⊕ Bool × Fin z → 𝓦.W) → DifferentialHeightData :=
  j.elim (fun _ => algebraic_independent_of_adjoin_eq_top ok) fun j => row_height_data A row c cl v j (st j) fun i => exi_111 (row_state_condition row c st) (j, i)

lemma exists_residual_independence_assignment (h : ∀ s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (block_corner_index row side p.1) p.2) θ))
    (hc : 8 * c ≤ z) (ok : Prop) : conditional_height_data ψ c cl st ok x = ∑ y : Fin 4 → Bool × Fin z → 𝓦.W,
      (∏ v, algebraic_independent_of_adjoin_eq_top (∀ u, ¬ in_row_window c (o097893 (row_state_condition row c st)) v u → y v u = 0) *
        ∏ j, differential_height_family A row c cl st ok v j (Sum.elim (x v) (y v))) *
      algebraic_independent_of_adjoin_eq_top (chain_label_condition row c (o097893 (row_state_condition row c st)) cl fun v => Sum.elim (x v) (y v)) := by
  by_cases h_loc_2816 : ok
  swap; · simp [conditional_height_data, differential_height_family, h_loc_2816, Fintype.prod_option]
  have partial_assignment_value : ∀ f : Fin z → DifferentialHeightData, (∏ j, if j.1 < c then f j else 1) = ∏ j : {j : Fin z // j < c}, f j := fun f => by
    rw [← prod_filter]; exact prod_subtype _ (by simp) _
  simp only [conditional_height_data, indicator_eq_one_of_true h_loc_2816, one_mul, partial_assignment_value, h, ← sum_sigma_functions_prod_eq_prod_sum]
  refine Fintype.sum_of_injective (filtration_polynomial_data cl x) (filtration_polynomial_data_injective hc) _ _ (fun y hy => ?_) fun θ => ?_
  · by_contra eva_108
    exact hy (exists_row_state_parameter hc (fun v => of_indicator_ne_zero (left_ne_zero_of_mul
      (prod_ne_zero_iff.1 (left_ne_zero_of_mul eva_108) v (mem_univ v)))) (of_indicator_ne_zero (right_ne_zero_of_mul eva_108)))
  · simp only [indicator_eq_one_of_true (filtration_polynomial_compatibility θ), indicator_eq_one_of_true (filtration_polynomial_eq_zero_of_incompatible hc θ _), one_mul, mul_one, Fintype.prod_option, differential_height_family,
      Option.elim, indicator_eq_one_of_true h_loc_2816, ← product_side_eval_eq hc θ]
    rw [prod_comm (s := (univ : Finset (Fin 4))), ← partial_assignment_value fun j => ∏ v, row_height_data A row c cl v j (st j)
      (fun i => exi_111 (row_state_condition row c st) (j, i)) (Sum.elim (x v) (filtration_polynomial_data cl x θ v))]
    exact prod_congr rfl fun j _ => by split_ifs with hj <;> simp [row_height_data, hj]

lemma permuted_relation_count_bound (hA : ∀ s side, 𝓦.EtaleSolution _ (A row s side))
    (h : ∀ s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (block_corner_index row side p.1) p.2) θ))
    (hc : 8 * c ≤ z) (cl : Fin 4 → ℕ → Λ) (st : Fin z → Bool ⊕ Bool) (ok : Prop) :
    projection_height_condition (U := Bool × Fin z) (52 * c + 4) (conditional_height_data ψ c cl st ok) (chain_label_condition row c (o097893 (row_state_condition row c st)) cl)
      (in_row_window c (o097893 (row_state_condition row c st))) (differential_height_family A row c cl st ok) := by
  have hS := row_state_size_le_eight_mul (row := row) (c := c) (st := st) (by omega)
  refine ⟨?_, (sum_le_card_nsmul _ _ (12 * c + (1 + c)) fun v _ => add_le_add ?_ ?_).trans (by simp; omega),
    fun x => exists_residual_independence_assignment h hc ok⟩
  · rintro v (_ | j)
    · exact 𝓦.algebraic_relation_of_cofinite_specializations (algebraic_independent_of_adjoin_eq_top _) (by rw [indep_congr_1]; split_ifs <;> simp)
    · unfold differential_height_family row_height_data; dsimp only [Option.elim]; split_ifs; exacts [EtaleSubstitutionSystem.comp (hA ..) _, 𝓦.algebraic_relation_of_cofinite_specializations _ (.inr rfl)]
  · refine (bounded_lift_relation_mono fun _ h => h.2).trans ?_
    generalize o097893 (row_state_condition row c st) = r at *
    rw [count_prod_eq_sum]; simp [prime_index_count_eq_card, Fin.card_filter_val_lt]; omega
  · rw [count_eq_sum_indicator, Fintype.sum_option, ← count_eq_sum_indicator]
    refine add_le_add (by split_ifs <;> simp) ((bounded_lift_relation_mono (q := fun j : Fin z => j < c) fun j h => by_contra
      fun hj => h (funext fun w => ite_eq_right fun e => hj e.2)).trans (by simp [prime_index_count_eq_card, Fin.card_filter_val_lt]))

lemma filtered_action_indicator_bound (κ : Fin z → BoundedLieFiltration) : ∏ j : Fin z, filtration_height_data (fun s => ψ s (indexed_coordinate_value cl j x)) (j < c) (κ j) =
    conditional_height_data ψ c cl (fun j => exists_bounded_projection_code (κ j)) (∀ j : Fin z, filtered_action_condition (j < c) (κ j)) x := by
  simp only [filtration_height_data, conditional_height_data, prod_mul_distrib, prod_indicator_eq_indicator_forall]

end
end Ari_102.PolynomialEliminationData.dedekind_bound_1.DirectionalValuationData

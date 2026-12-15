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

lemma binary_row_index_le_eight (row s) : binary_row_index row s ≤ 8 := by
  rcases s with (_ | _) | _ <;> cases row <;> simp [binary_row_index]

def row_state_condition (row : Bool) (c : ℕ) (st : Fin z → Bool ⊕ Bool) (t : Fin z × Fin 8) : Prop :=
  t.1 < c ∧ t.2 < binary_row_index row (st t.1)
def indexed_coordinate_value {W : Type} (cl : Fin 4 → ℕ → Λ) (j : ℕ) (x : Fin 4 → Λ → W) (v r : Fin 4) : W :=
  x v (cl v (r + 4 * j))
def conditional_height_data (ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝓦.W) → DifferentialHeightData) (c : ℕ) (cl : Fin 4 → ℕ → Λ)
    (st : Fin z → Bool ⊕ Bool)
    (ok : Prop) (x : Fin 4 → Λ → 𝓦.W) : DifferentialHeightData :=
  algebraic_independent_of_adjoin_eq_top ok * ∏ j : Fin z, if j < c then ψ (st j) (indexed_coordinate_value cl j x) else 1
def row_height_data (A : finite_family_type 𝓦.W) (row : Bool) (c : ℕ) (cl : Fin 4 → ℕ → Λ) (v : Fin 4) (j : Fin z)
    (s : Bool ⊕ Bool)
    (ρ : Fin 8 → ℕ) (w : Λ ⊕ Bool × Fin z → 𝓦.W) : DifferentialHeightData :=
  if (v = 0 ∨ v = 2) ∧ j < c then
    A row s (v = 2) fun t => w (t.elim
      (fun p => cond p.1 (.inl (cl v (p.2 + 4 * j))) (.inr (false, .ofNat z (p.2 + 4 * j))))
      fun i => .inr (true, .ofNat z (ρ (i.castLE (binary_row_index_le_eight ..)))))
  else 1
def in_row_window (c len : ℕ) (v : Fin 4) (u : Bool × Fin z) : Prop :=
  (v = 0 ∨ v = 2) ∧ u.2 < cond u.1 len (c * 4)
def chain_label_condition {W : Type} (row : Bool) (c len : ℕ) (cl : Fin 4 → ℕ → Λ)
    (w : Fin 4 → Λ ⊕ Bool × Fin z → W) : Prop :=
  (∀ s (p : Fin z), p < c * 4 →
    w (block_corner_index row s true) (.inr (false, p)) = w (block_corner_index row s false) (.inl (cl (block_corner_index row s false) p))) ∧
  ∀ p : Fin z, p < len → w 0 (.inr (true, p)) = w 2 (.inr (true, p))

variable {row : Bool} {c : ℕ} {st : Fin z → Bool ⊕ Bool}

lemma row_state_eq_partial_sum : o097893 (row_state_condition row c st) = ∑ j : Fin z, if j < c then binary_row_index row (st j) else 0 := by
  rw [count_prod_eq_sum]
  exact sum_congr rfl fun j _ => by
    split_ifs with h <;> simp [row_state_condition, h, prime_index_count_eq_card, Fin.card_filter_val_lt, binary_row_index_le_eight]
lemma sum_constant_below_cutoff (hc : c ≤ z) (m : ℕ) : (∑ j : Fin z, if j < c then m else 0) = m * c := by
  rw [← sum_filter, sum_const, smul_eq_mul, mul_comm, Fin.card_filter_val_lt, min_eq_right hc]
lemma row_state_size_le_eight_mul (hc : c ≤ z) : o097893 (row_state_condition row c st) ≤ 8 * c := by
  rw [row_state_eq_partial_sum, ← sum_constant_below_cutoff hc]
  exact sum_le_sum fun j _ => by split_ifs; exacts [binary_row_index_le_eight .., le_rfl]
lemma card_permuted_relations (hc : c ≤ z) (st : Fin z → Bool ⊕ Bool) :
    ∃ J : ℕ, J ≤ c ∧ o097893 (row_state_condition true c st) + J = 8 * c ∧
    o097893 (row_state_condition false c st) = 3 * c + 5 * J + 5 * o097893 fun j : Fin z => j < c ∧ (st j).isRight := by
  refine ⟨o097893 fun j : Fin z => j < c ∧ st j = .inl true,
    (bounded_lift_relation_mono fun j h => h.1).trans (by rw [prime_index_count_eq_card, Fin.card_filter_val_lt]; omega), ?_, ?_⟩ <;>
  rw [row_state_eq_partial_sum] <;> simp only [count_eq_sum_indicator, mul_sum, ← sum_constant_below_cutoff hc 8, ← sum_constant_below_cutoff hc 3,
    ← sum_add_distrib] <;>
  exact sum_congr rfl fun j _ => by
    rcases st j with (_ | _) | _ <;> by_cases h : (j : ℕ) < c <;> simp [h, binary_row_index]

variable (row c st) in
abbrev PermutedRelationCompatibility := Σ j : {j : Fin z // j < c}, Fin (binary_row_index row (st j))
def slice_intersection_dimension_bound (t : PermutedRelationCompatibility row c st) : Fin z := .ofNat z (exi_111 (row_state_condition row c st) (t.1, t.2.castLE (binary_row_index_le_eight ..)))
lemma slice_dimension_bounds (hc : 8 * c ≤ z) (t : PermutedRelationCompatibility row c st) :
    slice_intersection_dimension_bound t = exi_111 (row_state_condition row c st) (t.1, t.2.castLE (binary_row_index_le_eight ..)) ∧ slice_intersection_dimension_bound t < o097893 (row_state_condition row c st) := by
  have h : exi_111 (row_state_condition row c st) (t.1, t.2.castLE (binary_row_index_le_eight ..)) < o097893 (row_state_condition row c st) :=
    submodule_indices_lt ⟨t.1.2, t.2.2⟩
  have e := Nat.mod_eq_of_lt (h.trans_le ((row_state_size_le_eight_mul (by omega)).trans hc))
  exact ⟨e, e.trans_lt h⟩
lemma eq_of_slice_invariant_eq (hc : 8 * c ≤ z) : (slice_intersection_dimension_bound : PermutedRelationCompatibility row c st → Fin z).Injective := by
  rintro ⟨⟨j, hj⟩, i⟩ ⟨⟨j', hj'⟩, i'⟩ e
  obtain ⟨⟨⟩, h⟩ := Prod.mk.inj (index_eq_of_minor_eq (by exact ⟨hj, i.2⟩) (by exact ⟨hj', i'.2⟩)
    ((slice_dimension_bounds hc _).1.symm.trans ((congrArg Fin.val e).trans (slice_dimension_bounds hc _).1)))
  cases Fin.castLE_injective _ h
  rfl
lemma slice_exists_iff_lt_row_count (hc : 8 * c ≤ z) (p : Fin z) :
    (∃ t : PermutedRelationCompatibility row c st, slice_intersection_dimension_bound t = p) ↔ p < o097893 (row_state_condition row c st) := by
  refine ⟨fun ⟨t, e⟩ => e ▸ (slice_dimension_bounds hc t).2, fun h => ?_⟩
  obtain ⟨⟨j, i⟩, hs, e⟩ := exists_index_of_rank_lt_card h
  exact ⟨⟨⟨j, hs.1⟩, i, hs.2⟩, Fin.ext ((slice_dimension_bounds hc _).1.trans e)⟩

def filtration_polynomial_data (cl : Fin 4 → ℕ → Λ) (x : Fin 4 → Λ → 𝓦.W) (θ : PermutedRelationCompatibility row c st → 𝓦.W) (v : Fin 4)
    (u : Bool × Fin z) : 𝓦.W :=
  if v = 0 ∨ v = 2 then
    cond u.1 (Function.extend slice_intersection_dimension_bound θ 0 u.2)
      (if u.2 < c * 4 then x (block_corner_index row (v = 2) false) (cl (block_corner_index row (v = 2) false) u.2) else 0)
  else 0
variable {cl : Fin 4 → ℕ → Λ} {x : Fin 4 → Λ → 𝓦.W}
lemma filtration_polynomial_data_injective (hc : 8 * c ≤ z) : (filtration_polynomial_data cl x : (PermutedRelationCompatibility row c st → 𝓦.W) → _).Injective := by
  exact fun θ θ' e => funext fun t => by
    simpa [filtration_polynomial_data, (eq_of_slice_invariant_eq hc).extend_apply] using congrFun (congrFun e 0) (true, slice_intersection_dimension_bound t)
lemma filtration_polynomial_eq_zero_of_incompatible (hc : 8 * c ≤ z) (θ : PermutedRelationCompatibility row c st → 𝓦.W) (v u)
    (h : ¬ in_row_window c (o097893 (row_state_condition row c st)) v u) :
    filtration_polynomial_data cl x θ v u = 0 := by
  unfold filtration_polynomial_data
  by_cases wed_100 : v = 0 ∨ v = 2
  · rw [if_pos wed_100]
    obtain ⟨_ | _, p⟩ := u
    · simp only [Bool.cond_false]
      exact if_neg fun hp => h ⟨wed_100, hp⟩
    · exact Function.extend_apply' _ _ _ fun hp => h ⟨wed_100, (slice_exists_iff_lt_row_count hc p).1 hp⟩
  · exact if_neg wed_100
lemma filtration_polynomial_compatibility (θ : PermutedRelationCompatibility row c st → 𝓦.W) :
    chain_label_condition row c (o097893 (row_state_condition row c st)) cl fun v => Sum.elim (x v) (filtration_polynomial_data cl x θ v) := by
  exact ⟨fun s p hp => by cases s <;> simp [filtration_polynomial_data, block_corner_index, hp], fun p _ => by simp [filtration_polynomial_data]⟩
lemma exists_row_state_parameter (hc : 8 * c ≤ z) {y : Fin 4 → Bool × Fin z → 𝓦.W}
    (auxiliary_form_bound : ∀ v u, ¬ in_row_window c (o097893 (row_state_condition row c st)) v u → y v u = 0)
    (log_bound_of_nonneg : chain_label_condition row c (o097893 (row_state_condition row c st)) cl fun v => Sum.elim (x v) (y v)) :
    ∃ θ : PermutedRelationCompatibility row c st → 𝓦.W, filtration_polynomial_data cl x θ = y := by
  refine ⟨fun t => y 0 (true, slice_intersection_dimension_bound t), funext fun v => funext fun u => ?_⟩
  by_cases hl : in_row_window c (o097893 (row_state_condition row c st)) v u
  · obtain ⟨_ | _, p⟩ := u
    · obtain ⟨rfl | rfl, hp : (p : ℕ) < c * 4⟩ := hl
      · simpa [filtration_polynomial_data, block_corner_index, hp] using (log_bound_of_nonneg.1 false p hp).symm
      · simpa [filtration_polynomial_data, block_corner_index, hp] using (log_bound_of_nonneg.1 true p hp).symm
    · obtain ⟨rfl | rfl, hp : (p : ℕ) < o097893 (row_state_condition row c st)⟩ := hl <;>
        obtain ⟨t, rfl⟩ := (slice_exists_iff_lt_row_count hc p).2 hp
      · simp [filtration_polynomial_data, (eq_of_slice_invariant_eq hc).extend_apply]
      · simpa [filtration_polynomial_data, (eq_of_slice_invariant_eq hc).extend_apply] using log_bound_of_nonneg.2 _ hp
  · rw [filtration_polynomial_eq_zero_of_incompatible hc _ v u hl, auxiliary_form_bound v u hl]

variable {A : finite_family_type 𝓦.W} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝓦.W) → DifferentialHeightData}
lemma product_side_eval_eq (hc : 8 * c ≤ z) (θ : PermutedRelationCompatibility row c st → 𝓦.W) (j : {j : Fin z // j < c}) :
    ∏ v, row_height_data A row c cl v j (st j) (fun i => exi_111 (row_state_condition row c st) (j, i))
      (Sum.elim (x v) (filtration_polynomial_data cl x θ v)) =
      ∏ side, A row (st j) side
        (Sum.elim (fun p => indexed_coordinate_value cl j x (block_corner_index row side p.1) p.2) fun i => θ ⟨j, i⟩) := by
  have e : ∀ q : Fin 4, (Fin.ofNat z (q + 4 * j) : ℕ) = q + 4 * j := fun q =>
    Nat.mod_eq_of_lt (by have := q.2; have := j.2; omega)
  have e' : ∀ q : Fin 4, (q : ℕ) + 4 * j < c * 4 := fun q => by have := q.2; have := j.2; omega
  have h4 : ¬((1 : Fin 4) = 0 ∨ (1 : Fin 4) = 2) ∧ ¬((3 : Fin 4) = 0 ∨ (3 : Fin 4) = 2) ∧
    (0 : Fin 4) ≠ 2 := by decide
  rw [Fin.prod_univ_four, Fintype.prod_bool]
  simp only [row_height_data, j.2, h4.1, h4.2.1, h4.2.2, and_true, and_false, true_or, or_true, ↓reduceIte,
      mul_one,
    decide_true, decide_false]
  rw [mul_comm]
  congr 2 <;> funext t <;> rcases t with ⟨_ | _, q⟩ | i <;>
    simp only [Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, filtration_polynomial_data, indexed_coordinate_value, block_corner_index, e,
        e', ↓reduceIte,
      true_or, or_true, decide_true, h4.2.2, decide_false] <;>
    exact (eq_of_slice_invariant_eq hc).extend_apply θ 0 ⟨j, i⟩

def differential_height_family (A : finite_family_type 𝓦.W) (row : Bool) (c : ℕ) (cl : Fin 4 → ℕ → Λ) (st : Fin z → Bool ⊕ Bool)
    (ok : Prop) (v : Fin 4)
    (j : Option (Fin z)) : (Λ ⊕ Bool × Fin z → 𝓦.W) → DifferentialHeightData :=
  j.elim (fun _ => algebraic_independent_of_adjoin_eq_top ok) fun j => row_height_data A row c cl v j (st j) fun i => exi_111 (row_state_condition row c st) (j, i)

lemma exists_residual_independence_assignment (h : ∀ s x, ψ s x =
      ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (block_corner_index row side p.1) p.2) θ))
    (hc : 8 * c ≤ z) (ok : Prop) : conditional_height_data ψ c cl st ok x = ∑ y : Fin 4 → Bool × Fin z → 𝓦.W,
      (∏ v, algebraic_independent_of_adjoin_eq_top (∀ u, ¬ in_row_window c (o097893 (row_state_condition row c st)) v u → y v u = 0) *
        ∏ j, differential_height_family A row c cl st ok v j (Sum.elim (x v) (y v))) *
      algebraic_independent_of_adjoin_eq_top (chain_label_condition row c (o097893 (row_state_condition row c st)) cl fun v => Sum.elim (x v) (y v)) := by
  by_cases h_loc_2816 : ok
  · rw [conditional_height_data, Ari_102.PolynomialEliminationData.indicator_eq_one_of_true h_loc_2816, one_mul, ← prod_filter,
      prod_subtype (p := fun j : Fin z => (j : ℕ) < c) _ fun _ => by simp]
    simp only [h]
    rw [← sum_sigma_functions_prod_eq_prod_sum]
    refine Fintype.sum_of_injective (filtration_polynomial_data cl x) (filtration_polynomial_data_injective hc) _ _ (fun y hy => ?_) fun θ => ?_
    · by_contra eva_108
      exact hy (exists_row_state_parameter hc (fun v => Ari_102.PolynomialEliminationData.of_indicator_ne_zero (left_ne_zero_of_mul
        (prod_ne_zero_iff.1 (left_ne_zero_of_mul eva_108) v (mem_univ v))))
        (Ari_102.PolynomialEliminationData.of_indicator_ne_zero (right_ne_zero_of_mul eva_108)))
    · simp only [Ari_102.PolynomialEliminationData.indicator_eq_one_of_true (filtration_polynomial_compatibility θ), Ari_102.PolynomialEliminationData.indicator_eq_one_of_true (filtration_polynomial_eq_zero_of_incompatible hc θ _),
        mul_one, one_mul, differential_height_family, Fintype.prod_option,
        Option.elim_none, Option.elim_some, Ari_102.PolynomialEliminationData.indicator_eq_one_of_true h_loc_2816]
      simp only [← product_side_eval_eq hc θ]
      rw [prod_comm]
      exact prod_congr rfl fun v _ => Fintype.prod_of_injective _ Subtype.val_injective _ _
        (fun j hj => if_neg fun hq => hj ⟨⟨j, hq.2⟩, rfl⟩) fun _ => rfl
  · simp [conditional_height_data, differential_height_family, Fintype.prod_option, Ari_102.PolynomialEliminationData.indicator_eq_zero_of_not h_loc_2816]

lemma permuted_relation_count_bound (hA : ∀ s side, 𝓦.EtaleSolution _ (A row s side))
    (h : ∀ s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (block_corner_index row side p.1) p.2) θ))
    (hc : 8 * c ≤ z) (cl : Fin 4 → ℕ → Λ) (st : Fin z → Bool ⊕ Bool) (ok : Prop) :
    projection_height_condition (U := Bool × Fin z) (52 * c + 4) (conditional_height_data ψ c cl st ok) (chain_label_condition row c (o097893 (row_state_condition row c st)) cl)
      (in_row_window c (o097893 (row_state_condition row c st))) (differential_height_family A row c cl st ok) := by
  refine ⟨fun v j => ?_, (sum_le_card_nsmul _ _ (13 * c + 1) fun v _ => ?_).trans (by simp; omega),
    fun x => exists_residual_independence_assignment h hc ok⟩
  · rcases j with _ | j
    · by_cases h_loc_2816 : ok
      exacts [𝓦.algebraic_relation_of_cofinite_specializations _ (.inr (Ari_102.PolynomialEliminationData.indicator_eq_one_of_true h_loc_2816)), 𝓦.algebraic_relation_of_cofinite_specializations _ (.inl (Ari_102.PolynomialEliminationData.indicator_eq_zero_of_not h_loc_2816))]
    · unfold differential_height_family row_height_data
      by_cases hq : (v = 0 ∨ v = 2) ∧ (j : ℕ) < c
      · simp only [Option.elim_some, if_pos hq]
        exact EtaleSubstitutionSystem.comp (hA _ _) _
      · simp only [Option.elim_some, if_neg hq]
        exact 𝓦.algebraic_relation_of_cofinite_specializations 1 (.inr rfl)
  · have h1 : o097893 (in_row_window (z := z) c (o097893 (row_state_condition row c st)) v) ≤ 12 * c := by
      rw [count_prod_eq_sum, Fintype.sum_bool]
      refine (add_le_add (bounded_lift_relation_mono fun p h => h.2) (bounded_lift_relation_mono fun p h => h.2)).trans ?_
      have := row_state_size_le_eight_mul (row := row) (st := st) (by omega : c ≤ z)
      simp only [Bool.cond_true, Bool.cond_false, prime_index_count_eq_card, Fin.card_filter_val_lt] at this ⊢
      omega
    have h2 : o097893 (fun j => differential_height_family A row c cl st ok v j ≠ 1) ≤ c + 1 := by
      rw [count_eq_sum_indicator, Fintype.sum_option]
      refine (add_le_add (by split_ifs <;> simp : _ ≤ 1) ((sum_le_sum fun j _ => ?_).trans
        (sum_constant_below_cutoff (by omega : c ≤ z) 1).le)).trans (by omega)
      split_ifs with h1 h2 <;> simp
      exact h1 (funext fun w => if_neg fun hq => h2 hq.2)
    omega

lemma filtered_action_indicator_bound (κ : Fin z → BoundedLieFiltration) : ∏ j : Fin z, filtration_height_data (fun s => ψ s (indexed_coordinate_value cl j x)) (j < c) (κ j) =
    conditional_height_data ψ c cl (fun j => exists_bounded_projection_code (κ j)) (∀ j : Fin z, filtered_action_condition (j < c) (κ j)) x := by
  simp only [filtration_height_data, conditional_height_data, prod_mul_distrib, prod_indicator_eq_indicator_forall]

end
end Ari_102.PolynomialEliminationData.dedekind_bound_1.DirectionalValuationData

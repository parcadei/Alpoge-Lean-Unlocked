module

public import P.ControlledDifferential_M72641

@[expose] public section

namespace Ari_102.PolynomialEliminationData.complex_pair_condition
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aeval_zero_of_universal_vanishing

section prime_degree_bounds_map_cast_int_matrix
variable {I G N A B T V : Type} {ac : I → Prop}

lemma reindex_active_fibers (σ : I → I) (p : I → G) (k : I → N) {fa : G → N → Prop} {transformed_chart_value : G → N → F} {tg : G → N → T}
    {eigenvalue_valuation_eq_of_integral_left_mul : G → N → V} (ha : ∀ g n, fa g n ↔ ∃ i, ac i ∧ p i = g ∧ k i = n)
    (hσ : ∀ i, ac i → ac (σ i) ∧ p (σ i) = p i ∧ transformed_chart_value (p i) (k i) ≠ transformed_chart_value (p i) (k (σ i)))
    (ht : ∀ i j, ac i → ac j → p i = p j → (tg (p i) (k i) = tg (p i) (k j) ↔ j = i ∨ j = σ i)) :
    (∀ g, tagged_family_compatible (fa g) (transformed_chart_value g) (tg g) (eigenvalue_valuation_eq_of_integral_left_mul g)) ↔ ∀ i, ac i → eigenvalue_valuation_eq_of_integral_left_mul (p i) (k i) = eigenvalue_valuation_eq_of_integral_left_mul (p i) (k (σ i)) := by
  constructor
  · intro H i hi
    obtain ⟨n, hn, e, r, v, -⟩ := H (p i) (k i) ((ha _ _).2 ⟨i, hi, rfl, rfl⟩)
    obtain ⟨j, hj, pj, rfl⟩ := (ha _ _).1 hn
    rcases (ht i j hi hj pj.symm).1 e with rfl | rfl
    exacts [absurd rfl r, v]
  · intro H g n hn
    obtain ⟨i, hi, rfl, rfl⟩ := (ha _ _).1 hn
    obtain ⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := hσ i hi
    refine ⟨k (σ i), (ha _ _).2 ⟨_, s1, s2, rfl⟩, (ht i _ hi s1 s2.symm).2 (.inr rfl), mul_vec_eq_zero_of_det_ne_zero, H i hi, fun n hn e => ?_⟩
    obtain ⟨j, hj, pj, rfl⟩ := (ha _ _).1 hn
    exact ((ht i j hi hj pj.symm).1 e).imp (congrArg k) (congrArg k)

lemma fiber_indicator_sum_comparison (p : I → G) (mem_level_three_of_related : I → A) (analytic_growth_bound_of_local_estimates : I → B) {fa : G → A → F} {fb : G → B → F} {ta : G → A → T}
    {tb : G → B → T} {va : G → A → V} {vb : G → B → V}
    (ha : ∀ g n, fa g n = 1 ↔ ∃ i, ac i ∧ p i = g ∧ mem_level_three_of_related i = n)
    (hb : ∀ g n, fb g n = 1 ↔ ∃ i, ac i ∧ p i = g ∧ analytic_growth_bound_of_local_estimates i = n)
    (ht : ∀ i, ac i → tb (p i) (analytic_growth_bound_of_local_estimates i) = ta (p i) (mem_level_three_of_related i))
    (hi : ∀ i j, ac i → ac j → p i = p j → ta (p i) (mem_level_three_of_related i) = ta (p j) (mem_level_three_of_related j) → i = j) :
    (∀ g, tagged_family_compatible (fun n => Sum.elim (fa g) (fb g) n = 1) (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim (ta g) (tb g))
      (Sum.elim (va g) (vb g))) ↔ ∀ i, ac i → va (p i) (mem_level_three_of_related i) = vb (p i) (analytic_growth_bound_of_local_estimates i) := by
  have tag : ∀ i j, ac i → ac j → p i = p j → (ta (p i) (mem_level_three_of_related i) = ta (p j) (mem_level_three_of_related j) ↔ j = i) :=
    fun i j a b e => ⟨fun t => (hi i j a b e t).symm, by rintro rfl; rfl⟩
  refine (reindex_active_fibers (ac := Sum.elim ac ac) Sum.swap (Sum.elim p p) (Sum.map mem_level_three_of_related analytic_growth_bound_of_local_estimates) ?_ ?_ ?_).trans ?_
  · rintro g (n | n)
    · simpa using ha g n
    · simpa using hb g n
  · rintro (i | i) a <;> simpa using a
  · rintro (i | i) (j | j) a b e <;> simp only [Sum.elim_inl, Sum.elim_inr] at a b e <;>
      have t := tag i j a b e <;> have inu_100 := ht i a <;> have affine_row_derivative := ht j b <;>
      simp only [← e] at t affine_row_derivative <;> simp [t, inu_100, affine_row_derivative]
  · simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Sum.swap_inl, Sum.swap_inr, Sum.map_inl, Sum.map_inr]
    exact ⟨fun h => h.1, fun h => ⟨h, fun i a => (h i a).symm⟩⟩
end prime_degree_bounds_map_cast_int_matrix

section mv
variable {I S V : Type} [Zero V] {ac : I → Prop} {ν : I → S} {v : I → V}

def aeval_preserves_congruence (ac : I → Prop) (ν : I → S) (v : I → V) (s : S) : V := if h : ∃ i, ac i ∧ ν i = s then v h.choose else 0

lemma eval_at_active_index (hν : ∀ i j, ac i → ac j → ν i = ν j → i = j) {i : I} (h : ac i) : aeval_preserves_congruence ac ν v (ν i) = v i := by
  have e : ∃ j, ac j ∧ ν j = ν i := ⟨i, h, rfl⟩
  rw [aeval_preserves_congruence, dite_eq_left e, hν _ _ e.choose_spec.1 h e.choose_spec.2]
lemma fiber_eval_eq_zero_of_empty {s : S} (h : ¬ ∃ i, ac i ∧ ν i = s) : aeval_preserves_congruence ac ν v s = 0 := dite_eq_right h
lemma masked_extension_iff (hν : ∀ i j, ac i → ac j → ν i = ν j → i = j) {u : S → V} : u = aeval_preserves_congruence ac ν v ↔
    (∀ i, ac i → u (ν i) = v i) ∧ ∀ s, (¬ ∃ i, ac i ∧ ν i = s) → u s = 0 := by
  refine ⟨?_, fun h => funext fun s => ?_⟩
  · rintro rfl
    exact ⟨fun i => eval_at_active_index hν, fun s => fiber_eval_eq_zero_of_empty⟩
  · by_cases e : ∃ i, ac i ∧ ν i = s
    · obtain ⟨i, a, rfl⟩ := e
      rw [eval_at_active_index hν a, h.1 i a]
    · rw [fiber_eval_eq_zero_of_empty e, h.2 s e]
lemma congruence_indicator_eq_one_iff {R : Type} {v : I → R → F} {r : R} (wed_100 : ∀ i, v i r = 1) (s : S) :
    aeval_preserves_congruence ac ν v s r = 1 ↔ ∃ i, ac i ∧ ν i = s := by
  unfold aeval_preserves_congruence
  split_ifs with h <;> simp [h, wed_100]
end mv

section bool_pair_map
variable {J PrimeAdicLiftingHypotheses Kv L : Type} {c : J → Bool ⊕ PrimeAdicLiftingHypotheses → F} {i j : J}

abbrev AdmissibleSubobjectAction (c : J → Bool ⊕ PrimeAdicLiftingHypotheses → F) (i : J) : Prop := c i (.inl true) = 1
abbrev coeff_inl_false (c : J → Bool ⊕ PrimeAdicLiftingHypotheses → F) (i : J) : F := c i (.inl false)
def subobject_of_weighted_submodule (c : J → Bool ⊕ PrimeAdicLiftingHypotheses → F) : J → J := (exi_104 c).choose
def algebraic_dependence_over_tower (c : J → Bool ⊕ PrimeAdicLiftingHypotheses → F) (i : J) : J := if coeff_inl_false c i = 0 then i else subobject_of_weighted_submodule c i
def lead [Zero L] (c : J → Bool ⊕ PrimeAdicLiftingHypotheses → F) (scaled_pair_sum : J → L) (i : J) : L := if AdmissibleSubobjectAction c i then scaled_pair_sum (algebraic_dependence_over_tower c i) else 0

lemma positive_trace_involution_of_lift (h : lifting_coefficient_condition c) : PositiveTraceInvolution c (subobject_of_weighted_submodule c) := (exi_104 c).choose_spec h
lemma paired_index_involutive (h : lifting_coefficient_condition c) (i : J) : subobject_of_weighted_submodule c (subobject_of_weighted_submodule c i) = i := (positive_trace_involution_of_lift h i).1
lemma compatible_rows_iff (h : lifting_coefficient_condition c) (a : AdmissibleSubobjectAction c i) : compatible_rows c i j ↔ j = i ∨ j = subobject_of_weighted_submodule c i := (((positive_trace_involution_of_lift h) i).2.2 a).2 j
lemma compatible_rows_of_admissible_action (h : lifting_coefficient_condition c) (a : AdmissibleSubobjectAction c i) : compatible_rows c i (subobject_of_weighted_submodule c i) := (compatible_rows_iff h a).2 (.inr rfl)
lemma admissible_action_weighted_submodule (h : lifting_coefficient_condition c) (a : AdmissibleSubobjectAction c i) : AdmissibleSubobjectAction c (subobject_of_weighted_submodule c i) := (compatible_rows_of_admissible_action h a).2.1
lemma indexed_coefficient_ne_partner (h : lifting_coefficient_condition c) (a : AdmissibleSubobjectAction c i) : coeff_inl_false c i ≠ coeff_inl_false c (subobject_of_weighted_submodule c i) := (((positive_trace_involution_of_lift h) i).2.2 a).1
lemma tower_index_alternative (i : J) : algebraic_dependence_over_tower c i = i ∨ algebraic_dependence_over_tower c i = subobject_of_weighted_submodule c i := by
  unfold algebraic_dependence_over_tower
  split_ifs <;> simp
lemma admissible_action_shift (h : lifting_coefficient_condition c) (a : AdmissibleSubobjectAction c i) : AdmissibleSubobjectAction c (algebraic_dependence_over_tower c i) := by
  rcases tower_index_alternative (c := c) i with e | e <;> rw [e]
  exacts [a, admissible_action_weighted_submodule h a]
lemma indexed_coeff_shift_eq_zero (h : lifting_coefficient_condition c) (a : AdmissibleSubobjectAction c i) : coeff_inl_false c (algebraic_dependence_over_tower c i) = 0 := by
  have := indexed_coefficient_ne_partner h a
  unfold algebraic_dependence_over_tower
  split_ifs with r
  · exact r
  · exact (by decide : ∀ x y : F, ¬ x = 0 → x ≠ y → y = 0) _ _ r this
lemma tower_invariant_of_admissible_action (h : lifting_coefficient_condition c) (a : AdmissibleSubobjectAction c i) : algebraic_dependence_over_tower c (subobject_of_weighted_submodule c i) = algebraic_dependence_over_tower c i := by
  have := indexed_coefficient_ne_partner h a
  unfold algebraic_dependence_over_tower
  rw [paired_index_involutive h]
  by_cases r : coeff_inl_false c i = 0
  · rw [ite_eq_left r, ite_eq_right fun e => this (r.trans e.symm)]
  · rw [ite_eq_right r, ite_eq_left ((by decide : ∀ x y : F, ¬ x = 0 → x ≠ y → y = 0) _ _ r this)]
lemma schur_entry_recursion (h : lifting_coefficient_condition c) (e : algebraic_dependence_over_tower c i = algebraic_dependence_over_tower c j) : j = i ∨ j = subobject_of_weighted_submodule c i := by
  rcases tower_index_alternative (c := c) i with a | a <;> rcases tower_index_alternative (c := c) j with b | b <;> rw [a, b] at e
  · exact .inl e.symm
  · exact .inr (by rw [e, paired_index_involutive h])
  · exact .inr e.symm
  · exact .inl (by rw [← paired_index_involutive h j, ← e, paired_index_involutive h])

lemma tagged_family_compatibility_iff {V : Type} (w : J → V) : tagged_family_compatible (AdmissibleSubobjectAction c) (coeff_inl_false c) (fun j k => c j (.inr k)) w ↔
    lifting_coefficient_condition c ∧ ∀ i, AdmissibleSubobjectAction c i → w i = w (subobject_of_weighted_submodule c i) := by
  by_cases h : lifting_coefficient_condition c
  · simp only [h, true_and]
    refine compatibility_iff_eq_on_active_indices (subobject_of_weighted_submodule c) fun i a => ⟨admissible_action_weighted_submodule h a, indexed_coefficient_ne_partner h a, fun k b => ?_⟩
    rw [← compatible_rows_iff h a, funext_iff]
    exact ⟨fun e => ⟨a, b, e⟩, fun m => m.2.2⟩
  · refine iff_of_false (fun H => h fun i a => ?_) fun H => h H.1
    obtain ⟨j, b, e, r, -, u⟩ := H i a
    exact ⟨j, ⟨a, b, congrFun e⟩, r, fun k m => u k m.2.1 (funext m.2.2)⟩
lemma reindex_right_coordinates (x : J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kv) → F) : IntegralFieldRealization x = algebraic_independent_of_adjoin_eq_top (lifting_coefficient_condition (fun j k => x (j, .inl k)) ∧
    ∀ i, AdmissibleSubobjectAction (fun j k => x (j, .inl k)) i →
      (fun k => x (i, .inr k)) = fun k => x (subobject_of_weighted_submodule (fun j k => x (j, .inl k)) i, .inr k)) :=
  (field_realization_eq_coordinates x).trans (indicator_congr (tagged_family_compatibility_iff (c := fun j k => x (j, .inl k)) fun j k => x (j, .inr k)))

lemma equivariant_coordinate_comparison {G X NormalizedWeightCoordinates V : Type} [Zero L] (h : lifting_coefficient_condition c) (p : J → G) (k : J → NormalizedWeightCoordinates) (scaled_pair_sum : J → L) {fb : G → F × NormalizedWeightCoordinates → F}
    {ta : G → X → L} {tb : G → F × NormalizedWeightCoordinates → L} {va : G → X → V} {vb : G → F × NormalizedWeightCoordinates → V}
    (hb : ∀ g n, fb g n = 1 ↔ ∃ i, AdmissibleSubobjectAction c i ∧ p i = g ∧ (coeff_inl_false c i, k i) = n)
    (hp : ∀ i, AdmissibleSubobjectAction c i → p (subobject_of_weighted_submodule c i) = p i) (ht : ∀ i, AdmissibleSubobjectAction c i → tb (p i) (coeff_inl_false c i, k i) = lead c scaled_pair_sum i)
    (hi : ∀ i j, AdmissibleSubobjectAction c i → AdmissibleSubobjectAction c j → p i = p j → coeff_inl_false c i = coeff_inl_false c j → scaled_pair_sum i = scaled_pair_sum j → i = j) :
    (∀ g, tagged_family_compatible (fun n => Sum.elim (fun _ => 0) (fb g) n = 1) (Sum.elim (fun _ => 0) Prod.fst) (Sum.elim (ta g) (tb g))
      (Sum.elim (va g) (vb g))) ↔
    ∀ i, AdmissibleSubobjectAction c i → vb (p i) (coeff_inl_false c i, k i) = vb (p (subobject_of_weighted_submodule c i)) (coeff_inl_false c (subobject_of_weighted_submodule c i), k (subobject_of_weighted_submodule c i)) := by
  have pl : ∀ i, AdmissibleSubobjectAction c i → p (algebraic_dependence_over_tower c i) = p i := fun i a => by
    rcases tower_index_alternative (c := c) i with e | e <;> rw [e]
    exact hp i a
  refine (reindex_active_fibers (subobject_of_weighted_submodule c) p (fun i => .inr (coeff_inl_false c i, k i)) ?_ (fun i a => ⟨admissible_action_weighted_submodule h a, hp i a, indexed_coefficient_ne_partner h a⟩) ?_).trans
    (forall₂_congr fun i a => by rw [hp i a]; rfl)
  · rintro g (n | n)
    · simp
    · simpa only [Sum.elim_inr, Sum.inr.injEq] using hb g n
  · intro i j a b e
    have affine_row_derivative := ht j b
    rw [← e] at affine_row_derivative
    simp only [Sum.elim_inr, ht i a, affine_row_derivative, lead, ite_eq_left a, ite_eq_left b]
    refine ⟨fun t => schur_entry_recursion h (hi _ _ (admissible_action_shift h a) (admissible_action_shift h b) ?_ ?_ t), ?_⟩
    · rw [pl i a, pl j b, e]
    · rw [indexed_coeff_shift_eq_zero h a, indexed_coeff_shift_eq_zero h b]
    · rintro (rfl | rfl)
      exacts [rfl, by rw [tower_invariant_of_admissible_action h a]]
end bool_pair_map

end
end Ari_102.PolynomialEliminationData.complex_pair_condition

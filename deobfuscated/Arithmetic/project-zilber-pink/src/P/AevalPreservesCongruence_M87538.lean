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
    obtain ⟨n, fn, first_factor_relation_of_product, weighted_product_pos_and_bound, valuation_nat_cast_eq_one_of_ne_zero, -⟩ := H (p i) (k i) ((ha _ _).2 ⟨i, hi, rfl, rfl⟩)
    obtain ⟨j, hj, pj, rfl⟩ := (ha _ _).1 fn
    rcases (ht i j hi hj pj.symm).1 first_factor_relation_of_product with rfl | rfl
    · exact absurd rfl weighted_product_pos_and_bound
    · exact valuation_nat_cast_eq_one_of_ne_zero
  · intro H g n fn
    obtain ⟨i, hi, rfl, rfl⟩ := (ha g n).1 fn
    obtain ⟨hs, zero_free_polydisc_iff_ring_bifiltration, derivation_residue_set⟩ := hσ i hi
    refine ⟨k (σ i), (ha _ _).2 ⟨σ i, hs, zero_free_polydisc_iff_ring_bifiltration, rfl⟩, (ht i (σ i) hi hs zero_free_polydisc_iff_ring_bifiltration.symm).2 (Or.inr rfl), derivation_residue_set, H i hi,
      ?_⟩
    intro m exists_valuation_comparison_family e
    obtain ⟨j, hj, pj, rfl⟩ := (ha _ _).1 exists_valuation_comparison_family
    rcases (ht i j hi hj pj.symm).1 e with rfl | rfl <;> simp

lemma fiber_indicator_sum_comparison (p : I → G) (mem_level_three_of_related : I → A) (analytic_growth_bound_of_local_estimates : I → B) {fa : G → A → F} {fb : G → B → F} {ta : G → A → T}
    {tb : G → B → T} {va : G → A → V} {vb : G → B → V}
    (ha : ∀ g n, fa g n = 1 ↔ ∃ i, ac i ∧ p i = g ∧ mem_level_three_of_related i = n)
    (hb : ∀ g n, fb g n = 1 ↔ ∃ i, ac i ∧ p i = g ∧ analytic_growth_bound_of_local_estimates i = n)
    (ht : ∀ i, ac i → tb (p i) (analytic_growth_bound_of_local_estimates i) = ta (p i) (mem_level_three_of_related i))
    (hi : ∀ i j, ac i → ac j → p i = p j → ta (p i) (mem_level_three_of_related i) = ta (p j) (mem_level_three_of_related j) → i = j) :
    (∀ g, tagged_family_compatible (fun n => Sum.elim (fa g) (fb g) n = 1) (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim (ta g) (tb g))
      (Sum.elim (va g) (vb g))) ↔ ∀ i, ac i → va (p i) (mem_level_three_of_related i) = vb (p i) (analytic_growth_bound_of_local_estimates i) := by
  have key : ∀ i j, ac i → ac j → p i = p j → (ta (p i) (mem_level_three_of_related i) = ta (p i) (mem_level_three_of_related j) ↔ j = i) :=
    fun i j hi' hj h_arg_12480 => ⟨fun e => (hi i j hi' hj h_arg_12480 (by rw [← h_arg_12480]; exact e)).symm, by rintro rfl; rfl⟩
  have h_loc_3882 : ∀ i j, ac j → p i = p j → tb (p i) (analytic_growth_bound_of_local_estimates j) = ta (p i) (mem_level_three_of_related j) := fun i j hj h_arg_12480 => by
    rw [h_arg_12480]; exact ht j hj
  refine (reindex_active_fibers (ac := Sum.elim ac ac) Sum.swap (Sum.elim p p) (Sum.map mem_level_three_of_related analytic_growth_bound_of_local_estimates)
    (fa := fun g n => Sum.elim (fa g) (fb g) n = 1) (transformed_chart_value := fun _ => Sum.elim (fun _ => 0) fun _ => 1)
    (tg := fun g => Sum.elim (ta g) (tb g)) (eigenvalue_valuation_eq_of_integral_left_mul := fun g => Sum.elim (va g) (vb g)) ?_ ?_ ?_).trans ?_
  · rintro g (n | n) <;> simp [ha, hb]
  · rintro (i | i) hi' <;> simp_all
  · rintro (i | i) (j | j) hi' hj h_arg_12480 <;> simp only [Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr,
      Sum.swap_inl, Sum.swap_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false, false_or] at hi' hj h_arg_12480 ⊢
    · exact key i j hi' hj h_arg_12480
    · rw [h_loc_3882 i j hj h_arg_12480]; exact key i j hi' hj h_arg_12480
    · rw [h_loc_3882 i i hi' rfl]; exact key i j hi' hj h_arg_12480
    · rw [h_loc_3882 i i hi' rfl, h_loc_3882 i j hj h_arg_12480]; exact key i j hi' hj h_arg_12480
  · simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr, Sum.swap_inl, Sum.swap_inr]
    exact ⟨fun H => H.1, fun H => ⟨H, fun i hi' => (H i hi').symm⟩⟩
end prime_degree_bounds_map_cast_int_matrix

section mv
variable {I S V : Type} [Zero V] {ac : I → Prop} {ν : I → S} {v : I → V}

def aeval_preserves_congruence (ac : I → Prop) (ν : I → S) (v : I → V) (s : S) : V := if h : ∃ i, ac i ∧ ν i = s then v h.choose else 0

lemma eval_at_active_index (hν : ∀ i j, ac i → ac j → ν i = ν j → i = j) {i : I} (h : ac i) : aeval_preserves_congruence ac ν v (ν i) = v i := by
  unfold aeval_preserves_congruence
  split_ifs with e
  · exact congrArg v (hν _ _ e.choose_spec.1 h e.choose_spec.2)
  · exact absurd ⟨i, h, rfl⟩ e
lemma fiber_eval_eq_zero_of_empty {s : S} (h : ¬ ∃ i, ac i ∧ ν i = s) : aeval_preserves_congruence ac ν v s = 0 := by
  simp [aeval_preserves_congruence, h]
lemma masked_extension_iff (hν : ∀ i j, ac i → ac j → ν i = ν j → i = j) {u : S → V} : u = aeval_preserves_congruence ac ν v ↔
    (∀ i, ac i → u (ν i) = v i) ∧ ∀ s, (¬ ∃ i, ac i ∧ ν i = s) → u s = 0 := by
  constructor
  · rintro rfl; exact ⟨fun i hi => eval_at_active_index hν hi, fun s hs => fiber_eval_eq_zero_of_empty hs⟩
  · rintro ⟨h1, h2⟩
    funext s
    by_cases hs : ∃ i, ac i ∧ ν i = s
    · obtain ⟨i, hi, rfl⟩ := hs
      rw [h1 i hi, eval_at_active_index hν hi]
    · rw [h2 s hs, fiber_eval_eq_zero_of_empty hs]
lemma congruence_indicator_eq_one_iff {R : Type} {v : I → R → F} {r : R} (wed_100 : ∀ i, v i r = 1) (s : S) :
    aeval_preserves_congruence ac ν v s r = 1 ↔ ∃ i, ac i ∧ ν i = s := by
  unfold aeval_preserves_congruence; split_ifs with hs <;> simp [wed_100, hs]
end mv

section bool_pair_map
variable {J PrimeAdicLiftingHypotheses Kv L : Type} {c : J → Bool ⊕ PrimeAdicLiftingHypotheses → F} {i j : J}

abbrev AdmissibleSubobjectAction (c : J → Bool ⊕ PrimeAdicLiftingHypotheses → F) (i : J) : Prop := c i (.inl true) = 1
abbrev coeff_inl_false (c : J → Bool ⊕ PrimeAdicLiftingHypotheses → F) (i : J) : F := c i (.inl false)
def subobject_of_weighted_submodule (c : J → Bool ⊕ PrimeAdicLiftingHypotheses → F) : J → J := (exi_104 c).choose
def algebraic_dependence_over_tower (c : J → Bool ⊕ PrimeAdicLiftingHypotheses → F) (i : J) : J := if coeff_inl_false c i = 0 then i else subobject_of_weighted_submodule c i
def lead [Zero L] (c : J → Bool ⊕ PrimeAdicLiftingHypotheses → F) (scaled_pair_sum : J → L) (i : J) : L := if AdmissibleSubobjectAction c i then scaled_pair_sum (algebraic_dependence_over_tower c i) else 0

private lemma eq_zero_of_ne_nonzero {x y : F} (hx : ¬ x = 0) (h : x ≠ y) : y = 0 := by
  revert x y; decide

lemma positive_trace_involution_of_lift (h : lifting_coefficient_condition c) : PositiveTraceInvolution c (subobject_of_weighted_submodule c) := (exi_104 c).choose_spec h
lemma paired_index_involutive (h : lifting_coefficient_condition c) (i : J) : subobject_of_weighted_submodule c (subobject_of_weighted_submodule c i) = i := ((positive_trace_involution_of_lift h) i).1
lemma compatible_rows_iff (h : lifting_coefficient_condition c) (a : AdmissibleSubobjectAction c i) : compatible_rows c i j ↔ j = i ∨ j = subobject_of_weighted_submodule c i := (((positive_trace_involution_of_lift h) i).2.2 a).2 j
lemma compatible_rows_of_admissible_action (h : lifting_coefficient_condition c) (a : AdmissibleSubobjectAction c i) : compatible_rows c i (subobject_of_weighted_submodule c i) := (compatible_rows_iff h a).2 (Or.inr rfl)
lemma admissible_action_weighted_submodule (h : lifting_coefficient_condition c) (a : AdmissibleSubobjectAction c i) : AdmissibleSubobjectAction c (subobject_of_weighted_submodule c i) := (compatible_rows_of_admissible_action h a).2.1
lemma indexed_coefficient_ne_partner (h : lifting_coefficient_condition c) (a : AdmissibleSubobjectAction c i) : coeff_inl_false c i ≠ coeff_inl_false c (subobject_of_weighted_submodule c i) := (((positive_trace_involution_of_lift h) i).2.2 a).1
lemma tower_index_alternative (i : J) : algebraic_dependence_over_tower c i = i ∨ algebraic_dependence_over_tower c i = subobject_of_weighted_submodule c i := by
  unfold algebraic_dependence_over_tower; split_ifs <;> simp
lemma admissible_action_shift (h : lifting_coefficient_condition c) (a : AdmissibleSubobjectAction c i) : AdmissibleSubobjectAction c (algebraic_dependence_over_tower c i) := by
  rcases tower_index_alternative (c := c) i with e | e <;> rw [e]; exacts [a, admissible_action_weighted_submodule h a]
lemma indexed_coeff_shift_eq_zero (h : lifting_coefficient_condition c) (a : AdmissibleSubobjectAction c i) : coeff_inl_false c (algebraic_dependence_over_tower c i) = 0 := by
  unfold algebraic_dependence_over_tower; split_ifs with h0; exacts [h0, eq_zero_of_ne_nonzero h0 (indexed_coefficient_ne_partner h a)]
lemma tower_invariant_of_admissible_action (h : lifting_coefficient_condition c) (a : AdmissibleSubobjectAction c i) : algebraic_dependence_over_tower c (subobject_of_weighted_submodule c i) = algebraic_dependence_over_tower c i := by
  have r := indexed_coefficient_ne_partner h a
  unfold algebraic_dependence_over_tower
  split_ifs with h1 h2 h2
  · exact absurd (h2.trans h1.symm) r
  · rfl
  · exact paired_index_involutive h i
  · exact absurd (eq_zero_of_ne_nonzero h2 r) h1
lemma schur_entry_recursion (h : lifting_coefficient_condition c) (e : algebraic_dependence_over_tower c i = algebraic_dependence_over_tower c j) : j = i ∨ j = subobject_of_weighted_submodule c i := by
  rcases tower_index_alternative (c := c) i with embed_doubled_index | embed_doubled_index <;> rcases tower_index_alternative (c := c) j with period_pairing_sequence | period_pairing_sequence <;>
    rw [embed_doubled_index, period_pairing_sequence] at e
  · exact Or.inl e.symm
  · exact Or.inr (by rw [e, paired_index_involutive h])
  · exact Or.inr e.symm
  · exact Or.inl (by rw [← paired_index_involutive h i, e, paired_index_involutive h])

lemma tagged_family_compatibility_iff {V : Type} (w : J → V) : tagged_family_compatible (AdmissibleSubobjectAction c) (coeff_inl_false c) (fun j k => c j (.inr k)) w ↔
    lifting_coefficient_condition c ∧ ∀ i, AdmissibleSubobjectAction c i → w i = w (subobject_of_weighted_submodule c i) := by
  by_cases h : lifting_coefficient_condition c
  · rw [compatibility_iff_eq_on_active_indices (transformed_chart_value := coeff_inl_false c) (tg := fun j k => c j (.inr k)) (subobject_of_weighted_submodule c)
      fun i a => ⟨admissible_action_weighted_submodule h a, indexed_coefficient_ne_partner h a, fun k ack_lower_bounds => ?_⟩]
    · simp [h]
    · rw [← compatible_rows_iff h a, compatible_rows, funext_iff]
      exact ⟨fun e => ⟨a, ack_lower_bounds, e⟩, fun m => m.2.2⟩
  · refine iff_of_false (fun H => h fun i a => ?_) fun H => h H.1
    obtain ⟨j, eval_tensor_polynomial, affine_row_derivative, rj, -, u⟩ := H i a
    exact ⟨j, ⟨a, eval_tensor_polynomial, congrFun affine_row_derivative⟩, rj, fun k m => u k m.2.1 (funext m.2.2)⟩
lemma reindex_right_coordinates (x : J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kv) → F) : IntegralFieldRealization x = algebraic_independent_of_adjoin_eq_top (lifting_coefficient_condition (fun j k => x (j, .inl k)) ∧
    ∀ i, AdmissibleSubobjectAction (fun j k => x (j, .inl k)) i →
      (fun k => x (i, .inr k)) = fun k => x (subobject_of_weighted_submodule (fun j k => x (j, .inl k)) i, .inr k)) := by
  rw [field_realization_eq_coordinates]
  exact indicator_congr (tagged_family_compatibility_iff (c := fun j k => x (j, .inl k)) _)

lemma equivariant_coordinate_comparison {G X NormalizedWeightCoordinates V : Type} [Zero L] (h : lifting_coefficient_condition c) (p : J → G) (k : J → NormalizedWeightCoordinates) (scaled_pair_sum : J → L) {fb : G → F × NormalizedWeightCoordinates → F}
    {ta : G → X → L} {tb : G → F × NormalizedWeightCoordinates → L} {va : G → X → V} {vb : G → F × NormalizedWeightCoordinates → V}
    (hb : ∀ g n, fb g n = 1 ↔ ∃ i, AdmissibleSubobjectAction c i ∧ p i = g ∧ (coeff_inl_false c i, k i) = n)
    (hp : ∀ i, AdmissibleSubobjectAction c i → p (subobject_of_weighted_submodule c i) = p i) (ht : ∀ i, AdmissibleSubobjectAction c i → tb (p i) (coeff_inl_false c i, k i) = lead c scaled_pair_sum i)
    (hi : ∀ i j, AdmissibleSubobjectAction c i → AdmissibleSubobjectAction c j → p i = p j → coeff_inl_false c i = coeff_inl_false c j → scaled_pair_sum i = scaled_pair_sum j → i = j) :
    (∀ g, tagged_family_compatible (fun n => Sum.elim (fun _ => 0) (fb g) n = 1) (Sum.elim (fun _ => 0) Prod.fst) (Sum.elim (ta g) (tb g))
      (Sum.elim (va g) (vb g))) ↔
    ∀ i, AdmissibleSubobjectAction c i → vb (p i) (coeff_inl_false c i, k i) = vb (p (subobject_of_weighted_submodule c i)) (coeff_inl_false c (subobject_of_weighted_submodule c i), k (subobject_of_weighted_submodule c i)) := by
  have h_loc_5516 : ∀ i, AdmissibleSubobjectAction c i → p (algebraic_dependence_over_tower c i) = p i := fun i a => by
    rcases tower_index_alternative (c := c) i with e | e <;> rw [e]
    exact hp i a
  have h_loc_3882 : ∀ i j, AdmissibleSubobjectAction c j → p i = p j → tb (p i) (coeff_inl_false c j, k j) = scaled_pair_sum (algebraic_dependence_over_tower c j) := fun i j eval_tensor_polynomial h_arg_12480 => by
    rw [h_arg_12480, ht j eval_tensor_polynomial]
    simp [lead, eval_tensor_polynomial]
  refine (reindex_active_fibers (ac := AdmissibleSubobjectAction c) (subobject_of_weighted_submodule c) p (fun i => Sum.inr (coeff_inl_false c i, k i))
    (fa := fun g n => Sum.elim (fun _ => 0) (fb g) n = 1) (transformed_chart_value := fun _ => Sum.elim (fun _ => 0) Prod.fst)
    (tg := fun g => Sum.elim (ta g) (tb g)) (eigenvalue_valuation_eq_of_integral_left_mul := fun g => Sum.elim (va g) (vb g)) ?_
    (fun i a => ⟨admissible_action_weighted_submodule h a, hp i a, by simpa using indexed_coefficient_ne_partner h a⟩) ?_).trans ?_
  · rintro g (n | n) <;> simp [hb]
  · intro i j a eval_tensor_polynomial h_arg_12480
    simp only [Sum.elim_inr]
    rw [h_loc_3882 i i a rfl, h_loc_3882 i j eval_tensor_polynomial h_arg_12480]
    constructor
    · intro e
      refine schur_entry_recursion h (hi _ _ (admissible_action_shift h a) (admissible_action_shift h eval_tensor_polynomial) ?_ ((indexed_coeff_shift_eq_zero h a).trans (indexed_coeff_shift_eq_zero h eval_tensor_polynomial).symm) e)
      rw [h_loc_5516 i a, h_loc_5516 j eval_tensor_polynomial, h_arg_12480]
    · rintro (rfl | rfl); exacts [rfl, congrArg scaled_pair_sum (tower_invariant_of_admissible_action h a).symm]
  · simp only [Sum.elim_inr]
    exact forall₂_congr fun i a => by rw [hp i a]
end bool_pair_map

end
end Ari_102.PolynomialEliminationData.complex_pair_condition

module

public import P.LogBoundByMinorCard_M38355

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteSelections
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀]
  {D : FiniteFamilyData B} (t : FiniteIndexData_1 D Z W) (T : Inv_100 B Z W V X) (T₀ : Inv_100 B Z₀ W₀ V X₀) (s : B → Finset Z₀)
  (H : Finset D.C) (i : D.C)

def valuation_bound_of_log_gap (ι : Z₀) :
    ∀ p, FinitelyIndexedTypes Z₀ W₀ X X₀ t → transformed_pair_mem (fun v => X v × X₀ v) (fun _ : Q D => characteristic_locus Z₀ W₀ t) p → ℚ :=
  local_configuration_factor t (PolynomialTraceRealization (insert i H)) (finite_constraint_condition (insert i H)) fun q z => if optional_coordinate_1 D q = some i then ι else z (faithful_killing_representation D q)

def rational_functions_take_values_comp_spec : (∀ p, transformed_pair_mem (fun v => X v × X₀ v) (fun _ : Q D => characteristic_locus Z₀ W₀ t) p) → ℚ :=
  power_series_lift_of_generators (fun h : FinitelyIndexedTypes Z₀ W₀ X X₀ t × Z₀ => wt t T T₀ s h.1) fun p h => valuation_bound_of_log_gap t H i h.2 p h.1

def drop (b : B) (ι : Z₀) : B → Finset Z₀ := Function.update s b ((s b).erase ι)

def only (b : B) (ι : Z₀) (b' : B) : Option Z₀ := if b' = b then some ι else none

def rational_configuration_weight (ι : Z₀) : (∀ p, transformed_pair_mem (fun v => X v × X₀ v) (fun _ : Q D => characteristic_locus Z₀ W₀ t) p) → ℚ :=
  power_series_lift_of_generators (wt t T T₀ (drop s (D.output_map i) ι)) (valuation_bound_of_log_gap t H i ι)

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [Fintype W₀] in
theorem weight_drop (b : B) (ι : Z₀) (h : FinitelyIndexedTypes Z₀ W₀ X X₀ t) :
    wt t T T₀ (drop s b ι) h = algebraic_independent_of_adjoin_eq_top (h.1.2.1 b ≠ ι) * wt t T T₀ s h := by
  rw [wt, wt, ← mul_assoc (algebraic_independent_of_adjoin_eq_top (_ ≠ ι)), ← indicator_and_1]
  congr 1
  refine indicator_congr ((Function.forall_update_iff s fun b' S => h.1.2.1 b' ∈ S).trans ?_)
  rw [mem_erase, and_assoc]
  refine and_congr_right fun _ => ⟨fun k b' => ?_, fun k => ⟨k b, fun b' _ => k b'⟩⟩
  by_cases e : b' = b
  exacts [e ▸ k.1, k.2 b' e]

omit [Fintype B] [DecidableEq B] in
theorem polynomial_trace_realization_insert {H : Finset D.C} {i : D.C} {q : Q D} :
    PolynomialTraceRealization (insert i H) q ↔ optional_coordinate_1 D q = some i ∨ PolynomialTraceRealization H q := by
  rw [PolynomialTraceRealization, PolynomialTraceRealization, constraint_insert_iff, or_assoc]

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem right_coordinate_of_unrelated_index (ι : Z₀) {q : Q D} (hq : optional_coordinate_1 D q ≠ some i) (h : FinitelyIndexedTypes Z₀ W₀ X X₀ t) (x : characteristic_locus Z₀ W₀ t) :
    valuation_bound_of_log_gap t H i ι (.inr q) h x = local_configuration_factor t (PolynomialTraceRealization H) (finite_constraint_condition H) (fun q z => z (faithful_killing_representation D q)) (.inr q) h x := by
  simp only [valuation_bound_of_log_gap, local_configuration_factor, polynomial_trace_realization_insert, constraint_insert_iff, hq, false_or, ite_false]

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem trace_coordinate_indicator (ι : Z₀) {q : Q D} (hq : optional_coordinate_1 D q = some i) (h : FinitelyIndexedTypes Z₀ W₀ X X₀ t) (x : characteristic_locus Z₀ W₀ t) :
    valuation_bound_of_log_gap t H i ι (.inr q) h x = algebraic_independent_of_adjoin_eq_top (q.isLeft → x.1.2 = h.1.2.2 (faithful_killing_representation D q)) * algebraic_independent_of_adjoin_eq_top (x.1.1 = ι) *
      (post t q (bound_index t q (h.2 ι)) x.2.2 * algebraic_independent_of_adjoin_eq_top (∀ ι', ι' ≠ ι → x.2.1 ι' = bound_index t q (h.2 ι'))) := by
  simp only [valuation_bound_of_log_gap, local_configuration_factor, gen, relation_generator_set, polynomial_trace_realization_insert, constraint_insert_iff, hq, true_or, ite_true, slice_bound_eq_post t trivial,
    forall_true_left]

variable {ε γ₀ : ℝ} (hD : D.Num_100 ε γ₀)
include hD

theorem evaluation_eq_insert_add_sum : rational_functions_take_values_comp_spec t T T₀ s H i = configuration_weight t T T₀ s (insert i H) + ∑ ι, rational_configuration_weight t T T₀ s H i ι := by
  funext x
  simp only [rational_functions_take_values_comp_spec, configuration_weight, rational_configuration_weight, power_series_lift_of_generators, Fintype.sum_prod_type (α₂ := Z₀), Pi.add_apply, Finset.sum_apply, weight_drop]
  rw [sum_comm (γ := Z₀), ← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  have right : ∀ p, local_configuration_factor t (PolynomialTraceRealization (insert i H)) (finite_constraint_condition (insert i H)) (fun q z => z (faithful_killing_representation D q)) p h (x p) =
      valuation_bound_of_log_gap t H i (h.1.2.1 (D.output_map i)) p h (x p) := by
    rintro (v | q)
    · rfl
    · by_cases hq : optional_coordinate_1 D q = some i <;> simp only [valuation_bound_of_log_gap, local_configuration_factor, hq, ite_true, ite_false]
      rw [optional_coordinate_output_eq hD hq]
  simp only [right]
  rw [← sum_indicator_mul (h.1.2.1 (D.output_map i)) fun ι => wt t T T₀ s h * ∏ p, valuation_bound_of_log_gap t H i ι p h (x p),
    ← sum_add_distrib]
  refine sum_congr rfl fun ι _ => ?_
  by_cases e : h.1.2.1 (D.output_map i) = ι <;> simp [e]

variable {H i} (hi : i ∉ H)
include hi

omit [Fintype B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem left_coordinate_indicator {q : Q D} (hq : optional_coordinate_1 D q = some i) (h : FinitelyIndexedTypes Z₀ W₀ X X₀ t) (x : characteristic_locus Z₀ W₀ t) :
    local_configuration_factor t (PolynomialTraceRealization H) (finite_constraint_condition H) (fun q z => z (faithful_killing_representation D q)) (.inr q) h x =
      algebraic_independent_of_adjoin_eq_top (q.isLeft → x.1.2 = h.1.2.2 (faithful_killing_representation D q)) * algebraic_independent_of_adjoin_eq_top (x.2.1 = fun ι => bound_index t q (h.2 ι)) := by
  simp only [local_configuration_factor, gen, relation_generator_eq_indicator t (not_constraint_of_coordinate_not_mem hi hq), not_trace_of_coord_not_mem hD hi hq, IsEmpty.forall_iff,
    indicator_true, mul_one]

theorem based_comparison_evaluation [Nonempty Z₀] :
    BasedComparisonFamily (rational_functions_take_values_comp_spec t T T₀ s H i) (exists_bounded_integer_kernel_generators (configuration_weight t T T₀ s H) (int_100 Z₀ (sum_filtered_indices V fun q => optional_coordinate_1 D q = some i))) := by
  rw [configuration_weight, int_100, product_block_expansion]
  refine based_comparison_reindex (Equiv.refl _) (fun _ => (mul_one _).symm) ?_
  rintro (v | q)
  · exact Loc.loc_of_precomp (fun x => (x, Classical.arbitrary _)) fun h _ x => by simp [valuation_bound_of_log_gap, local_configuration_factor]
  by_cases hq : optional_coordinate_1 D q = some i
  · refine Loc.pol_100 (fun (x : characteristic_locus Z₀ W₀ t) k => post t q k x.2.2)
      (fun x k => ((x.1, Function.update x.2.1 x.1.1 k, x.2.2), x.1.1)) fun h _ x => ?_
    simp only [trace_coordinate_indicator t H i _ hq, left_coordinate_indicator t hD hi hq, Equiv.refl_apply, inr_mem_iff, hq,
      forall_true_left, indicator_update_eq_mul]
    by_cases e : x.1.1 = h.2
    · rw [← e, ← sum_delta_mul (bound_index t q (h.1.2 x.1.1)) fun k => post t q k x.2.2, sum_mul, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    · simp [e]
  · exact Loc.loc_of_precomp (fun x => (x, Classical.arbitrary _)) fun h _ x => by simp [right_coordinate_of_unrelated_index t H i _ hq, hq]

theorem based_comparison_drop (ι : Z₀) : BasedComparisonFamily (exists_bounded_integer_kernel_generators (rational_configuration_weight t T T₀ s H i ι) (eval2_pderiv_sum_smul_map t V ∅))
    (exists_bounded_integer_kernel_generators (eval2_pderiv_sum_smul_map t V {i}) (configuration_weight t T T₀ (drop s (D.output_map i) ι) H)) := by
  rw [rational_configuration_weight, eval2_pderiv_sum_smul_map, eval2_pderiv_sum_smul_map, configuration_weight, product_block_expansion, product_block_expansion]
  refine based_comparison_reindex (configuration_decomposition t fun _ => only (D.output_map i) ι) (fun h => ?_) ?_
  · rw [mul_one, one_mul, weight_drop, weight_drop]
    by_cases e : h.1.1.2.1 (D.output_map i) = ι
    · simp [configuration_decomposition, e]
    have key : ∀ b, ¬only (D.output_map i) ι b = some (h.1.1.2.1 b) := fun b => by
      rw [only]
      split_ifs with hb
      · exact fun k => e (hb ▸ (Option.some.inj k).symm)
      · simp
    simp only [wt, configuration_decomposition, transform_function_pair, Equiv.coe_fn_mk, key, ite_false]
  rintro (v | q)
  · exact Loc.loc_of_precomp (fun x => (x.2, x.1)) fun h _ x => by simp [valuation_bound_of_log_gap, local_configuration_factor, lattice_test_pairing, configuration_decomposition]
  by_cases hb : faithful_killing_representation D q = D.output_map i
  · refine Loc.subst (fun x : characteristic_locus Z₀ W₀ t × NatBoundIndex t × LatticeSpanningWitness t => algebraic_independent_of_adjoin_eq_top (optional_coordinate_1 D q = some i → x.1.1.1 = ι))
      (fun x => ((x.1.2.1 ι, x.1.2.2), x.1.1, Function.update x.1.2.1 ι x.2.1, x.1.2.2)) fun h hh x => ?_
    have hc : only (D.output_map i) ι (faithful_killing_representation D q) = some ι := ite_eq_left hb
    have hz : h.1.1.2.1 (faithful_killing_representation D q) ≠ ι := by
      rw [mul_one, weight_drop] at hh
      exact hb ▸ residual_independence_nonzero_consequence (left_ne_zero_of_mul hh)
    by_cases hq : optional_coordinate_1 D q = some i
    · simp only [trace_coordinate_indicator t H i _ hq, left_coordinate_indicator t hD hi hq, lattice_test_pairing, Sum.elim_inr, configuration_decomposition, Equiv.coe_fn_mk,
        transform_function_pair_fst, bound_index_update t _ _ q hc, hc, slice_eq_indicator_of_not t (not_finite_constraint_empty q),
        slice_bound_eq_post t (singleton_constraint_iff.2 hq), indicator_update_factor, hq, forall_true_left, Option.elim_some]
      ring
    · simp only [right_coordinate_of_unrelated_index t H i _ hq, local_configuration_factor, gen, lattice_test_pairing, Sum.elim_inr, configuration_decomposition, Equiv.coe_fn_mk,
        transform_function_pair_fst, bound_index_update t _ _ q hc, hc, slice_eq_indicator_of_not t (not_finite_constraint_empty q),
        slice_eq_indicator_of_not t (mt singleton_constraint_iff.1 hq), hq, IsEmpty.forall_iff, indicator_true, one_mul, Option.elim_some]
      rw [mul_left_comm, relation_generator_update t _ q hz fun ι => bound_index t q (h.1.2 ι), mul_assoc]
  · have hq : optional_coordinate_1 D q ≠ some i := mt (optional_coordinate_output_eq hD) hb
    have hc : only (D.output_map i) ι (faithful_killing_representation D q) = none := ite_eq_right hb
    refine Loc.loc_of_precomp (fun x => (x.2, x.1)) fun h _ x => ?_
    simp only [right_coordinate_of_unrelated_index t H i _ hq, local_configuration_factor, lattice_test_pairing, Sum.elim_inr, configuration_decomposition, Equiv.coe_fn_mk,
      transform_function_pair_fst, bound_index_transform_pair t _ _ q hc, hc, slice_eq_indicator_of_not t (not_finite_constraint_empty q),
      slice_eq_indicator_of_not t (mt singleton_constraint_iff.1 hq), Option.elim_none, mul_comm]

variable (F : Flat) (y : V → double_block_equiv) {U : ℝ}
  (hU : ∀ s, configuration_weight t T T₀ s H ≠ 0 → F.val (is_term_eval_section (configuration_weight t T T₀ s H) (D.extend_block_coordinates y)) ≤ U)
include hU

theorem evaluation_le_add_log_card [Nonempty Z₀] (h0 : rational_functions_take_values_comp_spec t T T₀ s H i ≠ 0) :
    F.val (is_term_eval_section (rational_functions_take_values_comp_spec t T T₀ s H i) (D.extend_block_coordinates y)) ≤
      U + witt_lift_binary_variable_weight (D.pos '' {a | D.partial_map a = some i}) * Real.log (Fintype.card Z₀) := by
  have hres := based_comparison_evaluation t T T₀ s hD hi
  have hN : configuration_weight t T T₀ s H ≠ 0 := fun h => hres.local_factor_congruence h0 (by rw [h]; exact funext fun _ => zero_mul _)
  refine (F.exists_residue_specialization hres _).trans ((F.mat_101 ..).trans (add_le_add (hU s hN) ?_))
  rw [residue_value_eq_image_weight_mul_log, witness_indices_eq_image]
  exact mul_le_mul_of_nonneg_right (optional_coordinate_weight_le hD i) (Real.log_natCast_nonneg _)

theorem drop_bound_sub_coarsening (ι : Z₀) (h0 : rational_configuration_weight t T T₀ s H i ι ≠ 0) :
    F.val (is_term_eval_section (rational_configuration_weight t T T₀ s H i ι) (D.extend_block_coordinates y)) ≤ U - t.etale_solution_of_coarsening i := by
  have hres := based_comparison_drop t T T₀ s hD hi ι
  have hN : configuration_weight t T T₀ (drop s (D.output_map i) ι) H ≠ 0 := fun h =>
    hres.local_factor_congruence (siegel_product_ne_zero h0 (coordinate_factor_empty_ne_zero t)) (by rw [h]; exact funext fun _ => mul_zero _)
  have h := (F.exists_residue_specialization hres (D.extend_block_coordinates y)).trans (F.mat_101 ..)
  rw [F.mul _ _ _ h0 (coordinate_factor_empty_ne_zero t)] at h
  linarith [hU _ hN, eval_section_le_extend_coordinates t F y, flat_bound_sub_coarsening t hD F y i]

theorem valuation_configuration_insert [Nonempty V] [Nonempty Z₀] {G : ℝ} (hG : Flat.half_support_integral (D.extend_block_coordinates y) ≤ G)
    (hs : G * Real.log (Fintype.card Z₀) ≤ t.etale_solution_of_coarsening i) (h0 : configuration_weight t T T₀ s (insert i H) ≠ 0) :
    F.val (is_term_eval_section (configuration_weight t T T₀ s (insert i H)) (D.extend_block_coordinates y)) ≤
      U + witt_lift_binary_variable_weight (D.pos '' {a | D.partial_map a = some i}) * Real.log (Fintype.card Z₀) + G * Real.log 2 := by
  have hg : F.g (D.extend_block_coordinates y) ≤ G := (F.functional_le_half_support_integral _).trans hG
  have exh_100 := Real.log_natCast_nonneg (Fintype.card Z₀)
  have h_loc_5194 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have differential_eq : 0 ≤ G * Real.log 2 := mul_nonneg ((F.g_nonneg_1 _).trans hg) h_loc_5194.le
  have hV : 0 ≤ witt_lift_binary_variable_weight (D.pos '' {a | D.partial_map a = some i}) * Real.log (Fintype.card Z₀) :=
    mul_nonneg (bounded_set_functional_nonneg (Set.toFinite _).isBounded) exh_100
  set R := (-1 : ℚ) • ∑ ι, rational_configuration_weight t T T₀ s H i ι with hR
  have hsum : configuration_weight t T T₀ s (insert i H) = rational_functions_take_values_comp_spec t T T₀ s H i + R := by
    rw [evaluation_eq_insert_add_sum t T T₀ s H i hD, hR, neg_one_smul, add_neg_cancel_right]
  have h_le_2290 : R ≠ 0 → F.val (is_term_eval_section R (D.extend_block_coordinates y)) ≤ U := fun h => by
    have := F.bound_of_disjoint_prime_supports _ (D.extend_block_coordinates y) (drop_bound_sub_coarsening t T T₀ s hD hi F y hU) (right_ne_zero_of_smul h)
    rw [hR, F.smul (by norm_num)]
    linarith [mul_le_mul_of_nonneg_right hg exh_100]
  rw [hsum] at h0 ⊢
  by_cases hI : rational_functions_take_values_comp_spec t T T₀ s H i = 0
  · rw [hI, zero_add] at h0 ⊢
    linarith [h_le_2290 h0]
  have h_loc_2969 := evaluation_le_add_log_card t T T₀ s hD hi F y hU hI
  by_cases hlo_118 : R = 0
  · rw [hlo_118, add_zero]
    linarith
  have hunit : F.val (is_term_eval_section (finite_product_integrality (A := Bool) univ) (D.extend_block_coordinates y)) ≤ G * Real.log 2 := (div_le_iff₀ h_loc_5194).1 hg
  exact (F.add _ _ _ hI hlo_118 h0).trans (add_le_add (max_le h_loc_2969 (by linarith [h_le_2290 hlo_118])) hunit)

end Ari_102.FiniteConfigurations.FiniteSelections

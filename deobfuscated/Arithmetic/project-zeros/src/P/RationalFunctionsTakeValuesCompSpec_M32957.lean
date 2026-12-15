module

public import P.LogBoundByMinorCard_M38355

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteSelections
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀]
  [DecidableEq Z₀] [Fintype W₀] {D : FiniteFamilyData B} (t : FiniteIndexData_1 D Z W) (T : Inv_100 B Z W V X)
  (T₀ : Inv_100 B Z₀ W₀ V X₀) (s : B → Finset Z₀) (H : Finset D.C) (i : D.C)

def valuation_bound_of_log_gap (ι : Z₀) :
    ∀ p, FinitelyIndexedTypes Z₀ W₀ X X₀ t → transformed_pair_mem (fun v => X v × X₀ v) (fun _ : Q D => characteristic_locus Z₀ W₀ t) p → ℚ :=
  local_configuration_factor t (PolynomialTraceRealization (insert i H)) (finite_constraint_condition (insert i H)) fun q z => if optional_coordinate_1 D q = some i then ι else z
    (faithful_killing_representation D q)

def rational_functions_take_values_comp_spec : (∀ p, transformed_pair_mem (fun v => X v × X₀ v) (fun _ : Q D => characteristic_locus Z₀ W₀ t) p) → ℚ :=
  power_series_lift_of_generators (fun h : FinitelyIndexedTypes Z₀ W₀ X X₀ t × Z₀ => wt t T T₀ s h.1) fun p h => valuation_bound_of_log_gap t H i h.2 p h.1

def drop (b : B) (ι : Z₀) : B → Finset Z₀ := Function.update s b ((s b).erase ι)

def only (b : B) (ι : Z₀) (b' : B) : Option Z₀ := if b' = b then some ι else none

def rational_configuration_weight (ι : Z₀) : (∀ p, transformed_pair_mem (fun v => X v × X₀ v) (fun _ : Q D => characteristic_locus Z₀ W₀ t) p) → ℚ :=
  power_series_lift_of_generators (wt t T T₀ (drop s (D.output_map i) ι)) (valuation_bound_of_log_gap t H i ι)

omit [Fintype V][DecidableEq V][∀ v, Fintype (X v)][∀ v, Fintype (X₀ v)][Fintype Z₀][Fintype W₀] in
theorem weight_drop (b : B) (ι : Z₀) (h : FinitelyIndexedTypes Z₀ W₀ X X₀ t) :
    wt t T T₀ (drop s b ι) h = algebraic_independent_of_adjoin_eq_top (h.1.2.1 b ≠ ι) * wt t T T₀ s h := by
  simp only [wt, ← mul_assoc, ← indicator_and_1]
  congr 2
  refine indicator_congr ?_
  rw [drop, Function.forall_update_iff s fun b' S => h.1.2.1 b' ∈ S, mem_erase]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun b' => if e : b' = b then e ▸ h2 else h3 b' e⟩,
    fun ⟨h1, h2⟩ => ⟨⟨h1, h2 b⟩, fun b' _ => h2 b'⟩⟩

omit [Fintype B] [DecidableEq B] in
theorem polynomial_trace_realization_insert {H : Finset D.C} {i : D.C} {q : Q D} :
    PolynomialTraceRealization (insert i H) q ↔ optional_coordinate_1 D q = some i ∨ PolynomialTraceRealization H q := by
  rw [PolynomialTraceRealization, PolynomialTraceRealization, constraint_insert_iff, or_assoc]

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem right_coordinate_of_unrelated_index (ι : Z₀) {q : Q D} (hq : optional_coordinate_1 D q ≠ some i) (h : FinitelyIndexedTypes Z₀ W₀ X X₀ t)
    (x : characteristic_locus Z₀ W₀ t) :
    valuation_bound_of_log_gap t H i ι (.inr q) h x =
      local_configuration_factor t (PolynomialTraceRealization H) (finite_constraint_condition H) (fun q z => z (faithful_killing_representation D q)) (.inr q) h x := by
  simp [valuation_bound_of_log_gap, local_configuration_factor, polynomial_trace_realization_insert, constraint_insert_iff, hq]

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem trace_coordinate_indicator (ι : Z₀) {q : Q D} (hq : optional_coordinate_1 D q = some i) (h : FinitelyIndexedTypes Z₀ W₀ X X₀ t)
    (x : characteristic_locus Z₀ W₀ t) :
    valuation_bound_of_log_gap t H i ι (.inr q) h x = algebraic_independent_of_adjoin_eq_top (q.isLeft → x.1.2 = h.1.2.2 (faithful_killing_representation D q)) * algebraic_independent_of_adjoin_eq_top (x.1.1 = ι) *
      (post t q (bound_index t q (h.2 ι)) x.2.2 *
        algebraic_independent_of_adjoin_eq_top (∀ ι', ι' ≠ ι → x.2.1 ι' = bound_index t q (h.2 ι'))) := by
  simp [valuation_bound_of_log_gap, local_configuration_factor, gen, relation_generator_set, slice_bound_eq_post t (constraint_insert_iff.2 (.inl hq)), hq, polynomial_trace_realization_insert]

variable {ε γ₀ : ℝ} (hD : D.Num_100 ε γ₀)
include hD

theorem evaluation_eq_insert_add_sum : rational_functions_take_values_comp_spec t T T₀ s H i = configuration_weight t T T₀ s (insert i H) + ∑ ι, rational_configuration_weight t T T₀ s H i ι := by
  funext x
  simp only [rational_functions_take_values_comp_spec, configuration_weight, rational_configuration_weight, power_series_lift_of_generators, Pi.add_apply, Finset.sum_apply, weight_drop,
    Fintype.sum_prod_type (α₁ := FinitelyIndexedTypes Z₀ W₀ X X₀ t)]
  conv_rhs => rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  have hn : ∏ p, valuation_bound_of_log_gap t H i (h.1.2.1 (D.output_map i)) p h (x p) =
      ∏ p, local_configuration_factor t (PolynomialTraceRealization (insert i H)) (finite_constraint_condition (insert i H)) (fun q z => z (faithful_killing_representation D q)) p h (x p) := by
    refine prod_congr rfl fun p _ => ?_
    rcases p with v | q
    · rfl
    simp only [valuation_bound_of_log_gap, local_configuration_factor]
    split_ifs with hq <;> simp [optional_coordinate_output_eq hD, hq]
  rw
    [← hn, ← sum_indicator_mul (h.1.2.1 (D.output_map i)) fun ι => wt t T T₀ s h * ∏ p, valuation_bound_of_log_gap t H i ι p h (x
      p),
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
  simp only [local_configuration_factor, gen]
  rw [relation_generator_eq_indicator t (not_constraint_of_coordinate_not_mem hi hq),
    indicator_eq_one_of_true fun h' => absurd h' (not_trace_of_coord_not_mem hD hi hq), mul_one]

theorem based_comparison_evaluation [Nonempty Z₀] :
    BasedComparisonFamily (rational_functions_take_values_comp_spec t T T₀ s H i)
      (exists_bounded_integer_kernel_generators (configuration_weight t T T₀ s H) (int_100 Z₀ (sum_filtered_indices V fun q => optional_coordinate_1 D q = some i))) := by
  rw [rational_functions_take_values_comp_spec, configuration_weight, int_100, product_block_expansion]
  refine based_comparison_reindex (Equiv.refl _) (fun _ => (mul_one _).symm) fun p => ?_
  rcases p with v | q
  · exact Loc.loc_of_precomp (fun y => (y, Classical.arbitrary Z₀)) fun h _ y => by simp [valuation_bound_of_log_gap, local_configuration_factor]
  by_cases hq : optional_coordinate_1 D q = some i
  · refine Loc.pol_100 (fun y (k : NatBoundIndex t) => post t q k y.2.2)
      (fun y k => ((y.1, Function.update y.2.1 y.1.1 k, y.2.2), y.1.1)) fun h _ y => ?_
    simp only [Equiv.refl_apply, trace_coordinate_indicator t H i _ hq, left_coordinate_indicator t hD hi hq, inr_mem_iff, hq,
      true_implies, indicator_update_eq_mul]
    by_cases hy : y.1.1 = h.2
    · rw [Fintype.sum_eq_single (bound_index t q (h.1.2 y.1.1))]
      · simp [hy]
        ring
      · intro k hk
        simp [indicator_eq_zero_of_not hk]
    · simp [indicator_eq_zero_of_not hy]
  · exact Loc.loc_of_precomp (fun y => (y, Classical.arbitrary Z₀)) fun h _ y => by
      simp [right_coordinate_of_unrelated_index t H i h.2 hq, hq]

theorem based_comparison_drop (ι : Z₀) : BasedComparisonFamily (exists_bounded_integer_kernel_generators (rational_configuration_weight t T T₀ s H i ι) (eval2_pderiv_sum_smul_map t V ∅))
    (exists_bounded_integer_kernel_generators (eval2_pderiv_sum_smul_map t V {i}) (configuration_weight t T T₀ (drop s (D.output_map i) ι) H)) := by
  rw [rational_configuration_weight, eval2_pderiv_sum_smul_map, eval2_pderiv_sum_smul_map, configuration_weight, product_block_expansion, product_block_expansion]
  refine based_comparison_reindex (configuration_decomposition t fun _ => only (D.output_map i) ι) (fun h => ?_) fun p => ?_
  · simp only [configuration_decomposition, Equiv.coe_fn_mk, mul_one, one_mul, weight_drop]
    by_cases hz : h.1.1.2.1 (D.output_map i) = ι
    · simp [hz]
    have hl : ∀ b, only (D.output_map i) ι b ≠ some (h.1.1.2.1 b) := fun b => by
      unfold only; split_ifs with hb
      exacts [fun e => hz (by subst hb; exact (Option.some.inj e).symm), nofun]
    simp [wt, transform_function_pair, hl]
  rcases p with v | q
  · exact Loc.loc_of_precomp (fun x => (x.2, x.1)) fun h _ x => by simp [valuation_bound_of_log_gap, local_configuration_factor, lattice_test_pairing, configuration_decomposition]
  by_cases hn : faithful_killing_representation D q = D.output_map i
  · have hc : only (D.output_map i) ι (faithful_killing_representation D q) = some ι := by simp [only, hn]
    refine Loc.subst (fun x => algebraic_independent_of_adjoin_eq_top (optional_coordinate_1 D q = some i → x.1.1.1 = ι))
      (fun x => ((x.1.2.1 ι, x.1.2.2), (x.1.1, Function.update   x.1.2.1 ι x.2.1, x.1.2.2)))
      fun h hS x => ?_
    by_cases hq : optional_coordinate_1 D q = some i
    · simp [trace_coordinate_indicator t H i ι hq, lattice_test_pairing, configuration_decomposition, hq, left_coordinate_indicator    t hD hi hq, transform_function_pair_fst, hc,
        bound_index_update t _ _ q hc, indicator_update_factor, slice_eq_indicator_of_not                     t (not_finite_constraint_empty q),
        slice_bound_eq_post t (singleton_constraint_iff.2 hq)]
      ring
    have eva_108 : h.1.1.2.1 (faithful_killing_representation D q) ≠ ι := by
      rw [hn]; exact residual_independence_nonzero_consequence (left_ne_zero_of_mul (by            rwa [mul_one, weight_drop] at hS))
    have key := relation_generator_update t (finite_constraint_condition H q) q eva_108 (fun ι' =>     bound_index t q (h.1.2 ι')) x.1.2.1 x.2.1
      (bound_index t q h.2) x.1.2.2
    beta_reduce at key
    simp [right_coordinate_of_unrelated_index t H i ι hq, lattice_test_pairing, configuration_decomposition, local_configuration_factor, gen,    hq, transform_function_pair_fst, hc,
      bound_index_update t _ _ q hc, slice_eq_indicator_of_not t (not_finite_constraint_empty                     q), slice_eq_indicator_of_not t
        (hq ∘ singleton_constraint_iff.1)]
    linear_combination (-(algebraic_independent_of_adjoin_eq_top (q.isLeft → x.1.1.2 = h.1.1.2.2 (faithful_killing_representation D q)) *
      algebraic_independent_of_adjoin_eq_top (PolynomialTraceRealization H q → x.1.1.1 = h.1.1.2.1 (faithful_killing_representation D q)))) * key
  · have hq : optional_coordinate_1 D q ≠ some i := fun e => hn (optional_coordinate_output_eq hD e)
    have hc : only (D.output_map i) ι (faithful_killing_representation D q) = none := by simp [only, hn]
    exact Loc.loc_of_precomp (fun x => (x.2, x.1)) fun h _ x => by
      simp [right_coordinate_of_unrelated_index t H i ι hq, lattice_test_pairing, configuration_decomposition, local_configuration_factor, transform_function_pair_fst, hc,
        bound_index_transform_pair t _ _ q hc, slice_eq_indicator_of_not t (not_finite_constraint_empty q), slice_eq_indicator_of_not t
          (hq ∘ singleton_constraint_iff.1)]
      ring

variable (F : Flat) (y : V → double_block_equiv) {U : ℝ}
  (hU : ∀ s, configuration_weight t T T₀ s H ≠ 0 → F.val (is_term_eval_section (configuration_weight t T T₀ s H) (D.extend_block_coordinates y)) ≤ U)
include hU

theorem evaluation_le_add_log_card [Nonempty Z₀] (h0 : rational_functions_take_values_comp_spec t T T₀ s H i ≠ 0) :
    F.val (is_term_eval_section (rational_functions_take_values_comp_spec t T T₀ s H i) (D.extend_block_coordinates y)) ≤
      U + witt_lift_binary_variable_weight (D.pos '' {a | D.partial_map a = some i}) * Real.log (Fintype.card Z₀) := by
  have hr := based_comparison_evaluation t T T₀ s hD hi
  have hn : configuration_weight t T T₀ s H ≠ 0 := fun e => hr.local_factor_congruence h0 (by rw [e]; funext; simp [exists_bounded_integer_kernel_generators])
  refine (F.exists_residue_specialization hr _).trans ((F.mat_101 _ _ _).trans (add_le_add (hU s hn) ?_))
  rw [residue_value_eq_image_weight_mul_log, witness_indices_eq_image]
  exact mul_le_mul_of_nonneg_right (optional_coordinate_weight_le hD i) (Real.log_natCast_nonneg _)

theorem drop_bound_sub_coarsening (ι : Z₀) (h0 : rational_configuration_weight t T T₀ s H i ι ≠ 0) :
    F.val (is_term_eval_section (rational_configuration_weight t T T₀ s H i ι) (D.extend_block_coordinates y)) ≤ U - t.etale_solution_of_coarsening i := by
  have hr := based_comparison_drop t T T₀ s hD hi ι
  have he := coordinate_factor_empty_ne_zero (V := V) t
  have h1 := (F.exists_residue_specialization hr (D.extend_block_coordinates y)).trans (F.mat_101 _ _ _)
  rw [F.mul _ _ _ h0 he] at h1
  linarith [flat_bound_sub_coarsening t hD F y i, eval_section_le_extend_coordinates t F y,
    hU _ fun e => hr.local_factor_congruence (siegel_product_ne_zero h0 he) (by rw [e]; funext; simp [exists_bounded_integer_kernel_generators])]

theorem valuation_configuration_insert [Nonempty V] [Nonempty Z₀] {G : ℝ} (hG : Flat.half_support_integral (D.extend_block_coordinates y) ≤ G)
    (hs : G * Real.log (Fintype.card Z₀) ≤ t.etale_solution_of_coarsening i) (h0 : configuration_weight t T T₀ s (insert i H) ≠ 0) :
    F.val (is_term_eval_section (configuration_weight t T T₀ s (insert i H)) (D.extend_block_coordinates y)) ≤
      U + witt_lift_binary_variable_weight (D.pos '' {a | D.partial_map a = some i}) * Real.log (Fintype.card Z₀) + G * Real.log 2 := by
  have h_le_7478 : F.g (D.extend_block_coordinates y) ≤ G := (F.functional_le_half_support_integral _).trans hG
  have h2 := Real.log_nonneg one_le_two
  have hL := Real.log_natCast_nonneg (Fintype.card Z₀)
  have hV := mul_nonneg (bounded_set_functional_nonneg (Set.toFinite (D.pos '' {a | D.partial_map a = some i})).isBounded) hL
  have differential_eq := mul_nonneg ((F.g_nonneg_1 _).trans h_le_7478) h2
  have hI := evaluation_le_add_log_card t T T₀ s hD hi F y hU
  have hR : ∑ ι, rational_configuration_weight t T T₀ s H i ι ≠ 0 →
      F.val (is_term_eval_section (-∑ ι, rational_configuration_weight t T T₀ s H i ι) (D.extend_block_coordinates y)) ≤ U := fun hw => by
    rw [← neg_one_smul ℚ, F.smul (by norm_num)]
    refine (F.bound_of_disjoint_prime_supports _ _ (drop_bound_sub_coarsening t T T₀ s hD hi F y hU) hw).trans ?_
    linarith [mul_le_mul_of_nonneg_right h_le_7478 hL]
  rw [← add_neg_cancel_right (configuration_weight t T T₀ s (insert i H)) (∑ ι, rational_configuration_weight t T T₀ s H i ι),
    ← evaluation_eq_insert_add_sum t T T₀ s H i hD] at h0 ⊢
  by_cases mul_vec_mem_kernel : rational_functions_take_values_comp_spec t T T₀ s H i = 0
  · rw [mul_vec_mem_kernel, zero_add] at h0 ⊢
    linarith [hR fun e => h0 (by rw [e, neg_zero])]
  by_cases hw : ∑ ι, rational_configuration_weight t T T₀ s H i ι = 0
  · rw [hw, neg_zero, add_zero]
    linarith [hI mul_vec_mem_kernel]
  exact (F.add _ _ _ mul_vec_mem_kernel (neg_ne_zero.2 hw) h0).trans (add_le_add (max_le (hI mul_vec_mem_kernel)
    ((hR hw).trans (by linarith))) ((div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne').symm.trans_le
    (mul_le_mul_of_nonneg_right h_le_7478 h2)))

end Ari_102.FiniteConfigurations.FiniteSelections

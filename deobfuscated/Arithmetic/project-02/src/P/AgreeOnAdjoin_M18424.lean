import P.ValuationExponentPow_M46398

noncomputable section
namespace w_arith.UniformTestBounds.RamificationIndex
open has_bounded_polynomial_representation.V IntermediateField Module

variable {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F] [Mie_100 k F]

omit [IsAlgClosed k] [CharZero k] [Mie_100 k F] in
theorem positive_part_apply_1 (D : Isr_100 k F) (P : PadicComplexValuation k F) : D⁺ P = max (D P) 0 := by
  show (D ⊔ 0) P = _
  rw [Finsupp.sup_apply]
  rfl

omit [IsAlgClosed k] [CharZero k] [Mie_100 k F] in
theorem negative_part_apply (D : Isr_100 k F) (P : PadicComplexValuation k F) : D⁻ P = max (-D P) 0 := by
  show ((-D) ⊔ 0) P = _
  rw [Finsupp.sup_apply]
  rfl

omit [IsAlgClosed k] [CharZero k] [Mie_100 k F] in
theorem order_sub_const_eq {x : F} {P : PadicComplexValuation k F} (h : 1 < P.1 x) (a : k) : P.valuation_pow_degree_le_of_total_degree_le (x - algebraMap k F a) = P.valuation_pow_degree_le_of_total_degree_le x := by
  have c : P.1 (-algebraMap k F a) < P.1 x := by rw [Valuation.map_neg]; exact (valuation_algebra_map_le_one_3 P a).trans_lt h
  simp only [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, sub_eq_add_neg, Valuation.map_add_eq_of_lt_left _ c]

omit [CharZero k] in
theorem order_sub_eq_zero_of_residue_ne {x : F} {P : PadicComplexValuation k F} (h : P.1 x ≤ 1) {a : k} (ha : P.ev x ≠ a) :
    P.valuation_pow_degree_le_of_total_degree_le (x - algebraMap k F a) = 0 := by
  have e : x - algebraMap k F a = (x - algebraMap k F (P.ev x)) + algebraMap k F (P.ev x - a) := by
    rw [map_sub]; ring
  have one : P.1 (algebraMap k F (P.ev x - a)) = 1 := P.2.2 _ (sub_ne_zero.2 ha)
  have lt : P.1 (x - algebraMap k F (P.ev x)) < P.1 (algebraMap k F (P.ev x - a)) := by rw [one]; exact P.from_spec_eval_of_is_affine_open h
  rw [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, e, Valuation.map_add_eq_of_lt_right _ lt, one]
  simp

omit [CharZero k] in
theorem local_index_pos_of_transcendental {x : F} (tr : Transcendental k x) {P : PadicComplexValuation k F} (h : P.1 x ≤ 1) : 0 < option_elim_comp_1 x P := by
  have frame_residual : x - algebraMap k F (P.ev x) ≠ 0 := fun e =>
    tr (by rw [sub_eq_zero] at e; rw [e]; exact isAlgebraic_algebraMap _)
  exact (P.valuation_factor_pos_of_finite frame_residual).2 (P.from_spec_eval_of_is_affine_open h)

omit [CharZero k] in
theorem divisor_sub_const_apply {x : F} (tr : Transcendental k x) (T : Finset k) (P : PadicComplexValuation k F) (hP : 1 < P.1 x ∨ P.ev x ∈ T) :
    option_elim_comp_1 x P = ∑ a ∈ T, (exists_monic_division_degree_bound k (x - algebraMap k F a))⁺ P - (exists_monic_division_degree_bound k x)⁻ P := by
  simp only [positive_part_apply_1, negative_part_apply, local_order_eq_valuation_exponent]
  rcases le_or_gt (P.1 x) 1 with h | h
  · have hT : P.ev x ∈ T := hP.resolve_left (not_lt.2 h)
    rw [Finset.sum_eq_single (P.ev x) (fun b _ hb => by rw [order_sub_eq_zero_of_residue_ne h (Ne.symm hb)]; simp)
      (fun h' => absurd hT h')]
    have h1 : 0 ≤ P.valuation_pow_degree_le_of_total_degree_le x := (P.valuation_exponent_nonneg x).2 h
    have h2 := local_index_pos_of_transcendental tr h
    rw [option_elim_comp_1] at h2 ⊢
    rw [max_eq_left h2.le, max_eq_right (by omega)]
    ring
  · have h1 : P.valuation_pow_degree_le_of_total_degree_le x < 0 := lt_of_not_ge fun c => (not_le.2 h) ((P.valuation_exponent_nonneg x).1 c)
    rw [Finset.sum_eq_zero (fun b _ => by rw [order_sub_const_eq h]; exact max_eq_right h1.le), option_elim_comp_1, P.eval_eq_zero_of_one_lt h,
      map_zero, sub_zero, max_eq_left (by omega)]
    ring

omit [CharZero k] in
theorem translated_zero_support_subset {x : F} (T : Finset k) (A : Finset (PadicComplexValuation k F)) (hA : ∀ P, P ∈ A ↔ 1 < P.1 x ∨ P.ev x ∈ T)
    {a : k} (ha : a ∈ T) : (exists_monic_division_degree_bound k (x - algebraMap k F a))⁺.support ⊆ A := fun P hP => by
  by_contra c
  rw [hA, not_or, not_lt] at c
  rw [Finsupp.mem_support_iff, positive_part_apply_1, local_order_eq_valuation_exponent, order_sub_eq_zero_of_residue_ne c.1 (fun e => c.2 (e ▸ ha))] at hP
  simp at hP

omit [CharZero k] in
theorem pole_support_subset_1 {x : F} (T : Finset k) (A : Finset (PadicComplexValuation k F)) (hA : ∀ P, P ∈ A ↔ 1 < P.1 x ∨ P.ev x ∈ T) :
    (exists_monic_division_degree_bound k x)⁻.support ⊆ A := fun P hP => by
  by_contra c
  rw [hA, not_or, not_lt] at c
  rw [Finsupp.mem_support_iff, negative_part_apply, local_order_eq_valuation_exponent, max_eq_right (by linarith [(P.valuation_exponent_nonneg x).2 c.1])] at hP
  exact hP rfl

omit [IsAlgClosed k] [CharZero k] [Mie_100 k F] in
theorem degree_eq_sum_of_support_subset_1 {D : Isr_100 k F} {A : Finset (PadicComplexValuation k F)} (h : D.support ⊆ A) : D.degree = ∑ P ∈ A, D P :=
  (Finsupp.degree_apply D).trans (Finset.sum_subset h fun _ _ hP => Finsupp.notMem_support_iff.1 hP)

omit [IsAlgClosed k] [CharZero k] [Mie_100 k F] in
theorem agree_on_adjoin (x : F) (a : k) : k⟮x - algebraMap k F a⟯ = k⟮x⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]
    exact sub_mem (mem_adjoin_simple_self k x) (IntermediateField.algebraMap_mem _ a)
  · rw [adjoin_simple_le_iff]
    have := add_mem (mem_adjoin_simple_self k (x - algebraMap k F a))
      (IntermediateField.algebraMap_mem k⟮x - algebraMap k F a⟯ a)
    rwa [sub_add_cancel] at this

theorem sum_over_zeros_and_poles {x : F} (tr : Transcendental k x) {d : Derivation k F F} (hd : d ≠ 0) (hx : d x = 1) {C : Isr_100 k F}
    (hC : frame_valuation_condition_1 d C) (T : Finset k) (A : Finset (PadicComplexValuation k F)) (hA : ∀ P, P ∈ A ↔ 1 < P.1 x ∨ P.ev x ∈ T) :
    ∑ P ∈ A, C P = finrank k⟮x⟯ F * ((T.card : ℤ) - 1) - A.card := by
  have exists_transformed_matrix_data : ∀ a : k, Transcendental k (x - algebraMap k F a) := fun a c =>
    tr (by simpa using c.add (isAlgebraic_algebraMap (R := k) (A := F) a))
  have e1 : ∑ P ∈ A, C P = ∑ P ∈ A, (option_elim_comp_1 x P - 1) := Finset.sum_congr rfl fun P _ => frame_valuation_eq_index_sub_one hd hx tr hC P
  have e2 : ∑ P ∈ A, option_elim_comp_1 x P = ∑ P ∈ A, (∑ a ∈ T, (exists_monic_division_degree_bound k (x - algebraMap k F a))⁺ P - (exists_monic_division_degree_bound k x)⁻ P) :=
    Finset.sum_congr rfl fun P hP => divisor_sub_const_apply tr T P ((hA P).1 hP)
  have spe_100 : ∀ a ∈ T, ∑ P ∈ A, (exists_monic_division_degree_bound k (x - algebraMap k F a))⁺ P = finrank k⟮x⟯ F := fun a ha => by
    rw [← degree_eq_sum_of_support_subset_1 (translated_zero_support_subset T A hA ha), positive_divisor_degree_eq_finrank (exists_transformed_matrix_data a), agree_on_adjoin]
  have finite_prime_condition_of_max_valuation_diff : ∑ P ∈ A, (exists_monic_division_degree_bound k x)⁻ P = finrank k⟮x⟯ F := by rw [← degree_eq_sum_of_support_subset_1 (pole_support_subset_1 T A hA), degree_eq_finrank tr]
  rw [e1, Finset.sum_sub_distrib, e2, Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_congr rfl spe_100, finite_prime_condition_of_max_valuation_diff]
  simp
  ring

end w_arith.UniformTestBounds.RamificationIndex

import P.RationalAdjointSpan_M74189

noncomputable section
namespace w_arith.EffectiveForm_1.ValuationIntegrality_6
open IntermediateFieldIndependence_2
open scoped NNReal Classical IntermediateField

section Ord
variable (intermediate_field_matrix_condition_8 : Bou_101) {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (P : Place_1 k F)
include intermediate_field_matrix_condition_8

theorem neighborhood_condition_prod : P.valuation_pow_degree_le_of_total_degree_le 1 = 0 := by
  have := intermediate_field_matrix_condition_8.field_algebra_condition k F P 1 one_ne_zero
  rwa [map_one] at this

theorem valuation_exponent_mul {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : P.valuation_pow_degree_le_of_total_degree_le (a * b) = P.valuation_pow_degree_le_of_total_degree_le a + P.valuation_pow_degree_le_of_total_degree_le b :=
  intermediate_field_matrix_condition_8.intermediate_field_polynomial_condition_holds_6 k F P a b ha hb

theorem valuation_exponent_pow {a : F} (ha : a ≠ 0) (n : ℕ) : P.valuation_pow_degree_le_of_total_degree_le (a ^ n) = n * P.valuation_pow_degree_le_of_total_degree_le a := by
  induction n with
  | zero => rw [pow_zero, neighborhood_condition_prod intermediate_field_matrix_condition_8 P]; simp
  | succ n ih =>
    rw [pow_succ, valuation_exponent_mul intermediate_field_matrix_condition_8 P (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem valuation_exponent_inv_3 {a : F} (ha : a ≠ 0) : P.valuation_pow_degree_le_of_total_degree_le a⁻¹ = -P.valuation_pow_degree_le_of_total_degree_le a := by
  have := valuation_exponent_mul intermediate_field_matrix_condition_8 P ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, neighborhood_condition_prod intermediate_field_matrix_condition_8 P] at this
  linarith

theorem ord_div {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : P.valuation_pow_degree_le_of_total_degree_le (a / b) = P.valuation_pow_degree_le_of_total_degree_le a - P.valuation_pow_degree_le_of_total_degree_le b := by
  rw [div_eq_mul_inv, valuation_exponent_mul intermediate_field_matrix_condition_8 P ha (inv_ne_zero hb), valuation_exponent_inv_3 intermediate_field_matrix_condition_8 P hb]
  ring

end Ord

section Div
variable {k F : Type} [Field k] [Field F] [Algebra k F] {r : ℕ}

def nz (a : Fin r → F) : Finset (Fin r) :=
  @Finset.filter _ (fun i => a i ≠ 0) (fun _ => Classical.propDecidable _) Finset.univ

theorem mem_normalizer_iff_2 {a : Fin r → F} {i : Fin r} : i ∈ nz a ↔ a i ≠ 0 := by
  simp only [nz, Finset.mem_filter, Finset.mem_univ, true_and]

def place_vector_order (a : Fin r → F) (h : ∃ i, a i ≠ 0) (P : Place_1 k F) : ℤ :=
  (nz a).sup' (let ⟨i, hi⟩ := h; ⟨i, mem_normalizer_iff_2.2 hi⟩) fun i => -P.valuation_pow_degree_le_of_total_degree_le (a i)

theorem neg_valuation_le_pole_bound (a : Fin r → F) (h) (P : Place_1 k F) {i : Fin r} (hi : a i ≠ 0) :
    -P.valuation_pow_degree_le_of_total_degree_le (a i) ≤ place_vector_order a h P :=
  Finset.le_sup' (fun i => -P.valuation_pow_degree_le_of_total_degree_le (a i)) (mem_normalizer_iff_2.2 hi)

theorem pole_bound_le (a : Fin r → F) (h) (P : Place_1 k F) {m : ℤ} (hm : ∀ i, a i ≠ 0 → -P.valuation_pow_degree_le_of_total_degree_le (a i) ≤ m) :
    place_vector_order a h P ≤ m :=
  Finset.sup'_le _ _ fun i hi => hm i (mem_normalizer_iff_2.1 hi)

theorem interpolation_support_finite (intermediate_field_matrix_condition_8 : Bou_101) [IsCurveFunctionField k F] (a : Fin r → F) (h) :
    (Function.support (place_vector_order (k := k) a h)).Finite := by
  have hfin : ∀ i : Fin r, {P : Place_1 k F | a i ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le (a i) ≠ 0}.Finite := fun i => by
    by_cases hi : a i = 0
    · exact Set.finite_empty.subset fun P hP => absurd hi hP.1
    · exact (intermediate_field_matrix_condition_8.algebraic_relation k F (a i) hi).subset fun P hP => hP.2
  refine (Set.finite_iUnion hfin).subset fun P hP => ?_
  rw [Set.mem_iUnion]
  by_contra hno
  have hz : ∀ i, a i ≠ 0 → P.valuation_pow_degree_le_of_total_degree_le (a i) = 0 := fun i hi => by
    by_contra h'
    exact hno ⟨i, show a i ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le (a i) ≠ 0 from ⟨hi, h'⟩⟩
  apply hP
  obtain ⟨i0, h_loc_1735⟩ := id h
  apply le_antisymm
  · exact pole_bound_le a h P fun i hi => by rw [hz i hi]; simp
  · have := neg_valuation_le_pole_bound a h P h_loc_1735
    rw [hz i0 h_loc_1735] at this
    simpa using this

theorem weight_eq_support_sum_1 {α : Type} (D : α →₀ ℤ) {S : Finset α} (h : D.support ⊆ S) :
    (D.sum fun _ n => n) = ∑ P ∈ S, D P :=
  Finsupp.sum_of_support_subset D h _ fun _ _ => rfl

theorem exists_real_finsupp_preserving_sum {α : Type} (D : α →₀ ℤ) :
    ∃ ψ : α →₀ ℝ, (∀ P, ψ P = (D P : ℝ)) ∧ ψ.sum (fun _ x => x) = ((D.sum fun _ n => n : ℤ) : ℝ) :=
  ⟨Finsupp.mapRange (Int.cast : ℤ → ℝ) Int.cast_zero D, fun P => Finsupp.mapRange_apply ..,
    by rw [Finsupp.sum_mapRange_index (fun _ => rfl)]; simp only [Finsupp.sum, Int.cast_sum]⟩

end Div

theorem valuation_coe_pos_of_ne_zero {Ω : Type} [Field Ω] (b : Valuation Ω ℝ≥0) {a : Ω} (h : a ≠ 0) : 0 < (b a : ℝ) :=
  NNReal.coe_pos.2 (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff b).2 h))

section Height
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

def iterate_upper_bound : IterateUpperBound L t := ⟨⊥, inferInstance⟩

theorem local_log_bound_of_nonzero_family (signed_level_action_growth_bounds : ValuationActionHypotheses L t) (N : IterateUpperBound L t) (π : AbsoluteValueExtensionPoint L t → Place_1 L N.1)
    (h_loc_11950 : ∀ b (a : N.1), eta_100 (b.1 a) = (π b).valuation_pow_degree_le_of_total_degree_le a * b.exists_adjoin_coeffs_of_valuation_cover N) {r : ℕ} (a : Fin r → N.1)
    (h : ∃ i, a i ≠ 0) (b : AbsoluteValueExtensionPoint L t) :
    Real.log (⨆ i, (b.1 (a i : Ω) : ℝ)) = (place_vector_order a h (π b) : ℝ) * b.exists_adjoin_coeffs_of_valuation_cover N := by
  obtain ⟨hu, -, -⟩ := signed_level_action_growth_bounds.eventually_norm_sub_fderiv_le_second_variable N b
  obtain ⟨eventually_eq_of_equal_invariants, h_loc_21538⟩ := id h
  haveI : Nonempty (Fin r) := ⟨eventually_eq_of_equal_invariants⟩
  obtain ⟨i, hi⟩ : ∃ i, (b.1 (a i : Ω) : ℝ) = ⨆ i, (b.1 (a i : Ω) : ℝ) := exists_eq_ciSup_of_finite
  have eva_108 : ∀ j, a j ≠ 0 → (a j : Ω) ≠ 0 := fun j hj h0 => hj (Subtype.ext h0)
  have hpos : ∀ j, a j ≠ 0 → 0 < (b.1 (a j : Ω) : ℝ) := fun j hj => valuation_coe_pos_of_ne_zero b.1 (eva_108 j hj)
  have hmax : ∀ j, (b.1 (a j : Ω) : ℝ) ≤ b.1 (a i : Ω) := fun j => by
    rw [hi]
    exact le_ciSup (f := fun j => (b.1 (a j : Ω) : ℝ)) (Set.finite_range _).bddAbove j
  have hai : a i ≠ 0 := by
    intro h0
    have := (hpos eventually_eq_of_equal_invariants h_loc_21538).trans_le (hmax eventually_eq_of_equal_invariants)
    rw [h0] at this
    simp at this
  have exh_100 : ∀ j, a j ≠ 0 → Real.log (b.1 (a j : Ω) : ℝ) = -((π b).valuation_pow_degree_le_of_total_degree_le (a j) : ℝ) * b.exists_adjoin_coeffs_of_valuation_cover N :=
    fun j _ => by
      have := h_loc_11950 b (a j)
      unfold eta_100 at this
      linarith
  rw [← hi, exh_100 i hai]
  have hD : place_vector_order a h (π b) = -(π b).valuation_pow_degree_le_of_total_degree_le (a i) := by
    apply le_antisymm
    · apply pole_bound_le
      intro j hj
      have h1 := Real.log_le_log (hpos j hj) (hmax j)
      rw [exh_100 j hj, exh_100 i hai] at h1
      have h2 : -((π b).valuation_pow_degree_le_of_total_degree_le (a j) : ℝ) ≤ -((π b).valuation_pow_degree_le_of_total_degree_le (a i) : ℝ) := le_of_mul_le_mul_right h1 hu
      exact_mod_cast h2
    · exact neg_valuation_le_pole_bound a h (π b) hai
  rw [hD]
  push_cast
  ring

end Height

end ValuationIntegrality_6
end w_arith.EffectiveForm_1

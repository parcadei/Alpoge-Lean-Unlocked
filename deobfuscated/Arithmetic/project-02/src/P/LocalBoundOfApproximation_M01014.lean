import P.PolynomialParameterBoundOfPowLe_M82316

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module Polynomial IntermediateField
open scoped NNReal Classical

section Helpers

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F]

private theorem local_bound_of_approximation (hC : Bou_101) (y : Place_1 Ω F) {c q : Ω} (hc : c ≠ 0)
    {x : F} (h : ¬y.finrank_le_sum_local_contributions 0 (algebraMap Ω F c / (x - algebraMap Ω F q))) :
    y.finrank_le_sum_local_contributions 1 (x - algebraMap Ω F q) := by
  by_cases hd : x - algebraMap Ω F q = 0
  · exact Or.inl hd
  have hc' : algebraMap Ω F c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  have eva_108 : algebraMap Ω F c / (x - algebraMap Ω F q) ≠ 0 := div_ne_zero hc' hd
  rw [y.filtration_iff_le_valuation eva_108, y.ord_div hC.intermediate_field_polynomial_condition_holds_6 hc' hd, hC.field_algebra_condition Ω F y c hc] at h
  exact Or.inr (by omega)

private theorem simple_fraction_order_bound (hC : Bou_101) (y : Place_1 Ω F) (c q : Ω) {x : F}
    (hx : ¬y.finrank_le_sum_local_contributions 0 x) : y.finrank_le_sum_local_contributions 1 (algebraMap Ω F c / (x - algebraMap Ω F q)) := by
  have hd : ¬y.finrank_le_sum_local_contributions 0 (x - algebraMap Ω F q) := fun h => hx (by
    have h2 := hC.to_add_valuation_1 Ω F y 0 _ _ h (y.constant_regular_at_place hC.field_algebra_condition q)
    rwa [sub_add_cancel] at h2)
  have has_matrix_derivative_at_ratio : x - algebraMap Ω F q ≠ 0 := fun h0 => hd (Or.inl h0)
  rw [y.filtration_iff_le_valuation has_matrix_derivative_at_ratio] at hd
  by_cases hc : c = 0
  · exact Or.inl (by simp [hc])
  have hc' : algebraMap Ω F c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  refine Or.inr ?_
  rw [y.ord_div hC.intermediate_field_polynomial_condition_holds_6 hc' has_matrix_derivative_at_ratio, hC.field_algebra_condition Ω F y c hc]
  omega

private theorem simple_fraction_value (hC : Bou_101) (y : Place_1 Ω F) (c q : Ω) {x : F}
    (hx : y.finrank_le_sum_local_contributions 0 x) (hq : y.val x ≠ q) :
    y.finrank_le_sum_local_contributions 0 (algebraMap Ω F c / (x - algebraMap Ω F q)) ∧
      y.val (algebraMap Ω F c / (x - algebraMap Ω F q)) = c / (y.val x - q) := by
  have h_loc_12581 : y.finrank_le_sum_local_contributions 0 (x - algebraMap Ω F q) :=
    y.local_bound_sub hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hx (y.constant_regular_at_place hC.field_algebra_condition q)
  have h_loc_9622 : y.val (x - algebraMap Ω F q) = y.val x - q := by
    apply y.transfer_of_surjective_reindexing hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31
    have h2 : x - algebraMap Ω F q - algebraMap Ω F (y.val x - q) = x - algebraMap Ω F (y.val x) := by
      rw [map_sub]; ring
    rw [h2]
    exact y.sub_residue_mem_next hC.field_extension_condition_31 hx
  have eva_108 : y.val x - q ≠ 0 := sub_ne_zero.mpr hq
  have h_loc_3417 : ∀ d : F, y.finrank_le_sum_local_contributions 1 d → y.val d = 0 := fun d hd =>
    y.transfer_of_surjective_reindexing hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (by rwa [map_zero, sub_zero])
  have has_matrix_derivative_at_ratio : x - algebraMap Ω F q ≠ 0 := by
    intro h0
    apply eva_108
    rw [← h_loc_9622, h0]
    exact h_loc_3417 0 (Or.inl rfl)
  have h_loc_11950 : y.valuation_pow_degree_le_of_total_degree_le (x - algebraMap Ω F q) = 0 := by
    have h0 : 0 ≤ y.valuation_pow_degree_le_of_total_degree_le (x - algebraMap Ω F q) := (y.filtration_iff_le_valuation has_matrix_derivative_at_ratio).mp h_loc_12581
    by_contra hne'
    have h1 : y.finrank_le_sum_local_contributions 1 (x - algebraMap Ω F q) := Or.inr (by omega)
    exact eva_108 (h_loc_9622 ▸ h_loc_3417 _ h1)
  have has_independent_restrictions : y.finrank_le_sum_local_contributions 0 (algebraMap Ω F c / (x - algebraMap Ω F q)) := by
    by_cases hc : c = 0
    · exact Or.inl (by simp [hc])
    have hc' : algebraMap Ω F c ≠ 0 := (_root_.map_ne_zero _).mpr hc
    exact Or.inr (by rw [y.ord_div hC.intermediate_field_polynomial_condition_holds_6 hc' has_matrix_derivative_at_ratio, hC.field_algebra_condition Ω F y c hc, h_loc_11950]; norm_num)
  refine ⟨has_independent_restrictions, ?_⟩
  have hmul : algebraMap Ω F c / (x - algebraMap Ω F q) * (x - algebraMap Ω F q) = algebraMap Ω F c :=
    div_mul_cancel₀ _ has_matrix_derivative_at_ratio
  have h3 := y.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 has_independent_restrictions h_loc_12581
  rw [hmul, y.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31, h_loc_9622] at h3
  rw [eq_div_iff eva_108]
  exact h3.symm

private theorem val_sum_1 (hC : Bou_101) (y : Place_1 Ω F) {ι : Type} (s : Finset ι)
    (f : ι → F) (h : ∀ i ∈ s, y.finrank_le_sum_local_contributions 0 (f i)) : y.val (∑ i ∈ s, f i) = ∑ i ∈ s, y.val (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using y.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 0
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      y.has_value_at_add hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (h j (Finset.mem_insert_self j s))
        (y.local_bound_sum hC.to_add_valuation_1 s 0 f fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

end Helpers

private theorem off_diag_points_ne {Ω : Type} [Field Ω] {b : Valuation Ω ℝ≥0} {B : Finset Ω}
    {p : Ω × Ω → Ω} (hp : SeparatedValuationCenters b B p) {π π' : Ω × Ω} (hπ : π ∈ B.offDiag)
    (hπ' : π' ∈ B.offDiag) (eva_108 : π ≠ π') : p π ≠ p π' := by
  intro h
  have h1 := hp.nonproportional_of_distinct_unit_residues π hπ π' hπ' eva_108
  rw [h, sub_self, map_zero, nonpos_iff_eq_zero, Valuation.zero_iff, sub_eq_zero] at h1
  exact (Finset.mem_offDiag.mp hπ).2.2 h1.symm

theorem valued_germ_condition_holds : valued_germ_condition := by
  intro hC L Ω F _ _ _ _ _ b hb _ x B p y hp hx
  have hc : ∀ π ∈ B.offDiag, π.2 - π.1 ≠ 0 := fun π hπ =>
    sub_ne_zero.mpr (Finset.mem_offDiag.mp hπ).2.2.symm
  have com_102 := fun {d : F} {c : Ω} (h : y.finrank_le_sum_local_contributions 1 (d - algebraMap Ω F c)) =>
    y.transfer_of_surjective_reindexing hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 h
  refine ⟨fun hS π hπ => ?_, fun hB => ?_⟩
  · by_contra h_loc_23654
    have h_loc_24056 : y.val x = p π := com_102 (local_bound_of_approximation hC y (hc π hπ) h_loc_23654)
    have h_mem_588 : ∀ π' ∈ B.offDiag.erase π, y.finrank_le_sum_local_contributions 0 (pair_transform x p π') := by
      intro π' hπ'
      obtain ⟨eva_108, h_arg_7078⟩ := Finset.mem_erase.mp hπ'
      by_contra h'
      have h_loc_21015 : y.val x = p π' := com_102 (local_bound_of_approximation hC y (hc π' h_arg_7078) h')
      exact off_diag_points_ne hp h_arg_7078 hπ eva_108 (h_loc_21015.symm.trans h_loc_24056)
    apply h_loc_23654
    have hsplit : pair_transform x p π = (∑ π ∈ B.offDiag, pair_transform x p π) - ∑ π' ∈ B.offDiag.erase π, pair_transform x p π' := by
      rw [← Finset.add_sum_erase B.offDiag (pair_transform x p) hπ]
      ring
    rw [hsplit]
    exact y.local_bound_sub hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hS (y.local_bound_sum hC.to_add_valuation_1 _ 0 _ h_mem_588)
  · by_cases hx0 : y.finrank_le_sum_local_contributions 0 x
    · have ha := hB hx0
      have hreg : ∀ π ∈ B.offDiag, y.finrank_le_sum_local_contributions 0 (pair_transform x p π) ∧
          y.val (pair_transform x p π) = (π.2 - π.1) / (y.val x - p π) := by
        intro π hπ
        refine simple_fraction_value hC y _ _ hx0 fun h => ?_
        have h1 := hp.off π hπ _ ha
        rw [← h, sub_self, map_zero, nonpos_iff_eq_zero, Valuation.zero_iff] at h1
        exact hc π hπ h1
      refine ⟨y.local_bound_sum hC.to_add_valuation_1 _ 0 _ fun π hπ => (hreg π hπ).1, ?_⟩
      rw [val_sum_1 hC y _ _ fun π hπ => (hreg π hπ).1]
      refine Valuation.map_sum_le b fun π hπ => ?_
      rw [(hreg π hπ).2, map_div₀]
      have h1 : b (π.2 - π.1) ≤ b (y.val x - p π) := by
        rw [Valuation.map_sub_swap b (y.val x)]
        exact hp.off π hπ _ ha
      exact div_le_one_of_le₀ h1 zero_le
    · have h1 : y.finrank_le_sum_local_contributions 1 (∑ π ∈ B.offDiag, pair_transform x p π) :=
        y.local_bound_sum hC.to_add_valuation_1 _ 1 _ fun π _ => simple_fraction_order_bound hC y _ _ hx0
      refine ⟨y.place_order_antitone (by norm_num) h1, ?_⟩
      have h2 : y.val (∑ π ∈ B.offDiag, pair_transform x p π) = 0 := com_102 (by rwa [map_zero, sub_zero])
      rw [h2, map_zero]
      exact zero_le

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

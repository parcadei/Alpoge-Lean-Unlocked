import P.RationalUltrascale_M62789

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Loc

open Module IntermediateFieldIndependence_2 Val
open scoped NNReal Classical

namespace matrix_valuation_of_residue_coordinates

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (hC : Bou_101) (P : Place_1 k K)
include hC

theorem normalized_quotient_bound (e : ℕ) {y : K} (hy : P.finrank_le_sum_local_contributions e y) : P.finrank_le_sum_local_contributions 0 (y / P.exists_bounded_homogeneous_reduction ^ e) := by
  have p0 := P.homogeneous_reduction_ne_zero hC.algebraic_extension_condition_3
  by_cases frame_residual : y = 0
  · subst frame_residual
    simpa using P.local_contribution_bound_zero 0
  · have h := (P.filtration_iff_le_valuation frame_residual).mp hy
    refine Or.inr ?_
    rw [P.ord_div hC.intermediate_field_polynomial_condition_holds_6 frame_residual (pow_ne_zero _ p0), P.valuation_exponent_pow hC.intermediate_field_polynomial_condition_holds_6 p0, P.rec_101 hC.algebraic_extension_condition_3]
    linarith

theorem valuation_exponent_eq_iff (e : ℕ) {y : K} (hy : P.finrank_le_sum_local_contributions e y) :
    (y ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le y = e) ↔ P.val (y / P.exists_bounded_homogeneous_reduction ^ e) ≠ 0 := by
  have p0 := P.homogeneous_reduction_ne_zero hC.algebraic_extension_condition_3
  by_cases frame_residual : y = 0
  · subst frame_residual
    simp only [ne_eq, not_true_eq_false, false_and, zero_div, false_iff, not_not]
    exact (P.place_val_eq_zero_iff hC (P.local_contribution_bound_zero 0)).mpr (P.local_contribution_bound_zero 1)
  · have z0 : y / P.exists_bounded_homogeneous_reduction ^ e ≠ 0 := div_ne_zero frame_residual (pow_ne_zero _ p0)
    rw [P.value_ne_zero_iff_order_eq_zero hC z0 (normalized_quotient_bound hC P e hy), P.ord_div hC.intermediate_field_polynomial_condition_holds_6 frame_residual (pow_ne_zero _ p0),
      P.valuation_exponent_pow hC.intermediate_field_polynomial_condition_holds_6 p0, P.rec_101 hC.algebraic_extension_condition_3]
    constructor
    · rintro ⟨-, h⟩
      rw [h]
      ring
    · intro h
      exact ⟨frame_residual, by linarith⟩

theorem place_val_linear_combination {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, P.finrank_le_sum_local_contributions 0 (f i)) :
    P.val (∑ i ∈ s, f i) = ∑ i ∈ s, P.val (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (P.place_val_eq_zero_iff hC (P.local_contribution_bound_zero 0)).mpr (P.local_contribution_bound_zero 1)
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      P.has_value_at_add hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (h j (Finset.mem_insert_self j s))
        (P.local_bound_sum hC.to_add_valuation_1 s 0 f fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem local_bound_const_mul (n : ℤ) (c : k) {y : K} (hy : P.finrank_le_sum_local_contributions n y) : P.finrank_le_sum_local_contributions n (algebraMap k K c * y) := by
  simpa using P.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (P.constant_regular_at_place hC.field_algebra_condition c) hy

theorem val_int_mul (c : k) {y : K} (hy : P.finrank_le_sum_local_contributions 0 y) : P.val (algebraMap k K c * y) = c * P.val y := by
  rw [P.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (P.constant_regular_at_place hC.field_algebra_condition c) hy,
    P.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31]

end matrix_valuation_of_residue_coordinates

open matrix_valuation_of_residue_coordinates in
theorem matrix_valuation_condition_holds : matrix_valuation_of_residue_coordinates := by
  intro T hAv hb _ hW hL L Ω F _ _ _ _ _ _ t hB hg X b S M hM hS Z int_109
  have hC := T.exists_map_of_projective_relations.has_100
  have := hB.infinite_of_trivial_reduction
  have wr := hW L Ω F t hB X b S M hM.pre
  have li := hL L Ω F t hB hg X b S M hM hS 7
  have ex : ∀ γ : Z, ∃ w ∈ valuation_bounded_set X b.1, weighted_order_bound γ.1 (local_sections_eq_near_of_eq X M 15 γ.1 w) ∧
      ∀ β ∈ S.filtration_data_of_injective_cast, β ≠ γ.1 → β.2.finrank_le_sum_local_contributions 2 (local_sections_eq_near_of_eq X M 15 β w) := by
    rintro ⟨γ, hγ⟩
    obtain ⟨a, ha, wed_100⟩ := li.1 (by norm_num) γ
    obtain ⟨a', ha', h1, h2⟩ := li.2.2 (by norm_num) γ (int_109 γ hγ)
    exact ⟨_, ⟨a, ha, a', ha', rfl⟩, (wr.2 a ha a' ha' γ).1 wed_100 h1,
      fun β hβ eva_108 => (wr.2 a ha a' ha' β).2 hβ (h2 β hβ eva_108)⟩
  choose w hw hs hn using ex
  have mem_valuation_subring_away_from_divisors : ∀ i β, w i * M.gen X β ^ 15 ∈ M.Pol_101 β := fun i β =>
    ((hb L Ω F t hB X b S M hM.pre 15).1 (w i)).mp (wr.1 _ (mem_valuation_witness (hw i))).1 β
  let e : S.monodromy_comparison_condition → ℕ := fun j => if j ∈ S.filtration_data_of_injective_cast then 1 else 0
  have h_loc_18665 : ∀ i j : Z, j.1.2.finrank_le_sum_local_contributions (e j.1) (local_sections_eq_near_of_eq X M 15 j.1 (w i)) := by
    intro i j
    by_cases hj : j.1 ∈ S.filtration_data_of_injective_cast
    · simp only [e, hj, ↓reduceIte]
      by_cases hij : i = j
      · subst hij
        have h := (hs i).2
        simp only [hj, ↓reduceIte] at h
        exact Or.inr (by rw [h]; rfl)
      · exact Place_1.place_order_antitone _ (by norm_num) (hn i j.1 hj fun h => hij (Subtype.ext h.symm))
    · simp only [e, hj, ↓reduceIte]
      exact (hM.value j.1 _ (mem_valuation_subring_away_from_divisors i j.1)).1
  have sh : ∀ (j : Z) (y : S.K j.1.1), j.1.2.finrank_le_sum_local_contributions (e j.1) y →
      (weighted_order_bound j.1 y ↔ j.1.2.val (y / j.1.2.exists_bounded_homogeneous_reduction ^ e j.1) ≠ 0) := by
    intro j y hy
    rw [← valuation_exponent_eq_iff hC _ _ hy]
    unfold weighted_order_bound
    by_cases hj : j.1 ∈ S.filtration_data_of_injective_cast <;> simp [e, hj]
  let m : Z → Z → L := fun i j => j.1.2.val (local_sections_eq_near_of_eq X M 15 j.1 (w i) / j.1.2.exists_bounded_homogeneous_reduction ^ e j.1)
  obtain ⟨l, hl⟩ := hAv L Z m fun i => (sh i _ (h_loc_18665 i i)).mp (hs i)
  have integral_and_residue_independent : ∀ β : S.monodromy_comparison_condition, local_sections_eq_near_of_eq X M 15 β (∑ i, algebraMap L Ω (l i) • w i) =
      ∑ i, algebraMap L (S.K β.1) (l i) * local_sections_eq_near_of_eq X M 15 β (w i) := by
    intro β
    have wed_100 : ∀ i, M.v β.1 (w i * M.gen X β ^ 15) ≤ 1 := fun i => (mem_valuation_subring_away_from_divisors i β).2.1
    unfold local_sections_eq_near_of_eq
    rw [Finset.sum_mul, (hM.residue_sum_smul_2 _ _ fun i _ => ?_).1]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul_assoc, hM.reduction_smul_1 (b.valuation_algebra_map_le_one _) (wed_100 i)]
    · rw [smul_mul_assoc, hM.valuation_smul]
      exact mul_le_one' (b.valuation_algebra_map_le_one _) (wed_100 i)
  refine ⟨∑ i, algebraMap L Ω (l i) • w i,
    valuation_witness_sum_smul _ _ fun i _ => valuation_witness_smul (b.valuation_algebra_map_le_one _) (mem_valuation_witness (hw i)), fun γ hγ => ?_, fun β hβ h_loc_1851 => ?_⟩
  · let j : Z := ⟨γ, hγ⟩
    have hy : ∀ i, γ.2.finrank_le_sum_local_contributions (e γ) (algebraMap L (S.K γ.1) (l i) * local_sections_eq_near_of_eq X M 15 γ (w i)) := fun i =>
      local_bound_const_mul hC _ _ _ (h_loc_18665 i j)
    rw [integral_and_residue_independent]
    refine (sh j _ (γ.2.local_bound_sum hC.to_add_valuation_1 _ _ _ fun i _ => hy i)).mpr ?_
    rw [Finset.sum_div, place_val_linear_combination hC _ _ _ fun i _ => normalized_quotient_bound hC _ _ (hy i)]
    simp_rw [mul_div_assoc]
    rw [Finset.sum_congr rfl fun i _ => val_int_mul hC _ (l i) (normalized_quotient_bound hC _ _ (h_loc_18665 i j))]
    exact hl j
  · rw [integral_and_residue_independent]
    refine β.2.local_bound_sum hC.to_add_valuation_1 _ _ _ fun i _ => local_bound_const_mul hC _ _ _ (hn i β hβ fun h => h_loc_1851 ?_)
    rw [h]
    exact i.2

end w_arith.ValuedFieldExtensions_5.Loc

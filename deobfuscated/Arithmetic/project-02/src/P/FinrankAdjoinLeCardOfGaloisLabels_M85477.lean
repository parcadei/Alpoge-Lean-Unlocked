import P.SubmoduleLimitModel_M79422

noncomputable section

namespace w_arith.EffectiveForm_1

open MvPolynomial IntermediateFieldIndependence_2

namespace PolynomialDecomposition_1

def IndexedClassPresentation (n : ℕ) (C : ComplexFieldWithCoordinates) (y : ℕ × ℕ → ℂ) : Prop :=
  (Irreducible (cont_diff_and_polynomial_of_linear_generators n y) ∧ (cont_diff_and_polynomial_of_linear_generators n y).totalDegree ≤ n) ∧ aeval C.z (cont_diff_and_polynomial_of_linear_generators n y) = 0

theorem exists_integral_coeff_representation (pl : BivariateEncodingLaws) {G : MvPolynomial (Fin 2) ℂ} {n : ℕ} (h : G.totalDegree ≤ n) : ∃ y, cont_diff_and_polynomial_of_linear_generators n y = G :=
  ⟨_, pl.exists_theta_mem_mul_with_smul_identity G n fun j => (degreeOf_le_totalDegree G j).trans h⟩

theorem exists_indexed_presentation (pl : BivariateEncodingLaws) {n : ℕ} {C : ComplexFieldWithCoordinates} (h : C.PolynomialGrowthFiltration n) : ∃ y, IndexedClassPresentation n C y := by
  obtain ⟨G, h0, hd, hG⟩ := h
  obtain ⟨G', hi, h_loc_17015, hG'⟩ := pl.minimal_relation_of_independent_eval C G h0 hG
  have hd' : G'.totalDegree ≤ n := (totalDegree_le_of_dvd_of_isDomain h_loc_17015 h0).trans hd
  obtain ⟨y, rfl⟩ := exists_integral_coeff_representation pl hd'
  exact ⟨y, ⟨hi, hd'⟩, hG'⟩

theorem IndexedClassPresentation.finrank_adjoin_le_card_of_galois_labels {n : ℕ} {C : ComplexFieldWithCoordinates} {y} (h : IndexedClassPresentation n C y) : C.PolynomialGrowthFiltration n := ⟨_, h.1.1.ne_zero, h.1.2, h.2⟩

abbrev extend_local_section (pl : BivariateEncodingLaws) (Γ : AnalyticLocalSection) (n : Γ.P → ℕ) : AnalyticLocalSection :=
  Γ.ext (fun π _ => {C : ComplexFieldWithCoordinates // C.PolynomialGrowthFiltration (n π)}) (fun _ => ℕ × ℕ) (fun π _ a y => IndexedClassPresentation (n π) a.1 y)
    fun _ _ a => exists_indexed_presentation pl a.2

def swap (pl : BivariateEncodingLaws) (Γ : AnalyticLocalSection) (n : Γ.P → ℕ) :
    Hom ((extend_local_section pl Γ n).exists_exponential_counting_parameters fun _ => Fin 2) (extend_local_section pl (Γ.exists_exponential_counting_parameters fun _ => Fin 2) n) :=
  ⟨fun p => p, SublatticeShiftAndTailConditions.id', fun x => ⟨(x.1.1, x.2), x.1.2⟩,
    fun _ => Sum.elim (Sum.elim (fun v => .inl (.inl v)) .inr) (fun w => .inl (.inr w)),
    fun _ _ _ hy => ⟨⟨hy.1.1, hy.2⟩, hy.1.2⟩⟩

theorem transcendental_second_coordinate (dl : PredicateClosureAxioms) (tendsto_coeff_sum_smul : AnalyticGraphCriterion) (pl : BivariateEncodingLaws) (Γ : AnalyticLocalSection) {n : Γ.P → ℕ} (first_factor_relation_of_product : SublatticeShiftAndTailConditions n) :
    TranscendentalParameter (extend_local_section pl Γ n) fun _ x => x.2.1 := by
  refine ⟨⟨n, first_factor_relation_of_product, fun _ x => x.2.2⟩, ?_⟩
  have E := dl.polynomial_criterion_3 (Γ := Γ.exists_exponential_counting_parameters fun _ => Fin 2) (Y := fun π _ => {C : ComplexFieldWithCoordinates // C.PolynomialGrowthFiltration (n π)})
    (W := fun _ => ℕ × ℕ) (r := fun π _ a y => IndexedClassPresentation (n π) a.1 y) (h := fun _ _ a => exists_indexed_presentation pl a.2)
    (R := fun _ x a => a.1.power_series_evaluation_condition x.2) (R' := fun π x y => eval x.2 (cont_diff_and_polynomial_of_linear_generators (n π) y) = 0) ?_ ?_
  · exact matrix_abs_value.pull E (swap pl Γ n)
  · exact tendsto_coeff_sum_smul.eq (pl.homogeneous_term_weight (Γ := (Γ.exists_exponential_counting_parameters fun _ => Fin 2).exists_exponential_counting_parameters fun _ => ℕ × ℕ) first_factor_relation_of_product (dl.var _)
      ((dl.var (Γ := Γ) fun _ => Fin 2).pull (Hom.family_projection (Γ.exists_exponential_counting_parameters fun _ => Fin 2) fun _ => ℕ × ℕ))) tendsto_coeff_sum_smul.zero
  · intro π x a y hr
    exact pl.on a.1 _ hr.1.1 hr.2 _

theorem sta_101 (dl : PredicateClosureAxioms) (tendsto_coeff_sum_smul : AnalyticGraphCriterion) (pl : BivariateEncodingLaws) {G : MvPolynomial (Fin 2) ℂ} (hi : Irreducible G)
    {C C' : ComplexFieldWithCoordinates} (h : aeval C.z G = 0) (h' : aeval C'.z G = 0) (Γ : AnalyticLocalSection) (R) (hR : local_section_relation Γ R) (π x) :
    R π x C ↔ R π x C' := by
  obtain ⟨y, hy⟩ := exists_integral_coeff_representation pl (le_refl G.totalDegree)
  have N : IndexedClassPresentation G.totalDegree C y := by unfold IndexedClassPresentation; rw [hy]; exact ⟨⟨hi, le_rfl⟩, h⟩
  have N' : IndexedClassPresentation G.totalDegree C' y := by unfold IndexedClassPresentation; rw [hy]; exact ⟨⟨hi, le_rfl⟩, h'⟩
  obtain ⟨c, -, hc⟩ := hR (extend_local_section pl Γ fun _ => G.totalDegree) (Hom.extension_to_section Γ _ _ _ _) _
    (transcendental_second_coordinate dl tendsto_coeff_sum_smul pl Γ (.const G.totalDegree))
  obtain ⟨R', -, hR'⟩ := hc π
  obtain ⟨frame_residual, h0⟩ := Γ.ex π x
  exact (hR' ⟨x, ⟨C, N.finrank_adjoin_le_card_of_galois_labels⟩⟩ (Sum.elim frame_residual y) ⟨h0, N⟩).trans (hR' ⟨x, ⟨C', N'.finrank_adjoin_le_card_of_galois_labels⟩⟩ (Sum.elim frame_residual y) ⟨h0, N'⟩).symm

end PolynomialDecomposition_1

open PolynomialDecomposition_1

theorem mv_polynomial_relation_over_subfield : polynomial_representation_condition_7 := by
  intro dl tendsto_coeff_sum_smul pl
  constructor
  · intro Γ R n first_factor_relation_of_product hR
    refine matrix_abs_value.congr (dl.exists_polynomial_witness_1 (Γ := Γ) (Y := fun π _ => {C : ComplexFieldWithCoordinates // C.PolynomialGrowthFiltration (n π)})
      (W := fun _ => ℕ × ℕ) (r := fun π _ a y => IndexedClassPresentation (n π) a.1 y) (h := fun _ _ a => exists_indexed_presentation pl a.2)
      (R := fun π x a => R π x a.1) ?_ ?_)
      fun π x => ⟨fun ⟨C, hC, h⟩ => ⟨⟨C, hC⟩, h⟩, fun ⟨a, h⟩ => ⟨a.1, a.2, h⟩⟩
    · refine matrix_abs_value.congr (pl.h_arg_3870 (Γ := Γ.exists_exponential_counting_parameters fun _ => ℕ × ℕ) first_factor_relation_of_product (dl.var _))
        fun π x => ⟨fun ⟨_, h⟩ => h.1, fun h => ?_⟩
      obtain ⟨C, hC⟩ := pl.has_100 _ h.1
      exact ⟨⟨C, IndexedClassPresentation.finrank_adjoin_le_card_of_galois_labels ⟨h, hC⟩⟩, h, hC⟩
    · exact hR (extend_local_section pl Γ n) (Hom.extension_to_section Γ _ _ _ _) _ (transcendental_second_coordinate dl tendsto_coeff_sum_smul pl Γ first_factor_relation_of_product)
  · intro G h0
    let l := (UniqueFactorizationMonoid.factors G).toList
    have hl : ∀ i : Fin l.length, Irreducible (l.get i) := fun i =>
      UniqueFactorizationMonoid.irreducible_of_factor _ (Multiset.mem_toList.1 (List.get_mem l i))
    choose T hT using fun i => pl.has_100 _ (hl i)
    refine ⟨l.length, T, fun C hC => ?_⟩
    obtain ⟨G', hi, h_loc_17015, hG'⟩ := pl.minimal_relation_of_independent_eval C G h0 hC
    obtain ⟨q, hq, ha⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd h0 hi h_loc_17015
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 (Multiset.mem_toList.2 hq : q ∈ l)
    obtain ⟨u, hu⟩ := ha
    exact ⟨i, sta_101 dl tendsto_coeff_sum_smul pl (hl i) (by rw [← hu, map_mul, hG', zero_mul]) (hT i)⟩
  · intro P _ n first_factor_relation_of_product
    exact ⟨extend_local_section pl (.exists_valuation_adapted_coordinates P) n, Hom.extension_to_section _ _ _ _ _, _, transcendental_second_coordinate dl tendsto_coeff_sum_smul pl (.exists_valuation_adapted_coordinates P) first_factor_relation_of_product, fun π => π, SublatticeShiftAndTailConditions.id',
      fun _ => rfl, fun π C₀ h => ⟨⟨PUnit.unit, ⟨C₀, h⟩⟩, rfl⟩⟩

end w_arith.EffectiveForm_1

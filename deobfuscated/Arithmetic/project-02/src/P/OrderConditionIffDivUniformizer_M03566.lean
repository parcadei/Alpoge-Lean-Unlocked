import P.ValuationExponentMul_M10960
noncomputable section
namespace w_arith.EffectiveForm_1.FiniteGenerators
open IntermediateFieldIndependence_2
set_option linter.unusedSectionVars false

theorem bounded_sum_twice_add_one {P : Type} [Pol_100 P] {g : P → ℕ} (tg : SublatticeShiftAndTailConditions g) : SublatticeShiftAndTailConditions fun π => 2 * g π + 1 :=
  ((SublatticeShiftAndTailConditions.const 2).mul tg).add (.const 1)

theorem place_family_pullback_condition (pb : PlacePredicateRules) {Γ : AnalyticLocalSection} {C : ∀ π, Γ.X π → ComplexFieldWithCoordinates}
    {R : ∀ π x, Place_1 ℂ (C π x).K → Prop} (hc : TranscendentalParameter Γ C)
    (hR : ∀ (Γ' : AnalyticLocalSection) (ρ : Hom Γ' Γ) Q, place_family_compatible Γ' (ρ.transcendental_second_coordinate C) Q →
      matrix_abs_value Γ' fun π x => R (ρ.par π) (ρ.pt x) (Q π x)) : matrix_abs_value Γ fun π x => ∃ Q, R π x Q := by
  refine matrix_abs_value.congr (pb.ex (W := fun _ => Unit) (R := fun π x Q => R π x (Q ())) hc (subgroup_growth_condition.const Unit)
    fun Γ' ρ Q hQ => hR Γ' ρ _ (hQ.pullback_of_parameter_condition (Hom.exists_root_reflection_matrix Γ') fun _ => ())) fun π x => ?_
  exact ⟨fun ⟨Q, h⟩ => ⟨fun _ => Q, h⟩, fun ⟨Q, h⟩ => ⟨_, h⟩⟩

theorem matrix_bound_of_family_compatible (dl : PredicateClosureAxioms) (pb : PlacePredicateRules) {Γ : AnalyticLocalSection} {C : ∀ π, Γ.X π → ComplexFieldWithCoordinates}
    {R : ∀ π x, Place_1 ℂ (C π x).K → Prop} (hc : TranscendentalParameter Γ C)
    (hR : ∀ (Γ' : AnalyticLocalSection) (ρ : Hom Γ' Γ) Q, place_family_compatible Γ' (ρ.transcendental_second_coordinate C) Q →
      matrix_abs_value Γ' fun π x => R (ρ.par π) (ρ.pt x) (Q π x)) : matrix_abs_value Γ fun π x => ∀ Q, R π x Q :=
  matrix_abs_value.congr (dl.not (place_family_pullback_condition pb (R := fun π x Q => ¬R π x Q) hc fun Γ' ρ Q hQ => dl.not (hR Γ' ρ Q hQ)))
    fun _ _ => not_exists_not.symm

theorem compatible_places_matrix_bound (fd : submodule_model_field_polynomial_condition) (dl : PredicateClosureAxioms) (kl : TranscendentalParameterRules) (pb : PlacePredicateRules) {Γ : AnalyticLocalSection}
    {C : ∀ π, Γ.X π → ComplexFieldWithCoordinates} {Q Q' : ∀ π x, Place_1 ℂ (C π x).K} (hc : TranscendentalParameter Γ C) (hQ : place_family_compatible Γ C Q)
    (hQ' : place_family_compatible Γ C Q') : matrix_abs_value Γ fun π x => Q π x = Q' π x := by
  obtain ⟨g, tg, hg⟩ := kl.transcendental_place_condition hc
  refine matrix_abs_value.congr (kl.polynomial_bound_eq_2 (R := fun π x f => (Q π x).finrank_le_sum_local_contributions 1 f → (Q' π x).finrank_le_sum_local_contributions 1 f) (fun π => g π + 1) hc
    (tg.add (.const 1)) ?_ fun Γ' ρ f hf => dl.imp (pb.zero (hc.pull ρ) (hQ.pull ρ) hf)
      (pb.zero (hc.pull ρ) (hQ'.pull ρ) hf)) fun π x => ?_
  · intro π x h
    obtain ⟨pair_eq_code_of_equality, h_arg_12025, eq_zero_of_rat_mul_integral⟩ := (fd ℂ (C π x).K).single (Q π x)
    have e : Q' π x = Q π x :=
      (eq_zero_of_rat_mul_integral _).1 (h pair_eq_code_of_equality (h_arg_12025.trans (Nat.add_le_add_right (hg π x) 1)) ((eq_zero_of_rat_mul_integral _).2 rfl))
    exact fun f hf => e ▸ hf
  · constructor
    · intro e f hf
      exact e ▸ hf
    · intro h
      obtain ⟨pair_eq_code_of_equality, -, eq_zero_of_rat_mul_integral⟩ := (fd ℂ (C π x).K).single (Q π x)
      exact ((eq_zero_of_rat_mul_integral _).1 (h pair_eq_code_of_equality ((eq_zero_of_rat_mul_integral _).2 rfl))).symm

section
variable {K : Type} [Field K] [Algebra ℂ K] [IsCurveFunctionField ℂ K]

theorem integral_iff_exists_residue (L : Bou_101) (P : Place_1 ℂ K) (f : K) :
    P.finrank_le_sum_local_contributions 0 f ↔ ∃ c : ℂ, P.finrank_le_sum_local_contributions 1 (f - algebraMap ℂ K c) := by
  constructor
  · intro h
    exact ⟨_, L.field_extension_condition_31 ℂ K P f h⟩
  · rintro ⟨c, hc⟩
    have h1 : P.finrank_le_sum_local_contributions 0 (algebraMap ℂ K c) := by
      by_cases c0 : c = 0
      · left
        simp [c0]
      · exact Or.inr (order_constant_eq_zero L P c0).ge
    have := local_contribution_add L P (place_order_antitone P (by norm_num) hc) h1
    rwa [sub_add_cancel] at this

theorem rational_grid_scaling_identity (L : Bou_101) (P : Place_1 ℂ K) (f : K) (a : ℂ) :
    a = P.val f ↔ P.finrank_le_sum_local_contributions 1 (f - algebraMap ℂ K a) ∨ (¬P.finrank_le_sum_local_contributions 0 f ∧ a = 0) := by
  constructor
  · rintro rfl
    by_cases h : P.finrank_le_sum_local_contributions 0 f
    · exact Or.inl (L.field_extension_condition_31 ℂ K P f h)
    · refine Or.inr ⟨h, ?_⟩
      unfold Place_1.val
      rw [dif_neg]
      exact fun hc => h ((integral_iff_exists_residue L P f).2 hc)
  · rintro (h | ⟨h, rfl⟩)
    · have h0 : P.finrank_le_sum_local_contributions 0 f := (integral_iff_exists_residue L P f).2 ⟨a, h⟩
      have wed_100 := L.field_extension_condition_31 ℂ K P f h0
      have := local_bound_sub L P wed_100 h
      rw [sub_sub_sub_cancel_left, ← map_sub] at this
      by_contra eva_108
      exact not_positive_order_of_constant L P (sub_ne_zero.2 eva_108) this
    · unfold Place_1.val
      rw [dif_neg]
      exact fun hc => h ((integral_iff_exists_residue L P f).2 hc)

theorem order_le_one_of_div_integral (L : Bou_101) (P : Place_1 ℂ K) {u t : K} (hu : u ≠ 0) (ht : P.valuation_pow_degree_le_of_total_degree_le t = 1)
    (h : P.finrank_le_sum_local_contributions 1 t → P.finrank_le_sum_local_contributions 0 (t / u)) : P.valuation_pow_degree_le_of_total_degree_le u ≤ 1 := by
  have exc_101 := ne_zero_of_order_one_2 P ht
  have h1 := h (Or.inr ht.ge)
  rw [domain_condition_iff_valuation_le P (div_ne_zero exc_101 hu), ord_div L P exc_101 hu, ht] at h1
  omega

theorem div_integral_of_order_le_one (L : Bou_101) (P : Place_1 ℂ K) {u : K} (hu : u ≠ 0) (h : P.valuation_pow_degree_le_of_total_degree_le u ≤ 1) (f : K)
    (hf : P.finrank_le_sum_local_contributions 1 f) : P.finrank_le_sum_local_contributions 0 (f / u) := by
  by_cases pair_eq_code_of_equality : f = 0
  · left
    simp [pair_eq_code_of_equality]
  · rw [domain_condition_iff_valuation_le P pair_eq_code_of_equality] at hf
    rw [domain_condition_iff_valuation_le P (div_ne_zero pair_eq_code_of_equality hu), ord_div L P pair_eq_code_of_equality hu]
    omega

theorem order_one_iff_uniformizer (L : Bou_101) (P : Place_1 ℂ K) (u : K) :
    P.valuation_pow_degree_le_of_total_degree_le u = 1 ↔ u ≠ 0 ∧ P.finrank_le_sum_local_contributions 1 u ∧ ∀ f, P.finrank_le_sum_local_contributions 1 f → P.finrank_le_sum_local_contributions 0 (f / u) := by
  constructor
  · intro h
    have hu := ne_zero_of_order_one_2 P h
    exact ⟨hu, Or.inr h.ge, div_integral_of_order_le_one L P hu h.le⟩
  · rintro ⟨hu, h1, h2⟩
    obtain ⟨t, ht⟩ := L.algebraic_extension_condition_3 ℂ K P
    have := order_le_one_of_div_integral L P hu ht (h2 t)
    rw [domain_condition_iff_valuation_le P hu] at h1
    omega

theorem order_iff_div_uniformizer_pow (L : Bou_101) (P : Place_1 ℂ K) {t : K} (ht : P.valuation_pow_degree_le_of_total_degree_le t = 1) (n : ℤ) (f : K) :
    P.finrank_le_sum_local_contributions n f ↔ P.finrank_le_sum_local_contributions 0 (f / t ^ n) := by
  have exc_101 := ne_zero_of_order_one_2 P ht
  by_cases pair_eq_code_of_equality : f = 0
  · simp [pair_eq_code_of_equality, Place_1.finrank_le_sum_local_contributions]
  · have hp : t ^ n ≠ 0 := zpow_ne_zero _ exc_101
    rw [domain_condition_iff_valuation_le P pair_eq_code_of_equality, domain_condition_iff_valuation_le P (div_ne_zero pair_eq_code_of_equality hp), ord_div L P pair_eq_code_of_equality hp, valuation_exponent_zpow_1 L P exc_101, ht]
    omega

theorem order_condition_iff_div_uniformizer (L : Bou_101) (P : Place_1 ℂ K) (n : ℤ) (f : K) :
    P.finrank_le_sum_local_contributions n f ↔ ∃ t, P.valuation_pow_degree_le_of_total_degree_le t = 1 ∧ P.finrank_le_sum_local_contributions 0 (f / t ^ n) := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := L.algebraic_extension_condition_3 ℂ K P
    exact ⟨t, ht, (order_iff_div_uniformizer_pow L P ht n f).1 h⟩
  · rintro ⟨t, ht, h⟩
    exact (order_iff_div_uniformizer_pow L P ht n f).2 h

theorem order_zero_iff_zero_or_unit (P : Place_1 ℂ K) (f : K) : P.valuation_pow_degree_le_of_total_degree_le f = 0 ↔ f = 0 ∨ (P.finrank_le_sum_local_contributions 0 f ∧ ¬P.finrank_le_sum_local_contributions 1 f) := by
  by_cases pair_eq_code_of_equality : f = 0
  · simp [pair_eq_code_of_equality, valuation_eq_exp_neg_order]
  · rw [domain_condition_iff_valuation_le P pair_eq_code_of_equality, domain_condition_iff_valuation_le P pair_eq_code_of_equality]
    simp only [pair_eq_code_of_equality, false_or]
    constructor <;> intro h <;> omega

theorem exists_normalized_differential_parameter (L : Bou_101) (X : Frame ℂ K) (P : Place_1 ℂ K) :
    X.K P = 0 ↔ ∃ u, P.valuation_pow_degree_le_of_total_degree_le u = 1 ∧ P.valuation_pow_degree_le_of_total_degree_le (X.D u) = 0 := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := L.algebraic_extension_condition_3 ℂ K P
    have := L.field_extension_condition_11 ℂ K X P u hu
    exact ⟨u, hu, by omega⟩
  · rintro ⟨u, hu, h⟩
    rw [L.field_extension_condition_11 ℂ K X P u hu, h, neg_zero]

end

variable {Γ : AnalyticLocalSection} {C : ∀ π, Γ.X π → ComplexFieldWithCoordinates} {Q : ∀ π x, Place_1 ℂ (C π x).K} {φ : ∀ π x, (C π x).K}

theorem matrix_order_nonneg (L : Bou_101) (dl : PredicateClosureAxioms) (kl : TranscendentalParameterRules) (pb : PlacePredicateRules) (hc : TranscendentalParameter Γ C) (hQ : place_family_compatible Γ C Q) (hφ : compatible_field_section Γ C φ) :
    matrix_abs_value Γ fun π x => (Q π x).finrank_le_sum_local_contributions 0 (φ π x) := by
  refine matrix_abs_value.congr ?_ fun π x => integral_iff_exists_residue L (Q π x) (φ π x)
  exact dl.exists_polynomial_witness fun Γ' ρ a ha => pb.zero (hc.pull ρ) (hQ.pull ρ)
    (kl.sub (hc.pull ρ) (hφ.pull ρ) (kl.const (hc.pull ρ) ha))

theorem scalar_family_of_compatible_section (L : Bou_101) (dl : PredicateClosureAxioms) (tendsto_coeff_sum_smul : AnalyticGraphCriterion) (kl : TranscendentalParameterRules) (pb : PlacePredicateRules) (hc : TranscendentalParameter Γ C) (hQ : place_family_compatible Γ C Q) (hφ : compatible_field_section Γ C φ) :
    scalar_family_condition Γ fun π x => (Q π x).val (φ π x) := by
  refine tendsto_coeff_sum_smul.graph fun Γ' ρ a ha => ?_
  have hc' := hc.pull ρ
  refine matrix_abs_value.congr ?_ fun π x => rational_grid_scaling_identity L _ _ _
  exact dl.or (pb.zero hc' (hQ.pull ρ) (kl.sub hc' (hφ.pull ρ) (kl.const hc' ha)))
    (dl.and (dl.not (matrix_order_nonneg L dl kl pb hc' (hQ.pull ρ) (hφ.pull ρ))) (tendsto_coeff_sum_smul.eq ha tendsto_coeff_sum_smul.zero))

theorem matrix_bound_of_value_one (L : Bou_101) (dl : PredicateClosureAxioms) (fd : submodule_model_field_polynomial_condition) (kl : TranscendentalParameterRules) (pb : PlacePredicateRules) (hc : TranscendentalParameter Γ C) (hQ : place_family_compatible Γ C Q) (hφ : compatible_field_section Γ C φ) :
    matrix_abs_value Γ fun π x => (Q π x).valuation_pow_degree_le_of_total_degree_le (φ π x) = 1 := by
  obtain ⟨g, tg, hg⟩ := kl.transcendental_place_condition hc
  refine matrix_abs_value.congr ?_ fun π x => order_one_iff_uniformizer L (Q π x) (φ π x)
  refine dl.and (dl.not (kl.eq hc hφ (kl.zero hc))) (dl.and (pb.zero hc hQ hφ) ?_)
  refine kl.polynomial_bound_eq_2 (fun π => 2 * g π + 1) hc (bounded_sum_twice_add_one tg) ?_ fun Γ' ρ f hf =>
    dl.imp (pb.zero (hc.pull ρ) (hQ.pull ρ) hf)
      (matrix_order_nonneg L dl kl pb (hc.pull ρ) (hQ.pull ρ) (kl.div (hc.pull ρ) hf (hφ.pull ρ)))
  intro π x h
  by_cases hu : φ π x = 0
  · intro f _
    rw [hu, div_zero]
    exact local_rank_bound_of_over _ _
  · obtain ⟨t, htd, ht⟩ := (fd ℂ (C π x).K).param (Q π x)
    exact div_integral_of_order_le_one L _ hu (order_le_one_of_div_integral L _ hu ht (h t (htd.trans (by have := hg π x; omega))))

theorem compatible_section_order_condition (L : Bou_101) (dl : PredicateClosureAxioms) (fd : submodule_model_field_polynomial_condition) (kl : TranscendentalParameterRules) (pb : PlacePredicateRules) {n : Γ.P → ℤ} (hc : TranscendentalParameter Γ C) (first_factor_relation_of_product : SublatticeShiftAndTailConditions n) (hQ : place_family_compatible Γ C Q) (hφ : compatible_field_section Γ C φ) :
    matrix_abs_value Γ fun π x => (Q π x).finrank_le_sum_local_contributions (n π) (φ π x) := by
  obtain ⟨g, tg, hg⟩ := kl.transcendental_place_condition hc
  refine matrix_abs_value.congr ?_ fun π x => order_condition_iff_div_uniformizer L (Q π x) (n π) (φ π x)
  refine kl.exists_polynomial_witness (fun π => 2 * g π + 1) hc (bounded_sum_twice_add_one tg) ?_ fun Γ' ρ t ht =>
    dl.and (matrix_bound_of_value_one L dl fd kl pb (hc.pull ρ) (hQ.pull ρ) ht)
      (matrix_order_nonneg L dl kl pb (hc.pull ρ) (hQ.pull ρ)
        (kl.div (hc.pull ρ) (hφ.pull ρ) (kl.zpow (hc.pull ρ) ht (first_factor_relation_of_product.comp ρ.inertia_action_of_finite_order))))
  rintro π x t ⟨ht, h⟩
  obtain ⟨t', htd, ht'⟩ := (fd ℂ (C π x).K).param (Q π x)
  exact ⟨t', htd.trans (by have := hg π x; omega), ht', (order_iff_div_uniformizer_pow L _ ht' _ _).1 ((order_iff_div_uniformizer_pow L _ ht _ _).2 h)⟩

theorem valuation_zero_of_compatible_section (L : Bou_101) (dl : PredicateClosureAxioms) (kl : TranscendentalParameterRules) (pb : PlacePredicateRules) (hc : TranscendentalParameter Γ C) (hQ : place_family_compatible Γ C Q) (hφ : compatible_field_section Γ C φ) :
    matrix_abs_value Γ fun π x => (Q π x).valuation_pow_degree_le_of_total_degree_le (φ π x) = 0 := by
  refine matrix_abs_value.congr ?_ fun π x => order_zero_iff_zero_or_unit (Q π x) (φ π x)
  exact dl.or (kl.eq hc hφ (kl.zero hc))
    (dl.and (matrix_order_nonneg L dl kl pb hc hQ hφ) (dl.not (pb.zero hc hQ hφ)))

theorem matrix_bound_of_compatible_places (L : Bou_101) (dl : PredicateClosureAxioms) (fd : submodule_model_field_polynomial_condition) (kl : TranscendentalParameterRules) (pb : PlacePredicateRules) {X : ∀ π x, Frame ℂ (C π x).K} (hc : TranscendentalParameter Γ C) (hX : compatible_field_section Γ C fun π x => (X π x).x)
    (hQ : place_family_compatible Γ C Q) : matrix_abs_value Γ fun π x => (X π x).K (Q π x) = 0 := by
  obtain ⟨g, tg, hg⟩ := kl.transcendental_place_condition hc
  refine matrix_abs_value.congr ?_ fun π x => exists_normalized_differential_parameter L (X π x) (Q π x)
  refine kl.exists_polynomial_witness (fun π => 2 * g π + 1) hc (bounded_sum_twice_add_one tg) ?_ fun Γ' ρ u hu =>
    dl.and (matrix_bound_of_value_one L dl fd kl pb (hc.pull ρ) (hQ.pull ρ) hu)
      (valuation_zero_of_compatible_section L dl kl pb (hc.pull ρ) (hQ.pull ρ) (kl.aev_100 (hc.pull ρ) (hX.pull ρ) hu))
  rintro π x u ⟨hu, h⟩
  obtain ⟨t, htd, ht⟩ := (fd ℂ (C π x).K).param (Q π x)
  have e1 := L.field_extension_condition_11 ℂ _ (X π x) (Q π x) u hu
  have e2 := L.field_extension_condition_11 ℂ _ (X π x) (Q π x) t ht
  exact ⟨t, htd.trans (by have := hg π x; omega), ht, by omega⟩

end w_arith.EffectiveForm_1.FiniteGenerators

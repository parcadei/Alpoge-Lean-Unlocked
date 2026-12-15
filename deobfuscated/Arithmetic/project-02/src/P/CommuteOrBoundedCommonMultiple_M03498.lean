import P.PeriodPairSmul_M49963
import P.ValuationEqExpNegOrder_M32220

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

set_option linter.unusedSectionVars false

section Degree

variable {L Ω Y Y' : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup Y] [Module Ω Y] [AddCommGroup Y']
  [Module Ω Y'] (hA : ValuationNormMeanHypotheses) (ht : TrivialPolynomialReduction L t)

include hA ht

theorem projection_eq_zero_of_galois : mul_volume_ball_le_lintegral_of_circle_average (fun _ : AbsoluteValueExtensionPoint L t => (0 : ℝ)) = 0 := (hA.mean L Ω t ht).valuation_extension_condition_77.exists_bounded_local_ideal_expansion

theorem weighted_subspace_height_bot (ν : AbsoluteValueExtensionPoint L t → Y → ℝ≥0) : weighted_subspace_height ν (⊥ : Submodule Ω Y) = 0 := by
  have : IsEmpty (Fin (finrank Ω (⊥ : Submodule Ω Y))) := by rw [finrank_bot]; infer_instance
  simp [weighted_subspace_height, compact_chart_density_gluing, multiplier_one, projection_eq_zero_of_galois hA ht]

theorem bounded_subspace_mono {ν : AbsoluteValueExtensionPoint L t → Y → ℝ≥0} {U U' : Submodule Ω Y} (h : is_bounded_subspace ν U) (h' : U' ≤ U) : is_bounded_subspace ν U' :=
  (hA.degree L Ω t ht Y Y Y).sub ν U U' h h'

theorem weighted_height_le_kernel_add_image {ν : AbsoluteValueExtensionPoint L t → Y → ℝ≥0} {ν' : AbsoluteValueExtensionPoint L t → Y' → ℝ≥0} (f : Y →ₗ[Ω] Y') {U : Submodule Ω Y}
    (h : is_bounded_subspace ν U) (h' : is_bounded_subspace ν' (U.map f)) (hf : ∀ b, ∀ v ∈ U, ν' b (f v) ≤ ν b v) :
    weighted_subspace_height ν U ≤ weighted_subspace_height ν (U ⊓ LinearMap.ker f) + weighted_subspace_height ν' (U.map f) := by
  have := (hA.degree L Ω t ht Y Y' Y).map_le ν ν' f U (fun _ => 1) h h' (fun _ => one_pos)
    (by simp only [multiplier_one]; exact nonsingular_zero_1) (by simpa using hf)
  simp only [multiplier_one, projection_eq_zero_of_galois hA ht] at this
  linarith

theorem valuation_injective_comparison {ν : AbsoluteValueExtensionPoint L t → Y → ℝ≥0} {ν' : AbsoluteValueExtensionPoint L t → Y' → ℝ≥0} (f : Y →ₗ[Ω] Y') {U : Submodule Ω Y}
    (h : is_bounded_subspace ν U) (h' : is_bounded_subspace ν' (U.map f)) (hf : ∀ b, ∀ v ∈ U, ν' b (f v) ≤ ν b v)
    (hi : ∀ v ∈ U, f v = 0 → v = 0) : weighted_subspace_height ν U ≤ weighted_subspace_height ν' (U.map f) := by
  have := weighted_height_le_kernel_add_image hA ht f h h' hf
  rwa [(Submodule.eq_bot_iff (U ⊓ LinearMap.ker f)).mpr fun v wed_100 => hi v wed_100.1 wed_100.2, weighted_subspace_height_bot hA ht, zero_add] at this

omit hA ht in
theorem Pol_100.localized_indicator_weight_sub_eq {l : AbsoluteValueExtensionPoint L t → ℝ≥0} (h : Pol_100 l) (b : AbsoluteValueExtensionPoint L t) : 0 < l b := by
  obtain ⟨c, h0, e⟩ := h.1 b
  rw [← e]
  exact zero_lt_iff.mpr (by simpa using h0)

omit hA ht in
theorem weighted_radius_le_iff {J : Type} [Fintype J] {l : J → AbsoluteValueExtensionPoint L t → ℝ≥0} (h : ∀ j, Pol_100 (l j)) {b : AbsoluteValueExtensionPoint L t} {z : J → Ω}
    {r : ℝ≥0} : exists_rational_shift_diagonal l b z ≤ r ↔ ∀ j, b.1 (z j) ≤ l j b * r := by
  simp only [exists_rational_shift_diagonal, Finset.sup_le_iff, Finset.mem_univ, true_implies]
  exact forall_congr' fun j => by rw [div_le_iff₀ ((h j).localized_indicator_weight_sub_eq b), mul_comm]

end Degree

section FixedPairDecomposition

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F] (hC : Bou_101)

theorem weight_single_1 (P : Place_1 Ω F) (n : ℤ) : CartierDivisor.finrank_adjoin_le_card_of_galois_labels (Finsupp.single P n) = n := by simp [CartierDivisor.finrank_adjoin_le_card_of_galois_labels]

theorem degree_sum_single_eq_card (Z : Finset (Place_1 Ω F)) : CartierDivisor.finrank_adjoin_le_card_of_galois_labels (∑ P ∈ Z, Finsupp.single P 1 : CartierDivisor Ω F) = Z.card := by
  induction Z using Finset.induction_on with
  | empty => simp [CartierDivisor.finrank_adjoin_le_card_of_galois_labels]
  | insert P Z h ih => rw [Finset.sum_insert h, CartierDivisor.support_partial_degree_add, ih, weight_single_1, Finset.card_insert_of_notMem h]; omega

theorem rank_multiple_divisor (n : ℕ) (D : CartierDivisor Ω F) : (n • D).finrank_adjoin_le_card_of_galois_labels = n * D.finrank_adjoin_le_card_of_galois_labels := by
  rw [← CartierDivisor.integral_relation_over_fraction_field, natCast_zsmul]

include hC

theorem logarithmic_bound_mul {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : hol_100 Ω (a * b) = hol_100 Ω a + hol_100 Ω b := by
  ext P
  rw [Finsupp.add_apply, holomorphic_order_eq_valuation_exponent hC.algebraic_relation (mul_ne_zero ha hb), holomorphic_order_eq_valuation_exponent hC.algebraic_relation ha,
    holomorphic_order_eq_valuation_exponent hC.algebraic_relation hb, hC.intermediate_field_polynomial_condition_holds_6 Ω F P a b ha hb]

theorem logarithmic_bound_prod {ι : Type} (s : Finset ι) {a : ι → F} (ha : ∀ i ∈ s, a i ≠ 0) :
    hol_100 Ω (∏ i ∈ s, a i) = ∑ i ∈ s, hol_100 Ω (a i) := by
  induction s using Finset.induction_on with
  | empty => ext P; simp [holomorphic_order_eq_valuation_exponent hC.algebraic_relation, P.neighborhood_condition_prod hC.intermediate_field_polynomial_condition_holds_6]
  | insert i s hi ih =>
    have h' : ∀ j ∈ s, a j ≠ 0 := fun j hj => ha j (by simp [hj])
    rw [Finset.prod_insert hi, Finset.sum_insert hi, logarithmic_bound_mul hC (ha i (by simp)) (Finset.prod_ne_zero_iff.mpr h'),
      ih h']

theorem place_reduction_bound {E : CartierDivisor Ω F} {a : F} (ha : a ∈ galois_double_theta_translate Ω E) (P : Place_1 Ω F) : P.finrank_le_sum_local_contributions 0 (a * P.exists_bounded_homogeneous_reduction ^ E P) := by
  have h := P.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 ((hC.algebraic_extension_condition_1 Ω F E a).mp ha P) (m := E P) (b := P.exists_bounded_homogeneous_reduction ^ E P) (Or.inr (by
    rw [P.valuation_exponent_zpow_1 hC.intermediate_field_polynomial_condition_holds_6 (P.homogeneous_reduction_ne_zero hC.algebraic_extension_condition_3), P.rec_101 hC.algebraic_extension_condition_3, mul_one]))
  rwa [neg_add_cancel] at h

theorem place_product_power_identity {E E' : CartierDivisor Ω F} {a a' : F} (ha : a ∈ galois_double_theta_translate Ω E) (ha' : a' ∈ galois_double_theta_translate Ω E') (P : Place_1 Ω F) :
    P.val (a * a' * P.exists_bounded_homogeneous_reduction ^ (E + E') P) = P.val (a * P.exists_bounded_homogeneous_reduction ^ E P) * P.val (a' * P.exists_bounded_homogeneous_reduction ^ E' P) := by
  rw [← P.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (place_reduction_bound hC ha P) (place_reduction_bound hC ha' P), Finsupp.add_apply,
    zpow_add₀ (P.homogeneous_reduction_ne_zero hC.algebraic_extension_condition_3), mul_mul_mul_comm]

theorem CutOutInWeight_1.card {L : Type} [Field L] [Algebra L Ω] {S : Finset F} {a : F} {Z : Finset (Place_1 Ω F)} (h : CutOutInWeight_1 L S a Z) :
    (Z.card : ℤ) = (exists_monic_division_degree_bound Ω S).finrank_adjoin_le_card_of_galois_labels := by
  rw [← degree_sum_single_eq_card, ← h.2.2, CartierDivisor.support_partial_degree_add, hC.algebra_condition_12 Ω F a h.1, zero_add]

end FixedPairDecomposition

variable {L Ω K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K] [Algebra Ω F]
  [Algebra F K] {t : Ω} {x : K} {y : F} {B : is_metric_interpolant K →ₗ[ℚ] is_metric_interpolant K →ₗ[ℚ] ℝ} [IsAlgClosed K]

theorem ParameterIdentities.dot_singleton_coordinate (hB : SymmetricIntersectionLaws L t x B) {D D' E E' : is_metric_interpolant K} (h : ParameterIdentities L Ω D D') (h' : ParameterIdentities L Ω E E') :
    dot_singleton_coordinate Ω y B D E = dot_singleton_coordinate Ω y B D' E' := by rw [SaturatedSiegelFamilyData.dot_singleton_coordinate, SaturatedSiegelFamilyData.dot_singleton_coordinate, h.both hB h']

theorem ParameterIdentities.commute_or_bounded_common_multiple (hB : SymmetricIntersectionLaws L t x B) {D D' : is_metric_interpolant K} (h : ParameterIdentities L Ω D D') : commute_or_bounded_common_multiple t y B D = commute_or_bounded_common_multiple t y B D' := by
  rw [SaturatedSiegelFamilyData.commute_or_bounded_common_multiple, SaturatedSiegelFamilyData.commute_or_bounded_common_multiple, ParameterIdentities.rfl.dot_singleton_coordinate hB h]

omit [IsAlgClosed K] in
theorem sub_100.sta_101 {N N' : is_metric_interpolant K} {ν : AbsoluteValueExtensionPoint L t → F → ℝ≥0} {U : Submodule Ω F} (h : sub_100 (exists_branched_fibers_and_pullback F N) ν U)
    (e : SamePowerClasses L Ω N N') : sub_100 (exists_branched_fibers_and_pullback F N') ν U :=
  ⟨h.1, fun b V hV φ hφ hn => by
    have := h.2 b V hV φ hφ hn
    simp only [exists_branched_fibers_and_pullback, Set.mem_setOf_eq] at this ⊢
    rwa [← e V hV.over]⟩

theorem AlgebraicCoordinateData.sta_101 (hB : SymmetricIntersectionLaws L t x B) {N N' : is_metric_interpolant K} (h : AlgebraicCoordinateData L t y B N) (e : SamePowerClasses L Ω N' N) : AlgebraicCoordinateData L t y B N' :=
  ⟨h.1.congr e, h.2.trans_eq (ParameterIdentities.rfl.dot_singleton_coordinate hB e.polynomial_expression_bound_map_of_monomials).symm⟩

theorem Loc.local_data_add_nsmul {E : is_metric_interpolant K → CartierDivisor Ω F} {l : is_metric_interpolant K → Place_1 Ω F → AbsoluteValueExtensionPoint L t → ℝ≥0} (h : Loc y B E l) {N A : is_metric_interpolant K}
    (hN : matrix_abs_value L Ω F N) (hA : matrix_abs_value L Ω F A) (j : ℕ) :
    E (N + (j : ℚ) • A) = E N + j • E A ∧ l (N + (j : ℚ) • A) = l N * l A ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨h1, h2⟩ := h.add _ _ (N + ((j + 1 : ℕ) : ℚ) • A) (hN.add (hA.local_data_add_nsmul j)) hA fun V _ => by
      congr 1; push_cast; module
    rw [h1, h2, ih.1, ih.2, succ_nsmul, pow_succ, add_assoc, mul_assoc]
    exact ⟨rfl, rfl⟩

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

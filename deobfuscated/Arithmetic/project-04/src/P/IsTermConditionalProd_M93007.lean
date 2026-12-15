import Mathlib
import P.ValuationPowDegreeLeOfTotalDegreeLe_M62824
import P.EvalEqZeroOfAevalEqZeroOfIndep_M81519
import P.ExistsBoundedLocalIdealExpansion_M91288
import P.CurvePointBound_M13907
import P.ExistsUniformTraceBound_M54329
import P.WeierstrassDerivationSubstitution_M04305

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace residue_matrix_condition_6.C.WeierstrassPolynomials

open Polynomial WeierstrassCurve.Affine residue_matrix_condition_6.V.WeierstrassPolynomials_3

noncomputable section

variable {characteristic_locus : Type} [Field characteristic_locus] [CharZero characteristic_locus] [DecidableEq characteristic_locus]

def is_term_conditional_prod (l : characteristic_locus) (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C] (T : (MarkedLabel l).toAffine.Point) :
    characteristic_locus[X] :=
  ∏ T' ∈ (finite_of_finite_affine_subgroup l C).toFinset.erase T, (X - Polynomial.C (definable_exists_of_reindexing T'))

def valuation_bound_mapped_linear_sum (l : characteristic_locus) (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C] (T : (MarkedLabel l).toAffine.Point) :
    characteristic_locus[X] :=
  ∏ T' ∈ ((finite_of_finite_affine_subgroup l C).toFinset.erase T).erase (-T), (X - Polynomial.C (definable_exists_of_reindexing T'))

def elliptic_quotient_parameter (l : characteristic_locus) (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C] (a : characteristic_locus) : characteristic_locus :=
  a + ∑ T ∈ (finite_of_finite_affine_subgroup l C).toFinset,
    ((derivative (f l)).eval (definable_exists_of_reindexing T) / (a - definable_exists_of_reindexing T) + 2 * (f l).eval (definable_exists_of_reindexing T) / (a - definable_exists_of_reindexing T) ^ 2)

def quotient_curve_label (l : characteristic_locus) (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C] (a : characteristic_locus) : characteristic_locus :=
  1 + ∑ T ∈ (finite_of_finite_affine_subgroup l C).toFinset,
    (-((derivative (f l)).eval (definable_exists_of_reindexing T) / (a - definable_exists_of_reindexing T) ^ 2) - 4 * (f l).eval (definable_exists_of_reindexing T) / (a - definable_exists_of_reindexing T) ^ 3)

def exists_factorial_unit_bound (l : characteristic_locus) (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C] : characteristic_locus[X] :=
  (X - Polynomial.C (elliptic_quotient_parameter l C 0)) * polynomial_ideal_point_set_condition l C +
    ∑ T ∈ (finite_of_finite_affine_subgroup l C).toFinset,
      (Polynomial.C ((derivative (f l)).eval (definable_exists_of_reindexing T)) * is_term_conditional_prod l C T +
        Polynomial.C (2 * (f l).eval (definable_exists_of_reindexing T)) * valuation_bound_mapped_linear_sum l C T)

theorem cubic_eval_eq_zero_of_neg_eq_self (l : characteristic_locus) (T : (MarkedLabel l).toAffine.Point) (h : -T = T) : (f l).eval (definable_exists_of_reindexing T) = 0 := by
  rcases T with _ | ⟨x, y, hxy⟩
  · simp [definable_exists_of_reindexing, eval_cubic_factored]
  · rw [Point.neg_some, Point.some.injEq, WeierstrassEquations.marked_neg_y] at h
    have hy : y = 0 := by linear_combination -h.2 / 2
    have he := WeierstrassEquations.alg_hom_eq_of_separable_pow l hxy
    rw [hy] at he
    simp only [definable_exists_of_reindexing, eval_cubic_factored, exists_adjoin_generator_smul_sq] at he ⊢
    linear_combination -he

theorem controlled_product_identity (l : characteristic_locus) (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C]
    (T : (MarkedLabel l).toAffine.Point) (hT : T ∈ (finite_of_finite_affine_subgroup l C).toFinset) :
    (X - Polynomial.C (definable_exists_of_reindexing T)) * is_term_conditional_prod l C T = polynomial_ideal_point_set_condition l C := by
  rw [is_term_conditional_prod, Finset.mul_prod_erase _ (fun T' => X - Polynomial.C (definable_exists_of_reindexing T')) hT, WeierstrassPolynomials.affine_subgroup_product_formula]

theorem square_mul_subgroup_polynomial (l : characteristic_locus) (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C]
    (T : (MarkedLabel l).toAffine.Point) (hT : T ∈ (finite_of_finite_affine_subgroup l C).toFinset) (hn : -T ≠ T) :
    (X - Polynomial.C (definable_exists_of_reindexing T)) ^ 2 * valuation_bound_mapped_linear_sum l C T = polynomial_ideal_point_set_condition l C := by
  have hm : -T ∈ (finite_of_finite_affine_subgroup l C).toFinset.erase T := by
    rw [Finset.mem_erase]
    refine ⟨hn, ?_⟩
    rw [mem_affine_subgroup_finset] at hT ⊢
    exact ⟨C.neg_mem hT.1, neg_ne_zero.mpr hT.2⟩
  have e := Finset.mul_prod_erase _ (fun T' => (X - Polynomial.C (definable_exists_of_reindexing T'))) hm
  rw [← controlled_product_identity l C T hT, is_term_conditional_prod, ← e, valuation_bound_mapped_linear_sum, reindexing_value_neg]
  ring

theorem weighted_fraction_identity (D D' u p1 bracket_quadratic_form_le p2 definable_formula_exists_arrays d e : characteristic_locus) (hu : u ≠ 0) (h1 : u * p1 = D) (h2 : p1 + u * bracket_quadratic_form_le = D')
    (neg_three_quarters_lt_im : (u ^ 2 * p2 = D ∧ 2 * u * p2 + u ^ 2 * definable_formula_exists_arrays = D') ∨ e = 0) :
    d * p1 + 2 * e * p2 = D * (d / u + 2 * e / u ^ 2) ∧
      d * bracket_quadratic_form_le + 2 * e * definable_formula_exists_arrays = D' * (d / u + 2 * e / u ^ 2) + D * (-(d / u ^ 2) - 4 * e / u ^ 3) := by
  subst h1 h2
  have tangent_size_one_of_height_axioms : bracket_quadratic_form_le * u = u * bracket_quadratic_form_le := by ring
  rcases neg_three_quarters_lt_im with ⟨h3, h4⟩ | rfl
  · have hp2 : p2 * u = p1 := by
      apply mul_left_cancel₀ hu
      linear_combination h3
    have rat_norm_inv_two_le_one : definable_formula_exists_arrays * u ^ 2 = u * bracket_quadratic_form_le - p1 := by linear_combination h4 - 2 * hp2
    have real_matrix_estimate_1 : p2 = p1 / u := by rw [eq_div_iff hu]; exact hp2
    have scaled_matrix_intertwining : definable_formula_exists_arrays = (u * bracket_quadratic_form_le - p1) / u ^ 2 := by rw [eq_div_iff (pow_ne_zero 2 hu)]; exact rat_norm_inv_two_le_one
    rw [real_matrix_estimate_1, scaled_matrix_intertwining]
    constructor <;> (field_simp; try ring)
  · constructor <;> (field_simp; try ring)

theorem nat_degree_eq_subgroup_card (l : characteristic_locus) (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C] :
    (polynomial_ideal_point_set_condition l C).Monic ∧ (polynomial_ideal_point_set_condition l C).natDegree = (finite_of_finite_affine_subgroup l C).toFinset.card := by
  rw [WeierstrassPolynomials.affine_subgroup_product_formula]
  refine ⟨monic_prod_of_monic _ _ fun T _ => monic_X_sub_C _, ?_⟩
  rw [natDegree_prod_of_monic _ _ fun T _ => monic_X_sub_C _]
  simp

theorem nat_degree_subgroup_sum_le (l : characteristic_locus) (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C]
    (T : (MarkedLabel l).toAffine.Point) :
    (is_term_conditional_prod l C T).natDegree ≤ (finite_of_finite_affine_subgroup l C).toFinset.card ∧
      (valuation_bound_mapped_linear_sum l C T).natDegree ≤ (finite_of_finite_affine_subgroup l C).toFinset.card := by
  constructor
  · rw [is_term_conditional_prod, natDegree_prod_of_monic _ _ fun T _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    exact Finset.card_erase_le
  · rw [valuation_bound_mapped_linear_sum, natDegree_prod_of_monic _ _ fun T _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    exact (Finset.card_erase_le).trans Finset.card_erase_le

theorem nat_degree_subgroup_numerator (l : characteristic_locus) (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C] :
    (exists_factorial_unit_bound l C).Monic ∧ (exists_factorial_unit_bound l C).natDegree = (finite_of_finite_affine_subgroup l C).toFinset.card + 1 := by
  obtain ⟨hm, hd⟩ := nat_degree_eq_subgroup_card l C
  have hlead : ((X - Polynomial.C (elliptic_quotient_parameter l C 0)) * polynomial_ideal_point_set_condition l C).Monic := (monic_X_sub_C _).mul hm
  have h_diff_61 : ((X - Polynomial.C (elliptic_quotient_parameter l C 0)) * polynomial_ideal_point_set_condition l C).natDegree =
      (finite_of_finite_affine_subgroup l C).toFinset.card + 1 := by
    rw [(monic_X_sub_C _).natDegree_mul hm, natDegree_X_sub_C, hd, add_comm]
  have hs : (∑ T ∈ (finite_of_finite_affine_subgroup l C).toFinset,
      (Polynomial.C ((derivative (f l)).eval (definable_exists_of_reindexing T)) * is_term_conditional_prod l C T +
        Polynomial.C (2 * (f l).eval (definable_exists_of_reindexing T)) * valuation_bound_mapped_linear_sum l C T)).natDegree ≤
        (finite_of_finite_affine_subgroup l C).toFinset.card := by
    apply natDegree_sum_le_of_forall_le
    intro T _
    obtain ⟨h1, h2⟩ := nat_degree_subgroup_sum_le l C T
    exact natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans h1)
      ((natDegree_C_mul_le _ _).trans h2)
  have hlt : (∑ T ∈ (finite_of_finite_affine_subgroup l C).toFinset,
      (Polynomial.C ((derivative (f l)).eval (definable_exists_of_reindexing T)) * is_term_conditional_prod l C T +
        Polynomial.C (2 * (f l).eval (definable_exists_of_reindexing T)) * valuation_bound_mapped_linear_sum l C T)).degree <
        ((X - Polynomial.C (elliptic_quotient_parameter l C 0)) * polynomial_ideal_point_set_condition l C).degree := by
    apply degree_lt_degree
    rw [h_diff_61]; omega
  refine ⟨hlead.add_of_left hlt, ?_⟩
  rw [exists_factorial_unit_bound, natDegree_add_eq_left_of_degree_lt hlt, h_diff_61]

theorem torsion_product_formula (l : characteristic_locus) (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C] (a : characteristic_locus) :
    (polynomial_ideal_point_set_condition l C).eval a = ∏ T ∈ (finite_of_finite_affine_subgroup l C).toFinset, (a - definable_exists_of_reindexing T) := by
  rw [WeierstrassPolynomials.affine_subgroup_product_formula, eval_prod]
  simp

theorem derivative_fraction_identity (l : characteristic_locus) (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C] (a : characteristic_locus)
    (T : (MarkedLabel l).toAffine.Point) (hT : T ∈ (finite_of_finite_affine_subgroup l C).toFinset) (hu : a - definable_exists_of_reindexing T ≠ 0) :
    (Polynomial.C ((derivative (f l)).eval (definable_exists_of_reindexing T)) * is_term_conditional_prod l C T +
        Polynomial.C (2 * (f l).eval (definable_exists_of_reindexing T)) * valuation_bound_mapped_linear_sum l C T).eval a =
      (polynomial_ideal_point_set_condition l C).eval a * ((derivative (f l)).eval (definable_exists_of_reindexing T) / (a - definable_exists_of_reindexing T) +
        2 * (f l).eval (definable_exists_of_reindexing T) / (a - definable_exists_of_reindexing T) ^ 2) ∧
    (derivative (Polynomial.C ((derivative (f l)).eval (definable_exists_of_reindexing T)) * is_term_conditional_prod l C T +
        Polynomial.C (2 * (f l).eval (definable_exists_of_reindexing T)) * valuation_bound_mapped_linear_sum l C T)).eval a =
      (derivative (polynomial_ideal_point_set_condition l C)).eval a * ((derivative (f l)).eval (definable_exists_of_reindexing T) / (a - definable_exists_of_reindexing T) +
        2 * (f l).eval (definable_exists_of_reindexing T) / (a - definable_exists_of_reindexing T) ^ 2) +
      (polynomial_ideal_point_set_condition l C).eval a * (-((derivative (f l)).eval (definable_exists_of_reindexing T) / (a - definable_exists_of_reindexing T) ^ 2) -
        4 * (f l).eval (definable_exists_of_reindexing T) / (a - definable_exists_of_reindexing T) ^ 3) := by
  have e1 := controlled_product_identity l C T hT
  have h1 := congrArg (eval a) e1
  have h2 := congrArg (fun p => (derivative p).eval a) e1
  simp only [eval_mul, eval_sub, eval_X, eval_C, derivative_mul, derivative_sub, derivative_X,
    derivative_C, eval_add, sub_zero, one_mul] at h1 h2
  have neg_three_quarters_lt_im : ((a - definable_exists_of_reindexing T) ^ 2 * (valuation_bound_mapped_linear_sum l C T).eval a = (polynomial_ideal_point_set_condition l C).eval a ∧
      2 * (a - definable_exists_of_reindexing T) * (valuation_bound_mapped_linear_sum l C T).eval a + (a - definable_exists_of_reindexing T) ^ 2 * (derivative (valuation_bound_mapped_linear_sum l C T)).eval a =
        (derivative (polynomial_ideal_point_set_condition l C)).eval a) ∨ (f l).eval (definable_exists_of_reindexing T) = 0 := by
    by_cases hn : -T = T
    · exact Or.inr (cubic_eval_eq_zero_of_neg_eq_self l T hn)
    · left
      have e2 := square_mul_subgroup_polynomial l C T hT hn
      have h3 := congrArg (eval a) e2
      have h4 := congrArg (fun p => (derivative p).eval a) e2
      simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] at h3
      simp only [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
        eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_zero, mul_one,
        Nat.cast_ofNat] at h4
      refine ⟨h3, ?_⟩
      linear_combination h4
  obtain ⟨r1, r2⟩ := weighted_fraction_identity _ _ _ _ _ _ _ ((derivative (f l)).eval (definable_exists_of_reindexing T)) ((f l).eval (definable_exists_of_reindexing T)) hu
    h1 h2 neg_three_quarters_lt_im
  refine ⟨?_, ?_⟩
  · simp only [eval_add, eval_mul, eval_C]
    linear_combination r1
  · simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add, eval_add, eval_mul,
      eval_C]
    linear_combination r2

theorem elliptic_quotient_difference (l : characteristic_locus) (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C] (a : characteristic_locus)
    (ha : ∀ T ∈ (finite_of_finite_affine_subgroup l C).toFinset, a - definable_exists_of_reindexing T ≠ 0) :
    (exists_factorial_unit_bound l C).eval a = (polynomial_ideal_point_set_condition l C).eval a * (elliptic_quotient_parameter l C a - elliptic_quotient_parameter l C 0) ∧
      (derivative (exists_factorial_unit_bound l C)).eval a =
        (derivative (polynomial_ideal_point_set_condition l C)).eval a * (elliptic_quotient_parameter l C a - elliptic_quotient_parameter l C 0) + (polynomial_ideal_point_set_condition l C).eval a * quotient_curve_label l C a := by
  have key := fun T hT => derivative_fraction_identity l C a T hT (ha T hT)
  constructor
  · rw [exists_factorial_unit_bound, eval_add, eval_finsetSum, Finset.sum_congr rfl (fun T hT => (key T hT).1),
      ← Finset.mul_sum]
    simp only [eval_mul, eval_sub, eval_X, eval_C, elliptic_quotient_parameter]
    ring
  · rw [exists_factorial_unit_bound, derivative_add, derivative_sum, eval_add, eval_finsetSum,
      Finset.sum_congr rfl (fun T hT => (key T hT).2), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, eval_add, eval_mul,
      eval_sub, eval_X, eval_C, elliptic_quotient_parameter, quotient_curve_label, sub_zero, one_mul]
    ring

theorem neg_paired_data_eq (l : characteristic_locus) (hl : l ≠ 0) : -paired_compatibility_data l hl = paired_compatibility_data l hl := by
  rw [paired_compatibility_data, Point.neg_some, Point.some.injEq, WeierstrassEquations.marked_neg_y]
  simp

theorem y_neg_1 (l : characteristic_locus) (P : (MarkedLabel l).toAffine.Point) : V.derivation_expansion_with_integral_remainder (-P) = -V.derivation_expansion_with_integral_remainder P := by
  rcases P with _ | ⟨x, y, h⟩
  · show V.derivation_expansion_with_integral_remainder (-(0 : (MarkedLabel l).toAffine.Point)) = -V.derivation_expansion_with_integral_remainder (0 : (MarkedLabel l).toAffine.Point)
    rw [neg_zero]
    show (0 : characteristic_locus) = -0
    simp
  · rw [Point.neg_some]
    simp [V.derivation_expansion_with_integral_remainder, MarkedLabel]

theorem neg_eq_self_of_y_eq_zero (l : characteristic_locus) (P : (MarkedLabel l).toAffine.Point) (h : V.derivation_expansion_with_integral_remainder P = 0) : -P = P := by
  rcases P with _ | ⟨x, y, hh⟩
  · rfl
  · simp only [V.derivation_expansion_with_integral_remainder] at h
    subst h
    rw [Point.neg_some, Point.some.injEq, WeierstrassEquations.marked_neg_y]
    simp

theorem eq_or_eq_neg_of_x_eq_3 (l : characteristic_locus) (P Q : (MarkedLabel l).toAffine.Point) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (h : definable_exists_of_reindexing P = definable_exists_of_reindexing Q) : P = Q ∨ P = -Q := by
  rcases P with _ | ⟨x1, mixed_anticommutator_eq_scaled_delta, h1⟩
  · exact absurd rfl hP
  rcases Q with _ | ⟨deformed_anticommutator, y2, h2⟩
  · exact absurd rfl hQ
  simp only [definable_exists_of_reindexing] at h
  subst h
  rcases Y_eq_of_X_eq h1.1 h2.1 rfl with rfl | rfl
  · left; rfl
  · right; rw [Point.neg_some]

theorem base_change_parameter_eq (l : characteristic_locus) (P : (MarkedLabel l).toAffine.Point) : definable_exists_of_reindexing (V.eval_eq_zero_of_aeval_eq_zero_of_indep l characteristic_locus P) = definable_exists_of_reindexing P := by
  rcases P with _ | ⟨x, y, h⟩ <;> rfl

theorem y_base_change (l : characteristic_locus) (P : (MarkedLabel l).toAffine.Point) : V.derivation_expansion_with_integral_remainder (V.eval_eq_zero_of_aeval_eq_zero_of_indep l characteristic_locus P) = V.derivation_expansion_with_integral_remainder P := by
  rcases P with _ | ⟨x, y, h⟩ <;> rfl

theorem base_change_injective (l : characteristic_locus) : Function.Injective (V.eval_eq_zero_of_aeval_eq_zero_of_indep l characteristic_locus) := Point.map_injective _

theorem y_translate_eq_zero (l : characteristic_locus) (hl : l ≠ 0) (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C] :
    ∑ᶠ T ∈ (C : Set (MarkedLabel l).toAffine.Point), V.derivation_expansion_with_integral_remainder (paired_compatibility_data l hl + T) = 0 := by
  have hb : Set.BijOn (fun T : (MarkedLabel l).toAffine.Point => -T) (C : Set _) (C : Set _) :=
    ⟨fun T hT => C.neg_mem hT, fun a _ b _ h => neg_injective h,
      fun T hT => ⟨-T, C.neg_mem hT, neg_neg T⟩⟩
  have e := finsum_mem_eq_of_bijOn (f := fun T => V.derivation_expansion_with_integral_remainder (paired_compatibility_data l hl + -T))
    (g := fun T => V.derivation_expansion_with_integral_remainder (paired_compatibility_data l hl + T)) _ hb (fun T _ => rfl)
  have h2 : ∀ T, V.derivation_expansion_with_integral_remainder (paired_compatibility_data l hl + -T) = -V.derivation_expansion_with_integral_remainder (paired_compatibility_data l hl + T) := fun T => by
    rw [← y_neg_1, neg_add, neg_paired_data_eq]
  simp only [h2] at e
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _),
    finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _), Finset.sum_neg_distrib] at e
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
  have e' : (2 : characteristic_locus) * ∑ T ∈ (Set.toFinite (C : Set (MarkedLabel l).toAffine.Point)).toFinset,
      V.derivation_expansion_with_integral_remainder (paired_compatibility_data l hl + T) = 0 := by linear_combination -e
  exact (mul_eq_zero.mp e').resolve_left two_ne_zero

theorem algebra_map_self_apply (x : characteristic_locus) : algebraMap characteristic_locus characteristic_locus x = x := rfl

theorem subgroup_product_formula (l : characteristic_locus) (hl : l ≠ 0) (h1 : l ≠ 1) (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C]
    (he : paired_compatibility_data l hl ∉ C) (U : (MarkedLabel l).toAffine.Point) (hU : U ∈ C) :
    (∀ T ∈ (finite_of_finite_affine_subgroup l C).toFinset, definable_exists_of_reindexing (paired_compatibility_data l hl + U) - definable_exists_of_reindexing T ≠ 0) ∧
      elliptic_quotient_parameter l C (definable_exists_of_reindexing (paired_compatibility_data l hl + U)) =
        ∑ᶠ T ∈ (C : Set (MarkedLabel l).toAffine.Point), definable_exists_of_reindexing (paired_compatibility_data l hl + T) -
          ∑ T ∈ (finite_of_finite_affine_subgroup l C).toFinset, definable_exists_of_reindexing T ∧
      (-U ≠ U → quotient_curve_label l C (definable_exists_of_reindexing (paired_compatibility_data l hl + U)) = 0) := by
  have hSC : ∀ T ∈ C, V.eval_eq_zero_of_aeval_eq_zero_of_indep l characteristic_locus (paired_compatibility_data l hl + U) ≠ V.eval_eq_zero_of_aeval_eq_zero_of_indep l characteristic_locus T := by
    intro T hT h
    apply he
    have h' := base_change_injective l h
    have : paired_compatibility_data l hl = T - U := by rw [← h']; abel
    rw [this]
    exact C.sub_mem hT hU
  obtain ⟨-, key⟩ := nonzero_of_avoids_subgroup l C _ hSC
  have ha : ∀ T ∈ (finite_of_finite_affine_subgroup l C).toFinset, definable_exists_of_reindexing (paired_compatibility_data l hl + U) - definable_exists_of_reindexing T ≠ 0 := by
    intro T hT
    have := (key T hT).1
    simpa only [base_change_parameter_eq, algebra_map_self_apply] using this
  have hrep := lattice_translation_identity l C (definable_exists_of_reindexing (V.eval_eq_zero_of_aeval_eq_zero_of_indep l characteristic_locus (paired_compatibility_data l hl + U))) (fun T hT => (key T hT).1)
  have ev := hrep.eval_binary_homogeneous_form
  have hx := eval_rat_func_of_disjoint l hl h1 C _ hSC
  have hy := V.rational_field_criterion characteristic_locus l hl h1 C characteristic_locus _ hSC
  have tr : ∀ {M : Type} [AddCommMonoid M] (g : (MarkedLabel l).toAffine.Point → M),
      ∑ᶠ T ∈ (C : Set (MarkedLabel l).toAffine.Point), g (paired_compatibility_data l hl + U + T) =
        ∑ᶠ T ∈ (C : Set (MarkedLabel l).toAffine.Point), g (paired_compatibility_data l hl + T) := by
    intro M _ g
    have := finsum_affine_points l C U hU (fun P => g (paired_compatibility_data l hl + P))
    simpa [add_assoc] using this
  have h_le_6888 : ∀ T, V.eval_eq_zero_of_aeval_eq_zero_of_indep l characteristic_locus (paired_compatibility_data l hl + U) + V.eval_eq_zero_of_aeval_eq_zero_of_indep l characteristic_locus T = V.eval_eq_zero_of_aeval_eq_zero_of_indep l characteristic_locus (paired_compatibility_data l hl + U + T) :=
    fun T => (map_add _ _ _).symm
  simp only [h_le_6888, base_change_parameter_eq, y_base_change, algebra_map_self_apply] at ev hx hy
  rw [tr (fun P => definable_exists_of_reindexing P)] at hx
  rw [tr (fun P => V.derivation_expansion_with_integral_remainder P), y_translate_eq_zero] at hy
  refine ⟨ha, ?_, ?_⟩
  · rw [← hx, ev.1, elliptic_quotient_parameter]
  · intro hn
    have hy0 : V.derivation_expansion_with_integral_remainder (paired_compatibility_data l hl + U) ≠ 0 := by
      intro h0
      apply hn
      have := neg_eq_self_of_y_eq_zero l _ h0
      rw [neg_add, neg_paired_data_eq] at this
      exact add_left_cancel this
    rw [ev.2] at hy
    have := (mul_eq_zero.mp hy).resolve_left hy0
    rw [← this, quotient_curve_label]

theorem quotient_curve_product_formula (l : characteristic_locus) (hl : l ≠ 0) (h1 : l ≠ 1) (C : AddSubgroup (MarkedLabel l).toAffine.Point)
    [Finite C] (he : paired_compatibility_data l hl ∉ C) :
    (∀ T ∈ (finite_of_finite_affine_subgroup l C).toFinset, 0 - definable_exists_of_reindexing T ≠ 0) ∧
    quotient_curve_label l C 0 * ∏ T ∈ (finite_of_finite_affine_subgroup l C).toFinset, (0 - definable_exists_of_reindexing T) =
      ∏ T ∈ (finite_of_finite_affine_subgroup l C).toFinset, (0 - definable_exists_of_reindexing (paired_compatibility_data l hl + T)) := by
  set ChainMatrixConditions := (Set.toFinite (C : Set (MarkedLabel l).toAffine.Point)).toFinset with h_arg_623
  have hCf : ∀ U, U ∈ ChainMatrixConditions ↔ U ∈ C := by simp [ChainMatrixConditions]
  have hCs : ChainMatrixConditions.erase 0 = (finite_of_finite_affine_subgroup l C).toFinset := by
    ext T
    rw [Finset.mem_erase, hCf, mem_affine_subgroup_finset, and_comm]
  have hx0 : definable_exists_of_reindexing (paired_compatibility_data l hl + 0) = 0 := by rw [add_zero]; rfl
  obtain ⟨ha0, height_cons_one_le_sum, -⟩ := subgroup_product_formula l hl h1 C he 0 C.zero_mem
  rw [hx0] at ha0 height_cons_one_le_sum
  obtain ⟨h_monic_17, exists_weighted_homogeneous_monic_relation⟩ := nat_degree_subgroup_numerator l C
  have hpn0 : exists_factorial_unit_bound l C ≠ 0 := h_monic_17.ne_zero
  set g : (MarkedLabel l).toAffine.Point → characteristic_locus := fun U => definable_exists_of_reindexing (paired_compatibility_data l hl + U) with hg
  have h_ne_zero_207 : ∀ U ∈ C, paired_compatibility_data l hl + U ≠ 0 := by
    intro U hU h
    apply he
    rw [eq_neg_of_add_eq_zero_left h]
    exact C.neg_mem hU
  have hle : ChainMatrixConditions.val.map g ≤ (exists_factorial_unit_bound l C).roots := by
    rw [Multiset.le_iff_count]
    intro a
    rw [count_roots, Multiset.count_map]
    by_cases hex : ∃ threshold_subspace_1 ∈ C, a = g threshold_subspace_1
    · obtain ⟨threshold_subspace_1, h_loc_10578, rfl⟩ := hex
      obtain ⟨haU, hvU, h_mem_1579⟩ := subgroup_product_formula l hl h1 C he threshold_subspace_1 h_loc_10578
      have hpe := elliptic_quotient_difference l C (g threshold_subspace_1) haU
      have scaled_root_bound : (exists_factorial_unit_bound l C).IsRoot (g threshold_subspace_1) := by
        rw [IsRoot, hpe.1, hg]
        simp only
        rw [hvU, ← height_cons_one_le_sum, sub_self, mul_zero]
      have hsub : ChainMatrixConditions.filter (fun U => g threshold_subspace_1 = g U) ⊆ {threshold_subspace_1, -threshold_subspace_1} := by
        intro U hU
        rw [Finset.mem_filter, hCf] at hU
        rw [Finset.mem_insert, Finset.mem_singleton]
        rcases eq_or_eq_neg_of_x_eq_3 l _ _ (h_ne_zero_207 U hU.1) (h_ne_zero_207 threshold_subspace_1 h_loc_10578) hU.2.symm with h | h
        · exact Or.inl (add_left_cancel h)
        · rw [neg_add, neg_paired_data_eq] at h
          exact Or.inr (add_left_cancel h)
      have hc : (Multiset.filter (fun U => g threshold_subspace_1 = g U) ChainMatrixConditions.val).card ≤ ({threshold_subspace_1, -threshold_subspace_1} : Finset _).card :=
        Finset.card_le_card hsub
      by_cases hn : -threshold_subspace_1 = threshold_subspace_1
      · rw [hn, Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.card_singleton] at hc
        exact hc.trans ((rootMultiplicity_pos hpn0).mpr scaled_root_bound)
      · rw [Finset.card_pair (fun h => hn h.symm)] at hc
        have has_deriv_at_radial_eval : (derivative (exists_factorial_unit_bound l C)).IsRoot (g threshold_subspace_1) := by
          rw [IsRoot, hpe.2, hg]
          simp only
          rw [hvU, ← height_cons_one_le_sum, sub_self, mul_zero, h_mem_1579 hn, mul_zero, add_zero]
        exact hc.trans ((one_lt_rootMultiplicity_iff_isRoot hpn0).mpr ⟨scaled_root_bound, has_deriv_at_radial_eval⟩)
    · have : Multiset.filter (fun U => a = g U) ChainMatrixConditions.val = 0 := by
        rw [Multiset.filter_eq_nil]
        intro U hU h
        exact hex ⟨U, (hCf U).mp hU, h⟩
      rw [this]
      exact Nat.zero_le _
  have h_loc_8233 : (0 : (MarkedLabel l).toAffine.Point) ∈ ChainMatrixConditions := (hCf 0).mpr C.zero_mem
  have h_loc_24599 : ChainMatrixConditions.card = (finite_of_finite_affine_subgroup l C).toFinset.card + 1 := by
    rw [← hCs, Finset.card_erase_of_mem h_loc_8233]
    have := Finset.card_pos.mpr ⟨0, h_loc_8233⟩
    omega
  have hroots : ChainMatrixConditions.val.map g = (exists_factorial_unit_bound l C).roots :=
    Multiset.eq_of_le_of_card_le hle
      (by rw [Multiset.card_map, Finset.card_val, h_loc_24599, ← exists_weighted_homogeneous_monic_relation]; exact card_roots' _)
  have hfac := prod_multiset_X_sub_C_of_monic_of_roots_card_eq h_monic_17
    (by rw [← hroots, Multiset.card_map, Finset.card_val, h_loc_24599, exists_weighted_homogeneous_monic_relation])
  rw [← hroots, Multiset.map_map] at hfac
  have height_bound_prod : (Multiset.map ((fun a => X - Polynomial.C a) ∘ g) ChainMatrixConditions.val).prod =
      X * ∏ T ∈ (finite_of_finite_affine_subgroup l C).toFinset, (X - Polynomial.C (g T)) := by
    change ∏ U ∈ ChainMatrixConditions, (X - Polynomial.C (g U)) = _
    rw [← Finset.mul_prod_erase ChainMatrixConditions (fun U => X - Polynomial.C (g U)) h_loc_8233, hCs]
    simp only [hg, hx0, map_zero, sub_zero]
  refine ⟨ha0, ?_⟩
  have hd := (elliptic_quotient_difference l C 0 ha0).2
  rw [← hfac, height_bound_prod, sub_self, mul_zero, zero_add, torsion_product_formula] at hd
  simp only [derivative_mul, derivative_X, one_mul, eval_add, eval_mul, eval_X, zero_mul, add_zero,
    eval_prod, eval_sub, eval_C] at hd
  rw [mul_comm, ← hd]

end

end residue_matrix_condition_6.C.WeierstrassPolynomials

namespace residue_matrix_condition_6.C

open Polynomial residue_matrix_condition_6.V.WeierstrassPolynomials_3 residue_matrix_condition_6.C.WeierstrassPolynomials

theorem field_structure_theorem : weierstrass_arithmetic_condition_3 := by
  intro characteristic_locus _ _ _ l hl h1 C _ he
  obtain ⟨ha0, hm⟩ := quotient_curve_product_formula l hl h1 C he
  have eva_108 : ∀ T ∈ (finite_of_finite_affine_subgroup l C).toFinset, definable_exists_of_reindexing T ≠ 0 := fun T hT h =>
    ha0 T hT (by rw [h, sub_zero])
  have h_loc_6437 : ∀ T ∈ (finite_of_finite_affine_subgroup l C).toFinset, definable_exists_of_reindexing (T + paired_compatibility_data l hl) = l / definable_exists_of_reindexing T := by
    intro T hT
    rw [mem_affine_subgroup_finset] at hT
    exact weierstrass_reduction_condition_holds_4 characteristic_locus l hl h1 T hT.2 (fun h => he (h ▸ hT.1))
  have hD : ∏ T ∈ (finite_of_finite_affine_subgroup l C).toFinset, (0 - definable_exists_of_reindexing T) ≠ 0 := Finset.prod_ne_zero_iff.mpr ha0
  have hw : quotient_curve_label l C 0 = ∏ T ∈ (finite_of_finite_affine_subgroup l C).toFinset, (l / definable_exists_of_reindexing T ^ 2) := by
    rw [eq_div_of_mul_eq hD hm, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun T hT => ?_
    rw [add_comm, h_loc_6437 T hT]
    have := eva_108 T hT
    field_simp
    ring
  rw [WeierstrassPolynomials.weierstrass_derivation_substitution, ← hw, quotient_curve_label, finsum_mem_eq_finite_toFinset_sum _ (finite_of_finite_affine_subgroup l C), valuation_exponent_eq_of_agree]
  have key : ∀ T ∈ (finite_of_finite_affine_subgroup l C).toFinset,
      l * (-((derivative (f l)).eval (definable_exists_of_reindexing T) / (0 - definable_exists_of_reindexing T) ^ 2) - 4 * (f l).eval (definable_exists_of_reindexing T) / (0 - definable_exists_of_reindexing T) ^ 3) =
        l + (2 * exists_adjoin_generator_smul_sq l * definable_exists_of_reindexing (T + paired_compatibility_data l hl) + 3 * definable_exists_of_reindexing (T + paired_compatibility_data l hl) ^ 2) := by
    intro T hT
    rw [h_loc_6437 T hT, eval_cubic_factored, legendre_cubic_derivative_eval, exists_adjoin_generator_smul_sq]
    have := eva_108 T hT
    field_simp
    ring
  rw [mul_add, Finset.mul_sum, Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul]
  push_cast
  ring

end residue_matrix_condition_6.C

import Mathlib
import P.ShiftedMatrixEntry_M56058
import P.ModularRingConditionHolds_M22680
import P.PolynomialRingProperty_M49594
import P.EvalEqZeroOfAevalEqZeroOfIndep_M81519
import P.PolynomialJacobianCondition_M28102
import P.LocalValuationFieldCondition_M10295

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.L.WeierstrassReduction_4

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Ring

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 mixed_anticommutator_eq_scaled_delta : L) (hx : x1 ∈ O) (hy : mixed_anticommutator_eq_scaled_delta ∈ O)

theorem weighted_coordinate_is_local_ring : IsLocalRing (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) :=
  inferInstanceAs (IsLocalRing (Localization.AtPrime (matrix_tuple_value O x1 mixed_anticommutator_eq_scaled_delta hx hy)))

theorem weighted_coordinate_scalar_tower : IsScalarTower O (MvPolynomial (Fin 2) O) (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) :=
  inferInstanceAs (IsScalarTower O (MvPolynomial (Fin 2) O) (Localization.AtPrime (matrix_tuple_value O x1 mixed_anticommutator_eq_scaled_delta hx hy)))

theorem map_term_eval (q : MvPolynomial (Fin 2) O) :
    scaling_eq_zero_of_mul_vec_eq_zero O x1 mixed_anticommutator_eq_scaled_delta hx hy (algebraMap (MvPolynomial (Fin 2) O) (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) q) = is_term_eval O x1 mixed_anticommutator_eq_scaled_delta hx hy q :=
  IsLocalization.lift_eq _ _

theorem first_weighted_coordinate_cast : ((scaling_eq_zero_of_mul_vec_eq_zero O x1 mixed_anticommutator_eq_scaled_delta hx hy (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy) : O) : L) = x1 := by
  rw [weighted_polynomial_element, map_term_eval, is_term_eval, MvPolynomial.eval_X]; rfl

theorem second_weighted_coordinate_cast : ((scaling_eq_zero_of_mul_vec_eq_zero O x1 mixed_anticommutator_eq_scaled_delta hx hy (shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy) : O) : L) = mixed_anticommutator_eq_scaled_delta := by
  rw [shi_101, map_term_eval, is_term_eval, MvPolynomial.eval_X]; rfl

theorem is_unit_of_scaling_is_unit (u : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) (hu : IsUnit (scaling_eq_zero_of_mul_vec_eq_zero O x1 mixed_anticommutator_eq_scaled_delta hx hy u)) : IsUnit u := by
  have := weighted_coordinate_is_local_ring O x1 mixed_anticommutator_eq_scaled_delta hx hy
  by_contra hn
  have hm : u ∈ IsLocalRing.maximalIdeal (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) := hn
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (matrix_tuple_value O x1 mixed_anticommutator_eq_scaled_delta hx hy) (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy)] at hm
  have hle : Ideal.map (algebraMap (MvPolynomial (Fin 2) O) (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy)) (matrix_tuple_value O x1 mixed_anticommutator_eq_scaled_delta hx hy) ≤
      RingHom.ker ((IsLocalRing.residue O).comp (scaling_eq_zero_of_mul_vec_eq_zero O x1 mixed_anticommutator_eq_scaled_delta hx hy)) := by
    rw [Ideal.map_le_iff_le_comap]
    intro q hq
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, map_term_eval]
    exact hq
  have h0 := hle hm
  rw [RingHom.mem_ker, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff] at h0
  exact h0 hu

end Ring

theorem map_ring_inverse {A E : Type} [CommRing A] [Field E] (α : A →+* E) (u : A) (hu : IsUnit u) :
    α (Ring.inverse u) = (α u)⁻¹ := by
  have h := congrArg α (Ring.mul_inverse_cancel u hu)
  rw [map_mul, map_one] at h
  exact (inv_eq_of_mul_eq_one_right h).symm

theorem ring_inverse_is_unit {A : Type} [CommRing A] (u : A) (hu : IsUnit u) : IsUnit (Ring.inverse u) := by
  obtain ⟨v, rfl⟩ := hu
  rw [Ring.inverse_unit]
  exact Units.isUnit _

theorem derivation_ring_inverse {A : Type} [CommRing A] (d : Derivation ℤ A A) (u : A) (hu : IsUnit u) :
    d (Ring.inverse u) = -(Ring.inverse u) ^ 2 * d u := by
  have h := congrArg d (Ring.mul_inverse_cancel u hu)
  rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
  have hi := Ring.inverse_mul_cancel u hu
  linear_combination (Ring.inverse u) * h - d (Ring.inverse u) * hi

def derivation_taylor_hom {A L : Type} [CommRing A] [CommRing L] [Algebra ℚ L] (D : Derivation ℤ A A) (α : A →+* L) :
    A →+* PowerSeries L where
  toFun := residue_matrix_condition_6.G.derivation_taylor_series D α
  map_one' := by
    obtain ⟨Φ, hΦ⟩ := (residue_matrix_condition_6.G.polynomial_ring_property_1 A L D α).1
    rw [← hΦ, map_one]
  map_mul' a b := by
    obtain ⟨Φ, hΦ⟩ := (residue_matrix_condition_6.G.polynomial_ring_property_1 A L D α).1
    simp only [← hΦ, map_mul]
  map_zero' := by
    obtain ⟨Φ, hΦ⟩ := (residue_matrix_condition_6.G.polynomial_ring_property_1 A L D α).1
    rw [← hΦ, map_zero]
  map_add' a b := by
    obtain ⟨Φ, hΦ⟩ := (residue_matrix_condition_6.G.polynomial_ring_property_1 A L D α).1
    simp only [← hΦ, map_add]

theorem ring_series_eq_derivation_taylor {A L : Type} [CommRing A] [CommRing L] [Algebra ℚ L] (D : Derivation ℤ A A)
    (α : A →+* L) (b : A) : derivation_taylor_hom D α b = residue_matrix_condition_6.G.derivation_taylor_series D α b := rfl

theorem eval_legendre_cubic {R : Type*} [CommRing R] (l u : R) : (definable_relation_of_terms l).eval u = u * (u - 1) * (u - l) := by
  simp [definable_relation_of_terms]

theorem eval_derivative_legendre {R : Type*} [CommRing R] (l u : R) :
    (derivative (definable_relation_of_terms l)).eval u = 3 * u ^ 2 - 2 * (1 + l) * u + l := by
  simp only [definable_relation_of_terms, derivative_mul, derivative_sub, derivative_X, derivative_one, derivative_C, eval_add,
    eval_mul, eval_sub, eval_X, eval_one, eval_C, sub_zero]
  ring

theorem legendre_cubic_eval {E : Type} [Field E] (l u : E) : (residue_matrix_condition_6.f l).eval u = u * (u - 1) * (u - l) := by
  simp [residue_matrix_condition_6.f]

theorem eval_legendre_derivative {E : Type} [Field E] (l u : E) :
    (derivative (residue_matrix_condition_6.f l)).eval u = 3 * u ^ 2 - 2 * (1 + l) * u + l := by
  simp only [residue_matrix_condition_6.f, derivative_mul, derivative_sub, derivative_X, derivative_one, derivative_C, eval_add,
    eval_mul, eval_sub, eval_X, eval_one, eval_C, sub_zero]
  ring

end

end residue_matrix_condition_6.L.WeierstrassReduction_4

namespace residue_matrix_condition_6.L.WeierstrassReduction_4

open Polynomial WeierstrassCurve.Affine

noncomputable section

section h_arg_345

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 mixed_anticommutator_eq_scaled_delta : L) (hx : x1 ∈ O) (hy : mixed_anticommutator_eq_scaled_delta ∈ O)

theorem affine_point_nonsingular {E : Type} [Field E] [DecidableEq E] (α : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy →+* E) (N : ℕ) (hN : 2 ≤ N)
    (h_mem_1423 : ∀ i : ℕ, 0 < i → i < N →
      ∃ (h1 : (MarkedLabel (α (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy))).toAffine.Nonsingular (α (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy))
          (α (shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy)))
        (hi : (MarkedLabel (α (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy))).toAffine.Nonsingular (α (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy i).1)
          (α (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy i).2)),
        Point.some _ _ hi = i • Point.some _ _ h1)
    (hu3 : IsUnit (3 : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy)) (hu2 : IsUnit (2 : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy))
    (h_loc_12846 : IsUnit (N : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy))
    (hul : IsUnit (2 * legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy * (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy - 1)))
    (h1 : (MarkedLabel (α (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy))).toAffine.Nonsingular (α (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy)) (α (shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy)))
    (h_loc_11950 : addOrderOf (Point.some _ _ h1) = N) (i : Fin 5) :
    α (five_weighted_elements O x1 mixed_anticommutator_eq_scaled_delta hx hy N i) = has_deriv_at_matrix_subst (α (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) i := by
  have hpos : 0 < N := by omega
  have hxi : ∀ i ∈ Finset.Ioo 0 N,
      definable_exists_of_reindexing (i • Point.some _ _ h1) = α (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy i).1 := by
    intro i hi
    rw [Finset.mem_Ioo] at hi
    obtain ⟨h_loc_21736, hi', he⟩ := h_mem_1423 i hi.1 hi.2
    have lie_bracket_eq_zero_of_ne : i • Point.some _ _ h1 = Point.some _ _ hi' := he.symm
    rw [lie_bracket_eq_zero_of_ne]
    rfl
  have hC : marked_points (α (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) =
      ((Finset.Ioo 0 N).image (fun i => i • Point.some _ _ h1) : Set _) := by
    ext T
    simp only [marked_points, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff, Finset.coe_image,
      Set.mem_image, Finset.mem_Ioo]
    constructor
    · rintro ⟨hT, adj_101⟩
      have hfin : IsOfFinAddOrder (Point.some _ _ h1) := by rw [← addOrderOf_pos_iff]; omega
      rw [hfin.mem_zmultiples_iff_mem_range_addOrderOf, h_loc_11950] at hT
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hT
      refine ⟨k, ⟨?_, Finset.mem_range.1 hk⟩, rfl⟩
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; simp at adj_101
      · exact h0
    · rintro ⟨k, ⟨matrix_comparison_of_local_data, h_loc_21313⟩, rfl⟩
      refine ⟨AddSubgroup.nsmul_mem_zmultiples _ k, ?_⟩
      obtain ⟨h_loc_21736, hi', he⟩ := h_mem_1423 k matrix_comparison_of_local_data h_loc_21313
      have lie_bracket_eq_zero_of_ne : k • Point.some _ _ h1 = Point.some _ _ hi' := he.symm
      rw [lie_bracket_eq_zero_of_ne]
      exact Point.some_ne_zero _
  have hsum : ∀ φ : (MarkedLabel (α (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy))).toAffine.Point → E,
      ∑ᶠ T ∈ marked_points (α (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)), φ T =
        ∑ i ∈ Finset.Ioo 0 N, φ (i • Point.some _ _ h1) := by
    intro φ
    rw [hC, finsum_mem_coe_finset, Finset.sum_image]
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_Ioo] at hi hj
    exact nsmul_injOn_Iio_addOrderOf (x := Point.some _ _ h1) (by rw [Set.mem_Iio, h_loc_11950]; exact hi.2)
      (by rw [Set.mem_Iio, h_loc_11950]; exact hj.2) hij
  have hsx : α (∑ i ∈ Finset.Ioo 0 N, (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy i).1) = variable_degree_and_coeff_le (α (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) := by
    rw [map_sum, variable_degree_and_coeff_le, hsum]
    exact Finset.sum_congr rfl fun i hi => (hxi i hi).symm
  have mem_base_of_mem_dvr_localizations : α (∑ i ∈ Finset.Ioo 0 N, transform_weighted_polynomial O x1 mixed_anticommutator_eq_scaled_delta hx hy (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy i).1) = affine_height_le_of_pullback_vanishes (α (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) := by
    rw [map_sum, affine_height_le_of_pullback_vanishes, hsum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hxi i hi, transform_weighted_polynomial, eval_derivative_legendre, eval_legendre_derivative]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
  have height_pair_one : α (∑ i ∈ Finset.Ioo 0 N, (2 * (definable_relation_of_terms (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)).eval (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy i).1 +
      (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy i).1 * transform_weighted_polynomial O x1 mixed_anticommutator_eq_scaled_delta hx hy (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy i).1)) = homogeneous_quotient_span_eq_iff (α (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) := by
    rw [map_sum, homogeneous_quotient_span_eq_iff, hsum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hxi i hi, transform_weighted_polynomial, eval_derivative_legendre, eval_legendre_derivative, eval_legendre_cubic, legendre_cubic_eval]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
  have hn : ((valuation_pow_degree_le_of_total_degree_le (α (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) : ℕ) : E) = (N : E) := by
    rw [valuation_pow_degree_le_of_total_degree_le, Nat.card_zmultiples, h_loc_11950]
  have h_loc_21953 : α (Ring.inverse 3) = (3 : E)⁻¹ := by rw [map_ring_inverse α _ hu3, map_ofNat]
  have h_loc_21029 : α (Ring.inverse 27) = (27 : E)⁻¹ := by
    rw [map_ring_inverse α _ (by convert hu3.pow 3 using 1; norm_num), map_ofNat]
  have combine_arithmetic_bounds : α (Ring.inverse (N : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy)) = (N : E)⁻¹ := by
    rw [map_ring_inverse α _ h_loc_12846, map_natCast]
  have h_loc_13646 : α (Ring.inverse (9 * (N : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) ^ 2)) = (9 * (N : E) ^ 2)⁻¹ := by
    rw [map_ring_inverse α _ ((by convert hu3.pow 2 using 1; norm_num : IsUnit (9 : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy)).mul (h_loc_12846.pow 2))]
    simp only [map_mul, map_pow, map_ofNat, map_natCast]
  have norm_inv_two_mul_i_le_one : α (Ring.inverse (2 * (N : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) ^ 3)) = (2 * (N : E) ^ 3)⁻¹ := by
    rw [map_ring_inverse α _ (hu2.mul (h_loc_12846.pow 3))]
    simp only [map_mul, map_pow, map_ofNat, map_natCast]
  have intermediate_valuation_condition_holds_2 : α (Ring.inverse (2 * legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy * (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy - 1))) = (2 * α (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy) * (α (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy) - 1))⁻¹ := by
    rw [map_ring_inverse α _ hul]
    simp only [map_mul, map_sub, map_ofNat, map_one]
  fin_cases i
  · rfl
  · show α (Ring.inverse (2 * legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy * (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy - 1))) = residue_matrix_condition_6.a (α (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy))
    rw [intermediate_valuation_condition_holds_2, residue_matrix_condition_6.a, one_div]
  · show α (((-(1 + legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)) * Ring.inverse 3 - ∑ i ∈ Finset.Ioo 0 N, (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy i).1) *
        Ring.inverse (N : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) + legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy) = residue_matrix_condition_6.P (α (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1))
    rw [map_add, map_mul, map_sub, map_mul, h_loc_21953, hsx, combine_arithmetic_bounds, residue_matrix_condition_6.P, residue_matrix_condition_6.p, hn, residue_matrix_condition_6.exists_adjoin_generator_smul_sq]
    simp only [map_neg, map_add, map_one]
    ring
  · show α (((-(1 + legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)) ^ 2 - 3 * (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy - 5 * ∑ i ∈ Finset.Ioo 0 N,
        transform_weighted_polynomial O x1 mixed_anticommutator_eq_scaled_delta hx hy (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy i).1)) * Ring.inverse (9 * (N : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) ^ 2)) =
        residue_matrix_condition_6.Q (α (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1))
    rw [map_mul, h_loc_13646, map_sub, map_mul, map_sub, map_mul, mem_base_of_mem_dvr_localizations, residue_matrix_condition_6.Q, hn, residue_matrix_condition_6.exists_adjoin_generator_smul_sq]
    simp only [map_neg, map_add, map_one, map_pow, map_ofNat]
    ring
  · show α ((2 * (-(1 + legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)) ^ 3 * Ring.inverse 27 - (-(1 + legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)) * (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy - 5 * ∑ i ∈ Finset.Ioo 0 N,
        transform_weighted_polynomial O x1 mixed_anticommutator_eq_scaled_delta hx hy (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy i).1) * Ring.inverse 3 +
        (-4 * (-(1 + legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)) * ∑ i ∈ Finset.Ioo 0 N, transform_weighted_polynomial O x1 mixed_anticommutator_eq_scaled_delta hx hy (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy i).1 -
          7 * ∑ i ∈ Finset.Ioo 0 N, (2 * (definable_relation_of_terms (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)).eval (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy i).1 +
            (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy i).1 * transform_weighted_polynomial O x1 mixed_anticommutator_eq_scaled_delta hx hy (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy i).1))) *
        Ring.inverse (2 * (N : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) ^ 3)) = residue_matrix_condition_6.R (α (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1))
    simp only [map_mul, map_sub, map_add, map_neg, map_pow, map_ofNat, map_one, h_loc_21029, h_loc_21953, norm_inv_two_mul_i_le_one, mem_base_of_mem_dvr_localizations, height_pair_one]
    rw [residue_matrix_condition_6.R, hn, residue_matrix_condition_6.exists_adjoin_generator_smul_sq]
    ring

theorem weighted_point_nonsingular {E : Type} [Field E] [DecidableEq E] (α : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy →+* E) (N : ℕ) (hN : 2 ≤ N)
    (h_mem_1423 : ∀ i : ℕ, 0 < i → i < N →
      ∃ (h1 : (MarkedLabel (α (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy))).toAffine.Nonsingular (α (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy))
          (α (shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy)))
        (hi : (MarkedLabel (α (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy))).toAffine.Nonsingular (α (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy i).1)
          (α (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy i).2)),
        Point.some _ _ hi = i • Point.some _ _ h1)
    (hu3 : IsUnit (3 : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy)) (hu2 : IsUnit (2 : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy))
    (h_loc_12846 : IsUnit (N : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy))
    (hul : IsUnit (2 * legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy * (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy - 1)))
    (l' x' y' : E) (hl : α (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy) = l') (hxx : α (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy) = x')
    (h_loc_7969 : α (shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy) = y') (h' : (MarkedLabel l').toAffine.Nonsingular x' y')
    (h_loc_11950 : addOrderOf (Point.some _ _ h') = N) (i : Fin 5) :
    α (five_weighted_elements O x1 mixed_anticommutator_eq_scaled_delta hx hy N i) = has_deriv_at_matrix_subst l' (AddSubgroup.zmultiples (Point.some _ _ h')) i := by
  subst hl hxx h_loc_7969
  exact affine_point_nonsingular O x1 mixed_anticommutator_eq_scaled_delta hx hy α N hN h_mem_1423 hu3 hu2 h_loc_12846 hul h' h_loc_11950 i

end h_arg_345

end

end residue_matrix_condition_6.L.WeierstrassReduction_4

namespace residue_matrix_condition_6.L.WeierstrassReduction_4

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem derivation_aeval_eq_sum {A E : Type} [CommRing A] [CommRing E] (α : A →+* E) (v : Fin 5 → A)
    (g : MvPolynomial (Fin 5) ℤ) : α (MvPolynomial.aeval v g) = MvPolynomial.aeval (fun i => α (v i)) g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.aeval_X]

theorem integer_polynomial_variables_generate : Subring.closure (Set.range (MvPolynomial.X : Fin 5 → MvPolynomial (Fin 5) ℤ)) = ⊤ := by
  have szp_100 : ∀ g : MvPolynomial (Fin 5) ℤ, g ∈ Subring.closure (Set.range MvPolynomial.X) := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C a =>
      rw [show MvPolynomial.C a = ((a : ℤ) : MvPolynomial (Fin 5) ℤ) by simp]
      exact intCast_mem _ a
    | add p q hp hq => exact Subring.add_mem _ hp hq
    | mul_X p i hp => exact Subring.mul_mem _ hp (Subring.subset_closure ⟨i, rfl⟩)
  exact eq_top_iff.2 fun g _ => szp_100 g

theorem exists_derivation_of_add_leibniz {E : Type} [CommRing E] (δ : E → E) (log_height_add_le_of_finrank_le : ∀ a b, δ (a + b) = δ a + δ b)
    (hmul : ∀ a b, δ (a * b) = a * δ b + b * δ a) : ∃ δ' : Derivation ℤ E E, ∀ a, δ' a = δ a := by
  let f : E →+ E := AddMonoidHom.mk' δ log_height_add_le_of_finrank_le
  have h1 : δ 1 = 0 := by
    have := hmul 1 1; simp only [one_mul, mul_one] at this
    linear_combination -this
  refine ⟨Derivation.mk' ⟨⟨δ, log_height_add_le_of_finrank_le⟩, fun n a => ?_⟩ (fun a b => ?_), fun a => rfl⟩
  · exact map_zsmul f n a
  · simp only [smul_eq_mul]; exact hmul a b

section Main

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 mixed_anticommutator_eq_scaled_delta : L) (hx : x1 ∈ O) (hy : mixed_anticommutator_eq_scaled_delta ∈ O)

theorem weighted_coordinate_valuation_property : ∃ d : Derivation ℤ (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy), integral_derivation_condition_2 (O := O) d ∧
    d (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy) = 0 ∧ d (shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy) = 1 := by
  haveI := weighted_coordinate_scalar_tower O x1 mixed_anticommutator_eq_scaled_delta hx hy
  obtain ⟨D', hD', -⟩ := residue_matrix_condition_6.G.modular_ring_condition_holds O (MvPolynomial (Fin 2) O) (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy)
    (matrix_tuple_value O x1 mixed_anticommutator_eq_scaled_delta hx hy).primeCompl (MvPolynomial.pderiv 1)
  refine ⟨D'.restrictScalars ℤ, fun c => ?_, ?_, ?_⟩
  · rw [Derivation.restrictScalars_apply]; exact D'.map_algebraMap c
  · rw [Derivation.restrictScalars_apply, weighted_polynomial_element, hD', MvPolynomial.pderiv_X]; simp
  · rw [Derivation.restrictScalars_apply, shi_101, hD', MvPolynomial.pderiv_X]; simp

theorem local_weighted_valuation_criterion (N : ℕ) (d : Derivation ℤ (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy)) (h_loc_23334 : integral_derivation_condition_2 (O := O) d)
    (hdl : d (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy) = 0) (h_diff_78 : IsUnit (d (weighted_polynomial_element_1 O x1 mixed_anticommutator_eq_scaled_delta hx hy N)))
    (hw : IsUnit (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy * (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy - 1))) (h_loc_21959 : IsUnit (2 * shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy)) :
    ∃ ana_102 : Derivation ℤ (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy), integral_derivation_condition_2 (O := O) ana_102 ∧
      ana_102 (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy) = 1 ∧ ana_102 (weighted_polynomial_element_1 O x1 mixed_anticommutator_eq_scaled_delta hx hy N) = 0 := by
  obtain ⟨e, h_mem_1483, hex, h_loc_17223⟩ := weighted_coordinate_valuation_property O x1 mixed_anticommutator_eq_scaled_delta hx hy
  have h_loc_21868 : e (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy * (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy - 1)) = 0 := by
    rw [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, hex]; simp
  have h_le_2620 : e (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy) =
      -(2 * shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy * Ring.inverse (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy * (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy - 1))) := by
    rw [legendre_parameter, map_sub, hex, Derivation.leibniz, derivation_ring_inverse e _ hw, h_loc_21868, Derivation.leibniz_pow, h_loc_17223]
    simp only [smul_eq_mul, mul_zero, zero_add, zero_sub, mul_one]
    ring
  have hu : IsUnit (e (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)) := by
    rw [h_le_2620]; exact (h_loc_21959.mul (ring_inverse_is_unit _ hw)).neg
  have h_loc_9925 : (Ring.inverse (e (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)) • e) (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy) = 1 := by
    rw [Derivation.smul_apply, smul_eq_mul, Ring.inverse_mul_cancel _ hu]
  refine ⟨Ring.inverse (e (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)) • e -
    ((Ring.inverse (e (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)) • e) (weighted_polynomial_element_1 O x1 mixed_anticommutator_eq_scaled_delta hx hy N) * Ring.inverse (d (weighted_polynomial_element_1 O x1 mixed_anticommutator_eq_scaled_delta hx hy N))) • d,
    fun c => ?_, ?_, ?_⟩
  · rw [Derivation.sub_apply, Derivation.smul_apply, Derivation.smul_apply, h_mem_1483 c, h_loc_23334 c]; simp
  · simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul, hdl, mul_zero, sub_zero]
    exact Ring.inverse_mul_cancel _ hu
  · rw [Derivation.sub_apply, Derivation.smul_apply (r := _ * _), smul_eq_mul, mul_assoc,
      Ring.inverse_mul_cancel _ h_diff_78, mul_one, sub_self]

end Main

theorem valuation_field_of_local_conditions (h_arg_9467 : weierstrass_integrality_condition_2) (h_arg_12784 : weierstrass_reduction_property) : integral_derivation_at_torsion_point := by
  classical
  intro L _ _ _ analytic_at_of_local_condition x1 mixed_anticommutator_eq_scaled_delta h N O h5 h_loc_11950 hU hx hy
  obtain ⟨hx', hy', -, -, h_loc_21959, -, hw, hlo_200, h_mem_1423⟩ := h_arg_9467 L analytic_at_of_local_condition x1 mixed_anticommutator_eq_scaled_delta h N O h5 h_loc_11950 hU
  obtain ⟨d, h_loc_23334, -, -, hdl, -, log_height_linear_family, -, h_arg_10868⟩ := h_arg_12784 L analytic_at_of_local_condition x1 mixed_anticommutator_eq_scaled_delta h N O h5 h_loc_11950 hU hx hy
  have hdu : IsUnit (d (weighted_polynomial_element_1 O x1 mixed_anticommutator_eq_scaled_delta hx hy N)) := is_unit_of_scaling_is_unit O x1 mixed_anticommutator_eq_scaled_delta hx hy _ h_arg_10868
  refine ⟨local_weighted_valuation_criterion O x1 mixed_anticommutator_eq_scaled_delta hx hy N d h_loc_23334 hdl hdu hw h_loc_21959, ?_⟩
  intro ana_102 derivation_mem_2 h_loc_19869 h_loc_17854 Φ
  have log_height_nat_cast_le_finrank_mul : ∀ k : ℕ, O.valuation (k : L) = 1 → IsUnit (k : O) := fun k hk =>
    (O.valuation_eq_one_iff _).2 (by simpa using hk)
  have h_loc_12298 : ∀ k : ℕ, IsUnit (k : O) → IsUnit (k : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) := fun k hk => by
    have := hk.map (algebraMap O (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy)); rwa [map_natCast] at this
  have h_loc_24009 : IsUnit ((2 * N : ℕ) : O) := log_height_nat_cast_le_finrank_mul _ (by push_cast; exact hU.1)
  have h_loc_23717 : IsUnit ((2 : ℕ) : O) := by
    rw [Nat.cast_mul] at h_loc_24009; exact isUnit_of_mul_isUnit_left h_loc_24009
  have h_loc_5221 : IsUnit (2 * (N : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy)) := by
    have := h_loc_12298 _ h_loc_24009; push_cast at this; exact this
  have hu2 : IsUnit (2 : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) := isUnit_of_mul_isUnit_left h_loc_5221
  have h_loc_12846 : IsUnit (N : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) := isUnit_of_mul_isUnit_right h_loc_5221
  have hu3 : IsUnit (3 : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) := by
    have := h_loc_12298 3 (log_height_nat_cast_le_finrank_mul 3 (by rw [Nat.cast_ofNat]; exact hU.2.1)); rwa [Nat.cast_ofNat] at this
  have hul : IsUnit (2 * legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy * (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy - 1)) := by
    apply is_unit_of_scaling_is_unit
    have ha : IsUnit (scaling_eq_zero_of_mul_vec_eq_zero O x1 mixed_anticommutator_eq_scaled_delta hx hy (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)) :=
      (O.valuation_eq_one_iff _).2 (by rw [hlo_200]; exact hU.2.2.1)
    have harnack_imaginary_part : IsUnit (scaling_eq_zero_of_mul_vec_eq_zero O x1 mixed_anticommutator_eq_scaled_delta hx hy (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy) - 1) :=
      (O.valuation_eq_one_iff _).2 (by push_cast; rw [hlo_200, Valuation.map_sub_swap]; exact hU.2.2.2)
    rw [show (2 : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) = ((2 : ℕ) : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) by norm_num, map_mul, map_mul, map_sub,
      map_natCast, map_one]
    exact (h_loc_23717.mul ha).mul harnack_imaginary_part
  let α0 : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy →+* L := (algebraMap O L).comp (scaling_eq_zero_of_mul_vec_eq_zero O x1 mixed_anticommutator_eq_scaled_delta hx hy)
  let S : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy →+* PowerSeries L := derivation_taylor_hom ana_102 α0
  let α : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy →+* LaurentSeries L := (HahnSeries.ofPowerSeries ℤ L).comp S
  have hS : ∀ b, S b = Φ b := fun b => rfl
  have h_loc_6625 : Φ (weighted_polynomial_element_1 O x1 mixed_anticommutator_eq_scaled_delta hx hy N) = 0 := by
    ext j
    show (PowerSeries.coeff j) (residue_matrix_condition_6.G.derivation_taylor_series ana_102 α0 (weighted_polynomial_element_1 O x1 mixed_anticommutator_eq_scaled_delta hx hy N)) = 0
    rw [residue_matrix_condition_6.G.derivation_taylor_series, PowerSeries.coeff_mk]
    cases j with
    | zero =>
      show ((Nat.factorial 0 : ℚ)⁻¹) • algebraMap O L (scaling_eq_zero_of_mul_vec_eq_zero O x1 mixed_anticommutator_eq_scaled_delta hx hy (weighted_polynomial_element_1 O x1 mixed_anticommutator_eq_scaled_delta hx hy N)) = 0
      rw [log_height_linear_family, map_zero, smul_zero]
    | succ k =>
      rw [Function.iterate_succ_apply, h_loc_17854, Function.iterate_fixed (map_zero ana_102), map_zero, smul_zero]
  have h_loc_8236 : Φ (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy) = PowerSeries.C analytic_at_of_local_condition + PowerSeries.X := by
    ext j
    show (PowerSeries.coeff j) (residue_matrix_condition_6.G.derivation_taylor_series ana_102 α0 (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)) = _
    rw [residue_matrix_condition_6.G.derivation_taylor_series, PowerSeries.coeff_mk]
    rcases j with _ | _ | j
    · show ((Nat.factorial 0 : ℚ)⁻¹) • algebraMap O L (scaling_eq_zero_of_mul_vec_eq_zero O x1 mixed_anticommutator_eq_scaled_delta hx hy (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)) = _
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, map_add, PowerSeries.coeff_C,
        PowerSeries.coeff_X, if_true]
      rw [show algebraMap O L (scaling_eq_zero_of_mul_vec_eq_zero O x1 mixed_anticommutator_eq_scaled_delta hx hy (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)) = analytic_at_of_local_condition from hlo_200]
      simp
    · rw [Function.iterate_one, h_loc_19869, map_one]
      simp [PowerSeries.coeff_X]
    · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h_loc_19869, Derivation.map_one_eq_zero,
        Function.iterate_fixed (map_zero ana_102), map_zero, smul_zero]
      simp [PowerSeries.coeff_X]
  have h_loc_7747 := h_mem_1423 (LaurentSeries L) α
  obtain ⟨hT, -, -⟩ := h_loc_7747 1 (by omega) (by omega)
  have h_loc_16148 : α (weighted_polynomial_element_1 O x1 mixed_anticommutator_eq_scaled_delta hx hy N) = 0 := by
    show HahnSeries.ofPowerSeries ℤ L (S (weighted_polynomial_element_1 O x1 mixed_anticommutator_eq_scaled_delta hx hy N)) = 0
    rw [hS, h_loc_6625, map_zero]
  have h_loc_6434 : α (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (N - 1)).1 = α (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy) := by
    have := h_loc_16148; rw [weighted_polynomial_element_1, map_sub, sub_eq_zero] at this; exact this
  obtain ⟨h_le_8729, hia, h_loc_7203⟩ := h_loc_7747 (N - 1) (by omega) (by omega)
  have h_loc_24245 : (N - 1) • Point.some _ _ hT = Point.some _ _ hia := h_loc_7203.symm
  obtain ⟨h1b, hib, h_loc_19195⟩ := h_loc_7747 (N - 2) (by omega) (by omega)
  have h_loc_16107 : (N - 2) • Point.some _ _ hT = Point.some _ _ hib := h_loc_19195.symm
  have hsplit : N • Point.some _ _ hT = (N - 1) • Point.some _ _ hT + Point.some _ _ hT := by
    rw [← succ_nsmul]; congr 1; omega
  have h_loc_86 : N • Point.some _ _ hT = 0 := by
    rcases Y_eq_of_X_eq hia.1 hT.1 h_loc_6434 with h_loc_19086 | h_loc_19086
    · exfalso
      have e1 : (N - 1) • Point.some _ _ hT = Point.some _ _ hT := by
        rw [h_loc_24245]; simp only [Point.some.injEq]; exact ⟨h_loc_6434, h_loc_19086⟩
      have e2 : (N - 1) • Point.some _ _ hT = (N - 2) • Point.some _ _ hT + Point.some _ _ hT := by
        rw [← succ_nsmul]; congr 1; omega
      rw [e2, add_eq_right, h_loc_16107] at e1
      exact Point.some_ne_zero _ e1
    · have e1 : (N - 1) • Point.some _ _ hT = -Point.some _ _ hT := by
        rw [h_loc_24245, Point.neg_some]; simp only [Point.some.injEq]; exact ⟨h_loc_6434, h_loc_19086⟩
      rw [hsplit, e1, neg_add_cancel]
  have h_loc_15764 : addOrderOf (Point.some _ _ hT) = N := by
    rw [addOrderOf_eq_iff (by omega)]
    refine ⟨h_loc_86, fun m hm hm0 => ?_⟩
    obtain ⟨h_loc_10182, hi, he⟩ := h_loc_7747 m hm0 hm
    have lie_bracket_eq_zero_of_ne : m • Point.some _ _ hT = Point.some _ _ hi := he.symm
    rw [lie_bracket_eq_zero_of_ne]; exact Point.some_ne_zero _
  have h_loc_19361 : ∀ i, α (five_weighted_elements O x1 mixed_anticommutator_eq_scaled_delta hx hy N i) =
      has_deriv_at_matrix_subst (α (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)) (AddSubgroup.zmultiples (Point.some _ _ hT)) i :=
    affine_point_nonsingular O x1 mixed_anticommutator_eq_scaled_delta hx hy α N (by omega) h_loc_7747 hu3 hu2 h_loc_12846 hul hT h_loc_15764
  have h_loc_16848 : ∀ i, α0 (five_weighted_elements O x1 mixed_anticommutator_eq_scaled_delta hx hy N i) = has_deriv_at_matrix_subst analytic_at_of_local_condition (AddSubgroup.zmultiples (Point.some _ _ h)) i :=
    weighted_point_nonsingular O x1 mixed_anticommutator_eq_scaled_delta hx hy α0 N (by omega) (h_mem_1423 L α0) hu3 hu2 h_loc_12846 hul analytic_at_of_local_condition x1 mixed_anticommutator_eq_scaled_delta hlo_200
      (first_weighted_coordinate_cast O x1 mixed_anticommutator_eq_scaled_delta hx hy) (second_weighted_coordinate_cast O x1 mixed_anticommutator_eq_scaled_delta hx hy) h h_loc_11950
  obtain ⟨padic_field_derivation, hD0⟩ := exists_derivation_of_add_leibniz (E := PowerSeries L) (PowerSeries.derivative (R := L))
    (map_add _) (fun a b => by have h := (PowerSeries.derivative (R := L)).leibniz a b; simp only [smul_eq_mul] at h; exact h)
  obtain ⟨δ, hδ, -⟩ := @residue_matrix_condition_6.G.modular_ring_condition_holds ℤ (PowerSeries L) (LaurentSeries L) _ _ _ (Ring.toIntAlgebra _) (Ring.toIntAlgebra _) _
    (by
      refine ⟨fun n a b => ?_⟩
      simp only [Algebra.smul_def]
      rw [map_zsmul, smul_mul_assoc])
    (Submonoid.powers PowerSeries.X) _ padic_field_derivation
  have prime_measure_eq_3 : ∀ a : PowerSeries L, δ (HahnSeries.ofPowerSeries ℤ L a) =
      HahnSeries.ofPowerSeries ℤ L (PowerSeries.derivative (R := L) a) := by
    intro a; rw [← hD0]; exact hδ a
  have h_loc_15879 := prime_measure_eq_3
  have h_loc_13558 : ∀ b, α (ana_102 b) = δ (α b) := by
    intro b
    show HahnSeries.ofPowerSeries ℤ L (residue_matrix_condition_6.G.derivation_taylor_series ana_102 α0 (ana_102 b)) =
      δ (HahnSeries.ofPowerSeries ℤ L (residue_matrix_condition_6.G.derivation_taylor_series ana_102 α0 b))
    rw [h_loc_15879, (residue_matrix_condition_6.G.polynomial_ring_property_1 _ L ana_102 α0).2 b]
  have h_integrable_19 : α (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy) = HahnSeries.ofPowerSeries ℤ L (PowerSeries.C analytic_at_of_local_condition + PowerSeries.X) := by
    show HahnSeries.ofPowerSeries ℤ L (S (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)) = _
    rw [hS, h_loc_8236]
  have eva_108 : ∀ c : L, α (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy) ≠ HahnSeries.ofPowerSeries ℤ L (PowerSeries.C c) := by
    intro c hc
    rw [h_integrable_19] at hc
    have := congrArg (PowerSeries.coeff 1) (HahnSeries.ofPowerSeries_injective hc)
    simp [PowerSeries.coeff_X] at this
  have h_ne_zero_854 : α (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy) ≠ 0 := by simpa using eva_108 0
  have h_ne_76 : α (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy) ≠ 1 := by simpa using eva_108 1
  have h_loc_24801 : δ (α (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)) = 1 := by
    rw [h_integrable_19, h_loc_15879, map_add, PowerSeries.derivative_C, PowerSeries.derivative_X, zero_add, map_one]
  haveI : CharZero (LaurentSeries L) :=
    charZero_of_injective_algebraMap (algebraMap L (LaurentSeries L)).injective
  haveI : Finite (AddSubgroup.zmultiples (Point.some _ _ hT)) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_zmultiples, h_loc_15764]; omega)
  have hV3 := residue_matrix_condition_6.V.weierstrass_polynomial_property_1 (LaurentSeries L) (α (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)) h_ne_zero_854 h_ne_76
    (AddSubgroup.zmultiples (Point.some _ _ hT)) δ h_loc_24801
  let Ψ : MvPolynomial (Fin 5) ℤ →+* PowerSeries L :=
    S.comp (MvPolynomial.aeval (R := ℤ) (five_weighted_elements O x1 mixed_anticommutator_eq_scaled_delta hx hy N)).toRingHom
  have hΨ : ∀ g, Ψ g = S (MvPolynomial.aeval (five_weighted_elements O x1 mixed_anticommutator_eq_scaled_delta hx hy N) g) := fun g => rfl
  have hgen : ∀ g ∈ Set.range (MvPolynomial.X : Fin 5 → MvPolynomial (Fin 5) ℤ),
      PowerSeries.derivative (R := L) (Ψ g) = Ψ (D ℤ g) := by
    rintro _ ⟨i, rfl⟩
    rw [hΨ, hΨ, MvPolynomial.aeval_X]
    show PowerSeries.derivative (R := L) (residue_matrix_condition_6.G.derivation_taylor_series ana_102 α0 (five_weighted_elements O x1 mixed_anticommutator_eq_scaled_delta hx hy N i)) = _
    rw [(residue_matrix_condition_6.G.polynomial_ring_property_1 _ L ana_102 α0).2]
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    show α (ana_102 (five_weighted_elements O x1 mixed_anticommutator_eq_scaled_delta hx hy N i)) = α (MvPolynomial.aeval (five_weighted_elements O x1 mixed_anticommutator_eq_scaled_delta hx hy N) (D ℤ (MvPolynomial.X i)))
    have hf2 : (fun k => α (five_weighted_elements O x1 mixed_anticommutator_eq_scaled_delta hx hy N k)) =
        has_deriv_at_matrix_subst (α (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)) (AddSubgroup.zmultiples (Point.some _ _ hT)) := funext h_loc_19361
    rw [h_loc_13558, h_loc_19361, hV3 i, derivation_aeval_eq_sum, hf2]
  refine ⟨h_loc_6625, h_loc_8236, hT, h_loc_15764, fun i => h_loc_19361 i, fun i => ?_⟩
  have key := residue_matrix_condition_6.G.polynomial_ring_algebra_property (MvPolynomial (Fin 5) ℤ) L (D ℤ) _ integer_polynomial_variables_generate Ψ hgen (MvPolynomial.X i)
  have h_loc_14330 : Ψ (MvPolynomial.X i) = Φ (five_weighted_elements O x1 mixed_anticommutator_eq_scaled_delta hx hy N i) := by
    rw [hΨ, MvPolynomial.aeval_X]; rfl
  rw [← h_loc_14330, key]
  unfold residue_matrix_condition_6.G.derivation_taylor_series
  congr 1
  funext j
  congr 1
  rw [RingHom.comp_apply, hΨ]
  show PowerSeries.constantCoeff (residue_matrix_condition_6.G.derivation_taylor_series ana_102 α0 _) = _
  rw [residue_matrix_condition_6.G.derivation_taylor_series, PowerSeries.constantCoeff_mk, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
    Function.iterate_zero, id, derivation_aeval_eq_sum]
  have hf : (fun k => α0 (five_weighted_elements O x1 mixed_anticommutator_eq_scaled_delta hx hy N k)) = has_deriv_at_matrix_subst analytic_at_of_local_condition (AddSubgroup.zmultiples (Point.some _ _ h)) :=
    funext h_loc_16848
  exact congrArg (fun v => MvPolynomial.aeval v ((⇑(D ℤ))^[j] (MvPolynomial.X i))) hf

end

end residue_matrix_condition_6.L.WeierstrassReduction_4

namespace residue_matrix_condition_6.L

theorem weierstrass_valuation_condition_holds : integral_derivation_at_torsion_point := WeierstrassReduction_4.valuation_field_of_local_conditions local_valuation_field_condition weierstrass_reduction_of_point_order

end residue_matrix_condition_6.L

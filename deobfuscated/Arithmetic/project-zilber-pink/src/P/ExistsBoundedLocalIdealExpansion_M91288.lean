import Mathlib
import P.ValuationPowDegreeLeOfTotalDegreeLe_M62824
import P.EvalEqZeroOfAevalEqZeroOfIndep_M81519

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace residue_matrix_condition_6.V.WeierstrassPolynomials_3

open Polynomial

noncomputable section

section NaturalScalarFamilyCondition

universe u

variable {characteristic_locus : Type u} [Field characteristic_locus]

theorem polynomial_to_rat_func_injective : Function.Injective (algebraMap characteristic_locus[X] (RatFunc characteristic_locus)) :=
  IsFractionRing.injective characteristic_locus[X] (RatFunc characteristic_locus)

theorem rat_func_map_ne_zero {q : characteristic_locus[X]} (hq : q ≠ 0) : algebraMap characteristic_locus[X] (RatFunc characteristic_locus) q ≠ 0 :=
  RatFunc.algebraMap_ne_zero hq

theorem rat_func_eq_div (p q : characteristic_locus[X]) (hq : q ≠ 0) :
    p * (algebraMap characteristic_locus[X] (RatFunc characteristic_locus) p / algebraMap characteristic_locus[X] (RatFunc characteristic_locus) q).denom =
      (algebraMap characteristic_locus[X] (RatFunc characteristic_locus) p / algebraMap characteristic_locus[X] (RatFunc characteristic_locus) q).num * q := by
  set z := algebraMap characteristic_locus[X] (RatFunc characteristic_locus) p / algebraMap characteristic_locus[X] (RatFunc characteristic_locus) q with hz
  have hd : z.denom ≠ 0 := RatFunc.denom_ne_zero z
  have e : algebraMap characteristic_locus[X] (RatFunc characteristic_locus) z.num / algebraMap characteristic_locus[X] (RatFunc characteristic_locus) z.denom = z :=
    RatFunc.num_div_denom z
  rw [hz, div_eq_div_iff (rat_func_map_ne_zero hd) (rat_func_map_ne_zero hq)] at e
  apply polynomial_to_rat_func_injective
  simp only [map_mul]
  linear_combination -e

theorem rat_func_transform_div (p q : characteristic_locus[X]) (hq : q ≠ 0) :
    rat_func_transform (algebraMap characteristic_locus[X] (RatFunc characteristic_locus) p / algebraMap characteristic_locus[X] (RatFunc characteristic_locus) q) =
      algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (derivative p * q - p * derivative q) /
        algebraMap characteristic_locus[X] (RatFunc characteristic_locus) q ^ 2 := by
  have h1 := rat_func_eq_div p q hq
  set z := algebraMap characteristic_locus[X] (RatFunc characteristic_locus) p / algebraMap characteristic_locus[X] (RatFunc characteristic_locus) q with hz
  have hd : z.denom ≠ 0 := RatFunc.denom_ne_zero z
  have h2 := congrArg derivative h1
  simp only [derivative_mul] at h2
  have H1 := congrArg (algebraMap characteristic_locus[X] (RatFunc characteristic_locus)) h1
  have H2 := congrArg (algebraMap characteristic_locus[X] (RatFunc characteristic_locus)) h2
  simp only [map_mul, map_add] at H1 H2
  unfold rat_func_transform
  rw [div_eq_div_iff (pow_ne_zero 2 (rat_func_map_ne_zero hd)) (pow_ne_zero 2 (rat_func_map_ne_zero hq))]
  simp only [map_sub, map_mul]
  linear_combination (-(algebraMap characteristic_locus[X] (RatFunc characteristic_locus) z.denom * algebraMap characteristic_locus[X] (RatFunc characteristic_locus) q)) * H2 +
    (algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (derivative z.denom) * algebraMap characteristic_locus[X] (RatFunc characteristic_locus) q +
      algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (derivative q) * algebraMap characteristic_locus[X] (RatFunc characteristic_locus) z.denom) * H1

theorem eval_ratfunc_div {L : Type u} [Field L] (φ : characteristic_locus →+* L) (a : L) (p q : characteristic_locus[X])
    (hq : q.eval₂ φ a ≠ 0) :
    RatFunc.eval φ a (algebraMap characteristic_locus[X] (RatFunc characteristic_locus) p / algebraMap characteristic_locus[X] (RatFunc characteristic_locus) q) =
      p.eval₂ φ a / q.eval₂ φ a := by
  have tan_101 : q ≠ 0 := by rintro rfl; simp at hq
  have h1 := rat_func_eq_div p q tan_101
  set z := algebraMap characteristic_locus[X] (RatFunc characteristic_locus) p / algebraMap characteristic_locus[X] (RatFunc characteristic_locus) q with hz
  have e := congrArg (eval₂ φ a) h1
  simp only [eval₂_mul] at e
  have hden : z.denom.eval₂ φ a ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at e
    have hn : z.num.eval₂ φ a = 0 := by
      rcases mul_eq_zero.mp e.symm with h | h
      · exact h
      · exact absurd h hq
    obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom z
    have := congrArg (eval₂ φ a) huv
    simp [eval₂_mul, eval₂_add, h0, hn] at this
  unfold RatFunc.eval
  rw [div_eq_div_iff hden hq]
  linear_combination -e

def weighted_realization_estimate {L : Type u} [Field L] (φ : characteristic_locus →+* L) (a : L) (z : RatFunc characteristic_locus) (v w : L) : Prop :=
  ∃ p q : characteristic_locus[X], q.eval₂ φ a ≠ 0 ∧
    z = algebraMap characteristic_locus[X] (RatFunc characteristic_locus) p / algebraMap characteristic_locus[X] (RatFunc characteristic_locus) q ∧
    v = p.eval₂ φ a / q.eval₂ φ a ∧
    w = (derivative p * q - p * derivative q).eval₂ φ a / q.eval₂ φ a ^ 2

theorem weighted_realization_estimate.eval_binary_homogeneous_form {L : Type u} [Field L] {φ : characteristic_locus →+* L} {a : L} {z : RatFunc characteristic_locus} {v w : L}
    (h : weighted_realization_estimate φ a z v w) : RatFunc.eval φ a z = v ∧ RatFunc.eval φ a (rat_func_transform z) = w := by
  obtain ⟨p, q, hq, rfl, rfl, rfl⟩ := h
  have tan_101 : q ≠ 0 := by rintro rfl; simp at hq
  refine ⟨eval_ratfunc_div φ a p q hq, ?_⟩
  rw [rat_func_transform_div p q tan_101, ← map_pow, eval_ratfunc_div φ a _ _ (by rw [eval₂_pow]; exact pow_ne_zero 2 hq),
    eval₂_pow]

theorem weighted_realization_estimate.add {L : Type u} [Field L] {φ : characteristic_locus →+* L} {a : L} {map_zeta_ratio_inv_action determinant_product_equations_of_fintype : RatFunc characteristic_locus} {v1 tez_100 v2 twm_100 : L}
    (h1 : weighted_realization_estimate φ a map_zeta_ratio_inv_action v1 tez_100) (h2 : weighted_realization_estimate φ a determinant_product_equations_of_fintype v2 twm_100) : weighted_realization_estimate φ a (map_zeta_ratio_inv_action + determinant_product_equations_of_fintype) (v1 + v2) (tez_100 + twm_100) := by
  obtain ⟨p1, bracket_quadratic_form_le, tangent_size_one_of_height_axioms, rfl, rfl, rfl⟩ := h1
  obtain ⟨p2, definable_formula_exists_arrays, rat_norm_inv_two_le_one, rfl, rfl, rfl⟩ := h2
  have h_ne_zero_646 : bracket_quadratic_form_le ≠ 0 := by rintro rfl; simp at tangent_size_one_of_height_axioms
  have h_ne_zero_132 : definable_formula_exists_arrays ≠ 0 := by rintro rfl; simp at rat_norm_inv_two_le_one
  refine ⟨p1 * definable_formula_exists_arrays + p2 * bracket_quadratic_form_le, bracket_quadratic_form_le * definable_formula_exists_arrays, by rw [eval₂_mul]; exact mul_ne_zero tangent_size_one_of_height_axioms rat_norm_inv_two_le_one, ?_, ?_, ?_⟩
  · rw [div_add_div _ _ (rat_func_map_ne_zero h_ne_zero_646) (rat_func_map_ne_zero h_ne_zero_132)]
    simp only [map_add, map_mul]
    ring
  · simp only [eval₂_mul, eval₂_add]
    field_simp
  · simp only [derivative_mul, derivative_add, eval₂_mul, eval₂_add, eval₂_sub]
    field_simp
    ring

theorem weighted_realization_estimate.exists_bounded_local_ideal_expansion {L : Type u} [Field L] (φ : characteristic_locus →+* L) (a : L) : weighted_realization_estimate φ a 0 0 0 :=
  ⟨0, 1, by simp, by simp, by simp, by simp⟩

theorem weighted_realization_estimate.pol_100 {L : Type u} [Field L] {φ : characteristic_locus →+* L} {a : L} {ι : Type*} (s : Finset ι)
    (z : ι → RatFunc characteristic_locus) (v w : ι → L) (h : ∀ i ∈ s, weighted_realization_estimate φ a (z i) (v i) (w i)) :
    weighted_realization_estimate φ a (∑ i ∈ s, z i) (∑ i ∈ s, v i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weighted_realization_estimate.exists_bounded_local_ideal_expansion φ a
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end NaturalScalarFamilyCondition

end

end residue_matrix_condition_6.V.WeierstrassPolynomials_3

namespace residue_matrix_condition_6.V.WeierstrassPolynomials_3

open Polynomial

noncomputable section

section LogDeriv

universe u

variable {characteristic_locus : Type u} [Field characteristic_locus]

theorem rat_func_variable_sub_constant_ne_zero (c : characteristic_locus) : (RatFunc.X - algebraMap characteristic_locus (RatFunc characteristic_locus) c) ≠ 0 := by
  have : RatFunc.X - algebraMap characteristic_locus (RatFunc characteristic_locus) c = algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (X - Polynomial.C c) := by
    simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [this]; exact rat_func_map_ne_zero (X_sub_C_ne_zero c)

theorem ratfunc_polynomial_identity (c : characteristic_locus) (E : characteristic_locus[X]) (S1 paired_coordinate_locus_1 : RatFunc characteristic_locus) (hE : E ≠ 0)
    (h1 : algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (derivative E) / algebraMap characteristic_locus[X] (RatFunc characteristic_locus) E = S1)
    (h2 : algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (derivative (derivative E) * E - derivative E ^ 2) /
        algebraMap characteristic_locus[X] (RatFunc characteristic_locus) E ^ 2 = -paired_coordinate_locus_1) :
    (X - Polynomial.C c) * E ≠ 0 ∧
    algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (derivative ((X - Polynomial.C c) * E)) /
        algebraMap characteristic_locus[X] (RatFunc characteristic_locus) ((X - Polynomial.C c) * E) =
      1 / (RatFunc.X - algebraMap characteristic_locus (RatFunc characteristic_locus) c) + S1 ∧
    algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (derivative (derivative ((X - Polynomial.C c) * E)) *
          ((X - Polynomial.C c) * E) - derivative ((X - Polynomial.C c) * E) ^ 2) /
        algebraMap characteristic_locus[X] (RatFunc characteristic_locus) ((X - Polynomial.C c) * E) ^ 2 =
      -(1 / (RatFunc.X - algebraMap characteristic_locus (RatFunc characteristic_locus) c) ^ 2 + paired_coordinate_locus_1) := by
  have hu := rat_func_variable_sub_constant_ne_zero c
  have h_loc_23715 := rat_func_map_ne_zero hE
  have hxu : algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (X - Polynomial.C c) =
      RatFunc.X - algebraMap characteristic_locus (RatFunc characteristic_locus) c := by
    simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  refine ⟨mul_ne_zero (X_sub_C_ne_zero _) hE, ?_, ?_⟩
  · rw [← h1]
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      map_add, map_mul, hxu]
    field_simp
  · rw [neg_add, ← h2]
    simp only [derivative_mul, derivative_X, derivative_C, sub_zero, one_mul,
      map_add, map_mul, map_sub, map_pow, hxu]
    field_simp
    ring

theorem log_derivative_prod_linear {ι : Type*} (s : Finset ι) (c : ι → characteristic_locus) :
    (∏ i ∈ s, (X - Polynomial.C (c i))) ≠ 0 ∧
    algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (derivative (∏ i ∈ s, (X - Polynomial.C (c i)))) /
        algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (∏ i ∈ s, (X - Polynomial.C (c i))) =
      ∑ i ∈ s, 1 / (RatFunc.X - algebraMap characteristic_locus (RatFunc characteristic_locus) (c i)) ∧
    algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (derivative (derivative (∏ i ∈ s, (X - Polynomial.C (c i)))) *
          (∏ i ∈ s, (X - Polynomial.C (c i))) - derivative (∏ i ∈ s, (X - Polynomial.C (c i))) ^ 2) /
        algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (∏ i ∈ s, (X - Polynomial.C (c i))) ^ 2 =
      -∑ i ∈ s, 1 / (RatFunc.X - algebraMap characteristic_locus (RatFunc characteristic_locus) (c i)) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    obtain ⟨hE, h1, h2⟩ := ih
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact ratfunc_polynomial_identity (c i) _ _ _ hE h1 h2

end LogDeriv

end

end residue_matrix_condition_6.V.WeierstrassPolynomials_3

namespace residue_matrix_condition_6.V.WeierstrassPolynomials_3

open Polynomial

noncomputable section

section h_arg_12767

variable {characteristic_locus : Type} [Field characteristic_locus] [DecidableEq characteristic_locus]

theorem finite_of_finite_affine_subgroup (l : characteristic_locus) (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C] :
    (marked_points l C).Finite :=
  (Set.toFinite (C : Set (MarkedLabel l).toAffine.Point)).sdiff

theorem valuation_exponent_eq_of_agree (l : characteristic_locus) (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C] :
    valuation_pow_degree_le_of_total_degree_le l C = (finite_of_finite_affine_subgroup l C).toFinset.card + 1 := by
  unfold valuation_pow_degree_le_of_total_degree_le
  rw [← Set.ncard_eq_toFinset_card _ (finite_of_finite_affine_subgroup l C),
    Set.ncard_sdiff_singleton_add_one C.zero_mem (Set.toFinite _)]
  exact Nat.card_coe_set_eq _

theorem map_legendre_cubic (l : characteristic_locus) : algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (f l) =
    RatFunc.X * (RatFunc.X - 1) * (RatFunc.X - algebraMap characteristic_locus (RatFunc characteristic_locus) l) := by
  simp [f, RatFunc.algebraMap_X, RatFunc.algebraMap_C]

theorem weierstrass_cubic_ratfunc (l : characteristic_locus) : algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (derivative (f l)) =
    3 * RatFunc.X ^ 2 - 2 * (1 + algebraMap characteristic_locus (RatFunc characteristic_locus) l) * RatFunc.X +
      algebraMap characteristic_locus (RatFunc characteristic_locus) l := by
  simp [f, derivative_mul, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  ring

theorem eval_cubic_factored (l c : characteristic_locus) : (f l).eval c = c * (c - 1) * (c - l) := by simp [f]

theorem legendre_cubic_derivative_eval (l c : characteristic_locus) : (derivative (f l)).eval c = 3 * c ^ 2 - 2 * (1 + l) * c + l := by
  simp [f, derivative_mul]; ring

theorem ratfunc_eval_div_sub (l c : characteristic_locus) :
    algebraMap characteristic_locus (RatFunc characteristic_locus) ((derivative (f l)).eval c) /
        (RatFunc.X - algebraMap characteristic_locus (RatFunc characteristic_locus) c) +
      2 * algebraMap characteristic_locus (RatFunc characteristic_locus) ((f l).eval c) /
        (RatFunc.X - algebraMap characteristic_locus (RatFunc characteristic_locus) c) ^ 2 =
    RatFunc.X - algebraMap characteristic_locus (RatFunc characteristic_locus) c -
      algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (derivative (f l)) *
        (1 / (RatFunc.X - algebraMap characteristic_locus (RatFunc characteristic_locus) c)) +
      2 * algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (f l) *
        (1 / (RatFunc.X - algebraMap characteristic_locus (RatFunc characteristic_locus) c) ^ 2) := by
  have hu := rat_func_variable_sub_constant_ne_zero c
  rw [map_legendre_cubic, weierstrass_cubic_ratfunc, eval_cubic_factored, legendre_cubic_derivative_eval]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
  field_simp
  ring

end h_arg_12767

end

end residue_matrix_condition_6.V.WeierstrassPolynomials_3

namespace residue_matrix_condition_6.V.WeierstrassPolynomials_3

open Polynomial

noncomputable section

theorem subgroup_card_cast_ne_zero {characteristic_locus : Type} [Field characteristic_locus] [CharZero characteristic_locus] [DecidableEq characteristic_locus] (l : characteristic_locus)
    (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C] : (valuation_pow_degree_le_of_total_degree_le l C : RatFunc characteristic_locus) ≠ 0 := by
  rw [← map_natCast (algebraMap characteristic_locus (RatFunc characteristic_locus))]
  refine (_root_.map_ne_zero _).mpr (Nat.cast_ne_zero.mpr ?_)
  rw [valuation_exponent_eq_of_agree l C]; exact Nat.succ_ne_zero _

end

end residue_matrix_condition_6.V.WeierstrassPolynomials_3

namespace residue_matrix_condition_6.V

open Polynomial residue_matrix_condition_6.V.WeierstrassPolynomials_3

theorem rational_field_weierstrass_identity : weierstrass_field_condition_9 := by
  intro characteristic_locus _ _ _ l C _
  have hfin := finite_of_finite_affine_subgroup l C
  have hn := subgroup_card_cast_ne_zero l C
  obtain ⟨hD, hD1, analytic_norm_bound_eq⟩ := log_derivative_prod_linear hfin.toFinset (fun T => definable_exists_of_reindexing T)
  have h_exists_127 : polynomial_ideal_point_set_condition l C = ∏ T ∈ hfin.toFinset, (X - Polynomial.C (definable_exists_of_reindexing T)) :=
    finprod_mem_eq_finite_toFinset_prod _ hfin
  have h_loc_1100 : CompatibleLieEmbedding l C = (1 / (valuation_pow_degree_le_of_total_degree_le l C : RatFunc characteristic_locus)) *
      ∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap characteristic_locus (RatFunc characteristic_locus) (definable_exists_of_reindexing T)) := by
    rw [← hD1, CompatibleLieEmbedding, h_exists_127]
    field_simp
  have h_loc_11498 : rat_func_transform (CompatibleLieEmbedding l C) = (1 / (valuation_pow_degree_le_of_total_degree_le l C : RatFunc characteristic_locus)) *
      -∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap characteristic_locus (RatFunc characteristic_locus) (definable_exists_of_reindexing T)) ^ 2 := by
    rw [← analytic_norm_bound_eq]
    have e : CompatibleLieEmbedding l C = algebraMap characteristic_locus[X] (RatFunc characteristic_locus)
        (Polynomial.C (1 / (valuation_pow_degree_le_of_total_degree_le l C : characteristic_locus)) * derivative (∏ T ∈ hfin.toFinset, (X - Polynomial.C (definable_exists_of_reindexing T)))) /
        algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (∏ T ∈ hfin.toFinset, (X - Polynomial.C (definable_exists_of_reindexing T))) := by
      rw [CompatibleLieEmbedding, h_exists_127, map_mul, RatFunc.algebraMap_C, map_div₀, map_one, map_natCast]
      field_simp
    rw [e, rat_func_transform_div _ _ hD]
    simp only [derivative_mul, derivative_C, zero_mul, zero_add, map_mul, map_sub, map_pow,
      RatFunc.algebraMap_C, map_div₀, map_one, map_natCast]
    field_simp
  have hsum : ∑ᶠ T ∈ marked_points l C,
      (algebraMap characteristic_locus (RatFunc characteristic_locus) ((derivative (f l)).eval (definable_exists_of_reindexing T)) /
          (RatFunc.X - algebraMap characteristic_locus (RatFunc characteristic_locus) (definable_exists_of_reindexing T)) +
        2 * algebraMap characteristic_locus (RatFunc characteristic_locus) ((f l).eval (definable_exists_of_reindexing T)) /
          (RatFunc.X - algebraMap characteristic_locus (RatFunc characteristic_locus) (definable_exists_of_reindexing T)) ^ 2) =
      (hfin.toFinset.card : RatFunc characteristic_locus) * RatFunc.X -
        algebraMap characteristic_locus (RatFunc characteristic_locus) (∑ T ∈ hfin.toFinset, definable_exists_of_reindexing T) -
        algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (derivative (f l)) *
          ∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap characteristic_locus (RatFunc characteristic_locus) (definable_exists_of_reindexing T)) +
        2 * algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (f l) *
          ∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap characteristic_locus (RatFunc characteristic_locus) (definable_exists_of_reindexing T)) ^ 2 := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    simp only [ratfunc_eval_div_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, map_sum,
      Finset.sum_const, nsmul_eq_mul]
  have hsx : variable_degree_and_coeff_le l C = ∑ T ∈ hfin.toFinset, definable_exists_of_reindexing T := finsum_mem_eq_finite_toFinset_sum _ hfin
  unfold weighted_pair_height complex_vector_action M p
  rw [hsum, h_loc_11498, h_loc_1100, hsx]
  have hcard : (valuation_pow_degree_le_of_total_degree_le l C : RatFunc characteristic_locus) = (hfin.toFinset.card : RatFunc characteristic_locus) + 1 := by
    rw [valuation_exponent_eq_of_agree l C]; push_cast; ring
  generalize ∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap characteristic_locus (RatFunc characteristic_locus) (definable_exists_of_reindexing T)) = A
  generalize ∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap characteristic_locus (RatFunc characteristic_locus) (definable_exists_of_reindexing T)) ^ 2 = B
  simp only [map_div₀, map_sub, map_natCast]
  rw [hcard] at hn ⊢
  field_simp
  ring

end residue_matrix_condition_6.V

namespace residue_matrix_condition_6.V.WeierstrassPolynomials_3

open Polynomial WeierstrassCurve.Affine

noncomputable section

section h_arg_6235

variable {characteristic_locus : Type} [Field characteristic_locus] [DecidableEq characteristic_locus] {L : Type} [Field L] [Algebra characteristic_locus L] [DecidableEq L]

theorem equation_of_nonsingular_1 (l : characteristic_locus) {x y : characteristic_locus} (h : (MarkedLabel l).toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 + exists_adjoin_generator_smul_sq l * x ^ 2 + l * x := by
  have e := h.1
  rw [equation_iff] at e
  simp [MarkedLabel] at e
  linear_combination e

theorem equation_of_base_change (l : characteristic_locus) {x y : L} (h : ((MarkedLabel l).toAffine⁄L).Nonsingular x y) :
    y ^ 2 = x ^ 3 + algebraMap characteristic_locus L (exists_adjoin_generator_smul_sq l) * x ^ 2 + algebraMap characteristic_locus L l * x := by
  have e := h.1
  rw [equation_iff] at e
  simp [MarkedLabel] at e
  linear_combination e

theorem subgroup_coordinate_sub_ne_zero (l : characteristic_locus) (S : ((MarkedLabel l).toAffine⁄L).Point) (T : (MarkedLabel l).toAffine.Point)
    (hS0 : S ≠ 0) (adj_101 : T ≠ 0) (h1 : S ≠ eval_eq_zero_of_aeval_eq_zero_of_indep l L T) (h2 : S ≠ eval_eq_zero_of_aeval_eq_zero_of_indep l L (-T)) :
    definable_exists_of_reindexing S - algebraMap characteristic_locus L (definable_exists_of_reindexing T) ≠ 0 ∧
    definable_exists_of_reindexing (S + eval_eq_zero_of_aeval_eq_zero_of_indep l L T) + definable_exists_of_reindexing (S + eval_eq_zero_of_aeval_eq_zero_of_indep l L (-T)) =
      2 * algebraMap characteristic_locus L (definable_exists_of_reindexing T) +
        2 * algebraMap characteristic_locus L ((derivative (f l)).eval (definable_exists_of_reindexing T)) / (definable_exists_of_reindexing S - algebraMap characteristic_locus L (definable_exists_of_reindexing T)) +
        4 * algebraMap characteristic_locus L ((f l).eval (definable_exists_of_reindexing T)) / (definable_exists_of_reindexing S - algebraMap characteristic_locus L (definable_exists_of_reindexing T)) ^ 2 ∧
    derivation_expansion_with_integral_remainder (S + eval_eq_zero_of_aeval_eq_zero_of_indep l L T) + derivation_expansion_with_integral_remainder (S + eval_eq_zero_of_aeval_eq_zero_of_indep l L (-T)) =
      2 * derivation_expansion_with_integral_remainder S * (-(algebraMap characteristic_locus L ((derivative (f l)).eval (definable_exists_of_reindexing T)) /
          (definable_exists_of_reindexing S - algebraMap characteristic_locus L (definable_exists_of_reindexing T)) ^ 2) -
        4 * algebraMap characteristic_locus L ((f l).eval (definable_exists_of_reindexing T)) / (definable_exists_of_reindexing S - algebraMap characteristic_locus L (definable_exists_of_reindexing T)) ^ 3) := by
  rcases S with _ | ⟨row_state_condition, self_adjoint_lie_projection_sum, hS⟩
  · exact absurd rfl hS0
  rcases T with _ | ⟨complex_cross_ratio, sign_order_of_weights_3, hT⟩
  · exact absurd rfl adj_101
  obtain ⟨hT', hbc⟩ : ∃ h', eval_eq_zero_of_aeval_eq_zero_of_indep l L (.some complex_cross_ratio sign_order_of_weights_3 hT) =
      .some (W' := (MarkedLabel l).toAffine⁄L) (algebraMap characteristic_locus L complex_cross_ratio) (algebraMap characteristic_locus L sign_order_of_weights_3) h' := ⟨_, rfl⟩
  have hx : row_state_condition ≠ algebraMap characteristic_locus L complex_cross_ratio := by
    intro hx
    rcases (Point.X_eq_iff (h₁ := hS) (h₂ := hT')).mp hx with h | h
    · exact h1 (h.trans hbc.symm)
    · exact h2 (by rw [map_neg, hbc]; exact h)
  have hs : row_state_condition - algebraMap characteristic_locus L complex_cross_ratio ≠ 0 := sub_ne_zero.mpr hx
  obtain ⟨hT'', h_arg_6911⟩ : ∃ h', eval_eq_zero_of_aeval_eq_zero_of_indep l L (-(.some complex_cross_ratio sign_order_of_weights_3 hT)) =
      .some (W' := (MarkedLabel l).toAffine⁄L) (algebraMap characteristic_locus L complex_cross_ratio)
        (algebraMap characteristic_locus L ((MarkedLabel l).toAffine.negY complex_cross_ratio sign_order_of_weights_3)) h' := ⟨_, rfl⟩
  rw [hbc, h_arg_6911, Point.add_some (fun h => hx h.1), Point.add_some (fun h => hx h.1)]
  have logarithmic_error_bound_1 := equation_of_base_change l hS
  have eT := congrArg (algebraMap characteristic_locus L) (equation_of_nonsingular_1 l hT)
  simp only [map_add, map_mul, map_pow] at eT
  have hneg : algebraMap characteristic_locus L ((MarkedLabel l).toAffine.negY complex_cross_ratio sign_order_of_weights_3) = -algebraMap characteristic_locus L sign_order_of_weights_3 := by simp [MarkedLabel]
  simp only [definable_exists_of_reindexing, derivation_expansion_with_integral_remainder, addY, negAddY, addX, negY, slope_of_X_ne hx, hneg, eval_cubic_factored, legendre_cubic_derivative_eval]
  simp only [MarkedLabel, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
    WeierstrassCurve.baseChange, map_zero, zero_mul, add_zero, sub_zero, neg_sub, neg_zero]
  have hA : algebraMap characteristic_locus L (exists_adjoin_generator_smul_sq l) = -(1 + algebraMap characteristic_locus L l) := by simp [exists_adjoin_generator_smul_sq]
  rw [hA] at logarithmic_error_bound_1 eT
  simp only [hA, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_neg]
  refine ⟨hs, ?_, ?_⟩
  · field_simp
    linear_combination 2 * logarithmic_error_bound_1 + 2 * eT
  · field_simp
    linear_combination (-2 * self_adjoint_lie_projection_sum) * logarithmic_error_bound_1 + (-6 * self_adjoint_lie_projection_sum) * eT

end h_arg_6235

end

end residue_matrix_condition_6.V.WeierstrassPolynomials_3

namespace residue_matrix_condition_6.V.WeierstrassPolynomials_3

open Polynomial WeierstrassCurve.Affine

noncomputable section

section invariant_set_valuation_extension_condition

variable {characteristic_locus : Type} [Field characteristic_locus] [DecidableEq characteristic_locus]

theorem ratfunc_variable_estimate {L : Type} [Field L] (φ : characteristic_locus →+* L) (a : L) :
    weighted_realization_estimate φ a (RatFunc.X : RatFunc characteristic_locus) a 1 :=
  ⟨X, 1, by simp, by simp [RatFunc.algebraMap_X], by simp, by simp⟩

theorem ratfunc_translate_expansion {L : Type} [Field L] (φ : characteristic_locus →+* L) (a : L) (c d e : characteristic_locus) (h : a - φ c ≠ 0) :
    weighted_realization_estimate φ a
      (algebraMap characteristic_locus (RatFunc characteristic_locus) d / (RatFunc.X - algebraMap characteristic_locus (RatFunc characteristic_locus) c) +
        2 * algebraMap characteristic_locus (RatFunc characteristic_locus) e / (RatFunc.X - algebraMap characteristic_locus (RatFunc characteristic_locus) c) ^ 2)
      (φ d / (a - φ c) + 2 * φ e / (a - φ c) ^ 2)
      (-(φ d / (a - φ c) ^ 2) - 4 * φ e / (a - φ c) ^ 3) := by
  have hu := rat_func_variable_sub_constant_ne_zero c
  refine ⟨Polynomial.C d * (X - Polynomial.C c) + Polynomial.C e + Polynomial.C e,
    (X - Polynomial.C c) ^ 2, by rw [eval₂_pow]; simpa using pow_ne_zero 2 h, ?_, ?_, ?_⟩
  · have e1 : algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (X - Polynomial.C c) =
        RatFunc.X - algebraMap characteristic_locus (RatFunc characteristic_locus) c := by
      simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    have e2 : ∀ t : characteristic_locus, algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (Polynomial.C t) = algebraMap characteristic_locus (RatFunc characteristic_locus) t := by
      intro t; simp [RatFunc.algebraMap_C]
    simp only [map_add, map_mul, map_pow, e1, e2]
    field_simp
    ring
  · simp only [eval₂_add, eval₂_mul, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    field_simp
    ring
  · simp only [derivative_add, derivative_mul, derivative_sub, derivative_pow, derivative_X,
      derivative_C, eval₂_add, eval₂_mul, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, eval₂_one,
      eval₂_zero, eval₂_natCast, zero_mul, zero_add, add_zero, sub_zero, mul_one, map_ofNat, map_natCast, Nat.cast_ofNat, eval₂_ofNat]
    field_simp
    ring

theorem mem_affine_subgroup_finset (l : characteristic_locus) (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C]
    (T : (MarkedLabel l).toAffine.Point) : T ∈ (finite_of_finite_affine_subgroup l C).toFinset ↔ T ∈ C ∧ T ≠ 0 := by
  simp [marked_points]

theorem sum_subgroup_neg {M : Type*} [AddCommMonoid M] (l : characteristic_locus)
    (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C] (g : (MarkedLabel l).toAffine.Point → M) :
    ∑ T ∈ (finite_of_finite_affine_subgroup l C).toFinset, g (-T) = ∑ T ∈ (finite_of_finite_affine_subgroup l C).toFinset, g T := by
  apply Finset.sum_nbij' (fun T => -T) (fun T => -T)
  · intro T hT
    rw [mem_affine_subgroup_finset] at hT ⊢
    exact ⟨C.neg_mem hT.1, neg_ne_zero.mpr hT.2⟩
  · intro T hT
    rw [mem_affine_subgroup_finset] at hT ⊢
    exact ⟨C.neg_mem hT.1, neg_ne_zero.mpr hT.2⟩
  · intro T _; simp
  · intro T _; simp
  · intro T _; rfl

theorem reindexing_value_neg (l : characteristic_locus) (T : (MarkedLabel l).toAffine.Point) : definable_exists_of_reindexing (-T) = definable_exists_of_reindexing T := by
  rcases T with _ | ⟨x, y, h⟩ <;> rfl

theorem subgroup_eq_insert_zero (l : characteristic_locus) (C : AddSubgroup (MarkedLabel l).toAffine.Point) :
    (C : Set (MarkedLabel l).toAffine.Point) = insert 0 (marked_points l C) := by
  rw [marked_points, Set.insert_sdiff_singleton, Set.insert_eq_of_mem C.zero_mem]

theorem sum_subgroup_eq_zero_add {M : Type*} [AddCommMonoid M] (l : characteristic_locus)
    (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C] (g : (MarkedLabel l).toAffine.Point → M) :
    ∑ᶠ T ∈ (C : Set (MarkedLabel l).toAffine.Point), g T =
      g 0 + ∑ T ∈ (finite_of_finite_affine_subgroup l C).toFinset, g T := by
  rw [subgroup_eq_insert_zero, finsum_mem_insert _ (by simp [marked_points]) (finite_of_finite_affine_subgroup l C),
    finsum_mem_eq_finite_toFinset_sum _ (finite_of_finite_affine_subgroup l C)]

theorem finsum_affine_points {M : Type*} [AddCommMonoid M] (l : characteristic_locus)
    (C : AddSubgroup (MarkedLabel l).toAffine.Point) (U : (MarkedLabel l).toAffine.Point) (hU : U ∈ C)
    (g : (MarkedLabel l).toAffine.Point → M) :
    ∑ᶠ T ∈ (C : Set (MarkedLabel l).toAffine.Point), g (U + T) =
      ∑ᶠ T ∈ (C : Set (MarkedLabel l).toAffine.Point), g T := by
  apply finsum_mem_eq_of_bijOn (fun T => U + T)
  · refine ⟨fun T hT => C.add_mem hU hT, fun T _ T' _ h => add_left_cancel h, fun T hT => ?_⟩
    exact ⟨-U + T, C.add_mem (C.neg_mem hU) hT, by simp⟩
  · intro T _; rfl

variable [CharZero characteristic_locus] {L : Type} [Field L] [Algebra characteristic_locus L] [DecidableEq L]

omit [DecidableEq L] in
theorem two_ne_zero_of_char_zero_1 (characteristic_locus : Type) [Field characteristic_locus] [CharZero characteristic_locus] [Algebra characteristic_locus L] : (2 : L) ≠ 0 := by
  rw [← map_ofNat (algebraMap characteristic_locus L) 2]
  exact (_root_.map_ne_zero _).mpr two_ne_zero

theorem lattice_translation_identity (l : characteristic_locus) (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C] (a : L)
    (h : ∀ T ∈ (finite_of_finite_affine_subgroup l C).toFinset, a - algebraMap characteristic_locus L (definable_exists_of_reindexing T) ≠ 0) :
    weighted_realization_estimate (algebraMap characteristic_locus L) a (complex_vector_action l C)
      (a + ∑ T ∈ (finite_of_finite_affine_subgroup l C).toFinset,
        (algebraMap characteristic_locus L ((derivative (f l)).eval (definable_exists_of_reindexing T)) / (a - algebraMap characteristic_locus L (definable_exists_of_reindexing T)) +
          2 * algebraMap characteristic_locus L ((f l).eval (definable_exists_of_reindexing T)) / (a - algebraMap characteristic_locus L (definable_exists_of_reindexing T)) ^ 2))
      (1 + ∑ T ∈ (finite_of_finite_affine_subgroup l C).toFinset,
        (-(algebraMap characteristic_locus L ((derivative (f l)).eval (definable_exists_of_reindexing T)) / (a - algebraMap characteristic_locus L (definable_exists_of_reindexing T)) ^ 2) -
          4 * algebraMap characteristic_locus L ((f l).eval (definable_exists_of_reindexing T)) / (a - algebraMap characteristic_locus L (definable_exists_of_reindexing T)) ^ 3)) := by
  unfold complex_vector_action
  rw [finsum_mem_eq_finite_toFinset_sum _ (finite_of_finite_affine_subgroup l C)]
  exact (ratfunc_variable_estimate _ a).add (weighted_realization_estimate.pol_100 _ _ _ _ fun T hT => ratfunc_translate_expansion _ a _ _ _ (h T hT))

theorem nonzero_of_avoids_subgroup (l : characteristic_locus) (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C]
    (S : ((MarkedLabel l).toAffine⁄L).Point) (hSC : ∀ T ∈ C, S ≠ eval_eq_zero_of_aeval_eq_zero_of_indep l L T) :
    S ≠ 0 ∧ ∀ T ∈ (finite_of_finite_affine_subgroup l C).toFinset,
      definable_exists_of_reindexing S - algebraMap characteristic_locus L (definable_exists_of_reindexing T) ≠ 0 ∧
      definable_exists_of_reindexing (S + eval_eq_zero_of_aeval_eq_zero_of_indep l L T) + definable_exists_of_reindexing (S + eval_eq_zero_of_aeval_eq_zero_of_indep l L (-T)) =
        2 * algebraMap characteristic_locus L (definable_exists_of_reindexing T) +
          2 * algebraMap characteristic_locus L ((derivative (f l)).eval (definable_exists_of_reindexing T)) / (definable_exists_of_reindexing S - algebraMap characteristic_locus L (definable_exists_of_reindexing T)) +
          4 * algebraMap characteristic_locus L ((f l).eval (definable_exists_of_reindexing T)) / (definable_exists_of_reindexing S - algebraMap characteristic_locus L (definable_exists_of_reindexing T)) ^ 2 ∧
      derivation_expansion_with_integral_remainder (S + eval_eq_zero_of_aeval_eq_zero_of_indep l L T) + derivation_expansion_with_integral_remainder (S + eval_eq_zero_of_aeval_eq_zero_of_indep l L (-T)) =
        2 * derivation_expansion_with_integral_remainder S * (-(algebraMap characteristic_locus L ((derivative (f l)).eval (definable_exists_of_reindexing T)) /
            (definable_exists_of_reindexing S - algebraMap characteristic_locus L (definable_exists_of_reindexing T)) ^ 2) -
          4 * algebraMap characteristic_locus L ((f l).eval (definable_exists_of_reindexing T)) / (definable_exists_of_reindexing S - algebraMap characteristic_locus L (definable_exists_of_reindexing T)) ^ 3) := by
  have hS0 : S ≠ 0 := by simpa using hSC 0 C.zero_mem
  refine ⟨hS0, fun T hT => ?_⟩
  rw [mem_affine_subgroup_finset] at hT
  exact subgroup_coordinate_sub_ne_zero l S T hS0 hT.2 (hSC T hT.1) (hSC (-T) (C.neg_mem hT.1))

end invariant_set_valuation_extension_condition

end

end residue_matrix_condition_6.V.WeierstrassPolynomials_3

namespace residue_matrix_condition_6.V

open Polynomial WeierstrassCurve.Affine residue_matrix_condition_6.V.WeierstrassPolynomials_3

theorem rational_field_property : weierstrass_height_condition_12 := by
  intro characteristic_locus _ _ _ l _ _ C _ L _ _ _ S hSC
  obtain ⟨hS0, key⟩ := nonzero_of_avoids_subgroup l C S hSC
  have hrep := lattice_translation_identity l C (definable_exists_of_reindexing S) (fun T hT => (key T hT).1)
  rw [hrep.eval_binary_homogeneous_form.1, finsum_mem_eq_finite_toFinset_sum _ (finite_of_finite_affine_subgroup l C)]
  congr 1
  have hr := sum_subgroup_neg l C (fun T => definable_exists_of_reindexing (S + eval_eq_zero_of_aeval_eq_zero_of_indep l L T) - algebraMap characteristic_locus L (definable_exists_of_reindexing T))
  simp only [reindexing_value_neg] at hr
  have h2 : (2 : L) * ∑ T ∈ (finite_of_finite_affine_subgroup l C).toFinset,
        (definable_exists_of_reindexing (S + eval_eq_zero_of_aeval_eq_zero_of_indep l L T) - algebraMap characteristic_locus L (definable_exists_of_reindexing T)) =
      2 * ∑ T ∈ (finite_of_finite_affine_subgroup l C).toFinset,
        (algebraMap characteristic_locus L ((derivative (f l)).eval (definable_exists_of_reindexing T)) / (definable_exists_of_reindexing S - algebraMap characteristic_locus L (definable_exists_of_reindexing T)) +
          2 * algebraMap characteristic_locus L ((f l).eval (definable_exists_of_reindexing T)) / (definable_exists_of_reindexing S - algebraMap characteristic_locus L (definable_exists_of_reindexing T)) ^ 2) := by
    rw [two_mul]
    nth_rewrite 1 [← hr]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    obtain ⟨-, hx, -⟩ := key T hT
    linear_combination hx
  exact (mul_left_cancel₀ (two_ne_zero_of_char_zero_1 characteristic_locus) h2).symm

theorem rational_field_criterion : elliptic_curve_arithmetic_condition := by
  intro characteristic_locus _ _ _ l _ _ C _ L _ _ _ S hSC
  obtain ⟨hS0, key⟩ := nonzero_of_avoids_subgroup l C S hSC
  have hrep := lattice_translation_identity l C (definable_exists_of_reindexing S) (fun T hT => (key T hT).1)
  rw [hrep.eval_binary_homogeneous_form.2, sum_subgroup_eq_zero_add l C (fun T => derivation_expansion_with_integral_remainder (S + eval_eq_zero_of_aeval_eq_zero_of_indep l L T))]
  simp only [map_zero, add_zero]
  rw [mul_add, mul_one]
  congr 1
  have hr := sum_subgroup_neg l C (fun T => derivation_expansion_with_integral_remainder (S + eval_eq_zero_of_aeval_eq_zero_of_indep l L T))
  have h2 : (2 : L) * ∑ T ∈ (finite_of_finite_affine_subgroup l C).toFinset, derivation_expansion_with_integral_remainder (S + eval_eq_zero_of_aeval_eq_zero_of_indep l L T) =
      2 * (derivation_expansion_with_integral_remainder S * ∑ T ∈ (finite_of_finite_affine_subgroup l C).toFinset,
        (-(algebraMap characteristic_locus L ((derivative (f l)).eval (definable_exists_of_reindexing T)) / (definable_exists_of_reindexing S - algebraMap characteristic_locus L (definable_exists_of_reindexing T)) ^ 2) -
          4 * algebraMap characteristic_locus L ((f l).eval (definable_exists_of_reindexing T)) / (definable_exists_of_reindexing S - algebraMap characteristic_locus L (definable_exists_of_reindexing T)) ^ 3)) := by
    rw [two_mul]
    nth_rewrite 1 [← hr]
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    obtain ⟨-, -, hy⟩ := key T hT
    linear_combination hy
  exact (mul_left_cancel₀ (two_ne_zero_of_char_zero_1 characteristic_locus) h2).symm

end residue_matrix_condition_6.V

namespace residue_matrix_condition_6.V.WeierstrassPolynomials_3

open Polynomial WeierstrassCurve.Affine

noncomputable section

variable {characteristic_locus : Type} [Field characteristic_locus] [CharZero characteristic_locus] [DecidableEq characteristic_locus] {L : Type} [Field L] [Algebra characteristic_locus L]
  [DecidableEq L]

theorem translate_ne_subgroup_point (l : characteristic_locus) (C : AddSubgroup (MarkedLabel l).toAffine.Point)
    (S : ((MarkedLabel l).toAffine⁄L).Point) (hSC : ∀ T ∈ C, S ≠ eval_eq_zero_of_aeval_eq_zero_of_indep l L T) (U : (MarkedLabel l).toAffine.Point)
    (hU : U ∈ C) : ∀ T ∈ C, S + eval_eq_zero_of_aeval_eq_zero_of_indep l L U ≠ eval_eq_zero_of_aeval_eq_zero_of_indep l L T := by
  intro T hT h
  apply hSC (T - U) (C.sub_mem hT hU)
  rw [map_sub, ← h, add_sub_cancel_right]

theorem eval_rat_func_of_disjoint (l : characteristic_locus) (h0 : l ≠ 0) (h1 : l ≠ 1)
    (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C]
    (S : ((MarkedLabel l).toAffine⁄L).Point) (hSC : ∀ T ∈ C, S ≠ eval_eq_zero_of_aeval_eq_zero_of_indep l L T) :
    RatFunc.eval (algebraMap characteristic_locus L) (definable_exists_of_reindexing S) (complex_vector_action l C) =
      ∑ᶠ T ∈ (C : Set (MarkedLabel l).toAffine.Point), definable_exists_of_reindexing (S + eval_eq_zero_of_aeval_eq_zero_of_indep l L T) -
        ∑ T ∈ (finite_of_finite_affine_subgroup l C).toFinset, algebraMap characteristic_locus L (definable_exists_of_reindexing T) := by
  rw [residue_matrix_condition_6.V.rational_field_property characteristic_locus l h0 h1 C L S hSC, sum_subgroup_eq_zero_add l C (fun T => definable_exists_of_reindexing (S + eval_eq_zero_of_aeval_eq_zero_of_indep l L T)),
    finsum_mem_eq_finite_toFinset_sum _ (finite_of_finite_affine_subgroup l C), Finset.sum_sub_distrib]
  simp only [map_zero, add_zero]
  ring

end

end residue_matrix_condition_6.V.WeierstrassPolynomials_3

namespace residue_matrix_condition_6.V

open Polynomial WeierstrassCurve.Affine residue_matrix_condition_6.V.WeierstrassPolynomials_3

theorem weierstrass_rat_func_identity : weierstrass_number_field_condition_3 := by
  intro characteristic_locus _ _ _ l h0 h1 C _ L _ _ _ S hSC U hU
  have h_loc_13849 := translate_ne_subgroup_point l C S hSC U hU
  have trace_bound_of_entry_bounds : ∀ {M : Type} [AddCommMonoid M] (g : ((MarkedLabel l).toAffine⁄L).Point → M),
      ∑ᶠ T ∈ (C : Set (MarkedLabel l).toAffine.Point), g (S + eval_eq_zero_of_aeval_eq_zero_of_indep l L U + eval_eq_zero_of_aeval_eq_zero_of_indep l L T) =
        ∑ᶠ T ∈ (C : Set (MarkedLabel l).toAffine.Point), g (S + eval_eq_zero_of_aeval_eq_zero_of_indep l L T) := by
    intro M _ g
    have := finsum_affine_points l C U hU (fun T => g (S + eval_eq_zero_of_aeval_eq_zero_of_indep l L T))
    simp only [map_add, ← add_assoc] at this
    exact this
  refine ⟨?_, ?_⟩
  · rw [eval_rat_func_of_disjoint l h0 h1 C _ h_loc_13849, eval_rat_func_of_disjoint l h0 h1 C _ hSC,
      trace_bound_of_entry_bounds (fun P => definable_exists_of_reindexing P)]
  · rw [rational_field_criterion characteristic_locus l h0 h1 C L _ h_loc_13849, rational_field_criterion characteristic_locus l h0 h1 C L _ hSC, trace_bound_of_entry_bounds (fun P => derivation_expansion_with_integral_remainder P)]

end residue_matrix_condition_6.V

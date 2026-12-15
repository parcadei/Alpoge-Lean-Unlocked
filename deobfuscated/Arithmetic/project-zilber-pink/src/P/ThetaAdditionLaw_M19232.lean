import Mathlib
import P.EvalEqZeroOfAevalEqZeroOfIndep_M81519
import P.ExistsBoundedLocalIdealExpansion_M91288

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.V.WeierstrassFunctions

open Polynomial

noncomputable section

section NaturalScalarFamilyCondition

variable {characteristic_locus : Type} [Field characteristic_locus]

local notation "alg" => algebraMap characteristic_locus[X] (RatFunc characteristic_locus)

theorem rat_func_eq_div (p q : characteristic_locus[X]) (hq : q ≠ 0) :
    (alg p / alg q).num * q = p * (alg p / alg q).denom := by
  have h := RatFunc.num_div_denom (alg p / alg q)
  rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _))
    (RatFunc.algebraMap_ne_zero hq)] at h
  rw [← map_mul, ← map_mul] at h
  exact IsFractionRing.injective characteristic_locus[X] (RatFunc characteristic_locus) h

theorem rational_function_quotient_rule (p q : characteristic_locus[X]) (hq : q ≠ 0) :
    residue_matrix_condition_6.rat_func_transform (alg p / alg q) = alg (derivative p * q - p * derivative q) / (alg q) ^ 2 := by
  set z := alg p / alg q
  have h1 := rat_func_eq_div p q hq
  have h2 := congrArg derivative h1
  simp only [derivative_mul] at h2
  have hd : z.denom ≠ 0 := RatFunc.denom_ne_zero _
  unfold residue_matrix_condition_6.rat_func_transform
  rw [div_eq_div_iff (pow_ne_zero _ (RatFunc.algebraMap_ne_zero hd))
    (pow_ne_zero _ (RatFunc.algebraMap_ne_zero hq))]
  simp only [← map_pow, ← map_mul]
  congr 1
  linear_combination (z.denom * q) * h2 - (derivative z.denom * q + z.denom * derivative q) * h1

theorem rep (z : RatFunc characteristic_locus) : z = alg z.num / alg z.denom := (RatFunc.num_div_denom z).symm

theorem rat_func_transform_add (x y : RatFunc characteristic_locus) :
    residue_matrix_condition_6.rat_func_transform (x + y) = residue_matrix_condition_6.rat_func_transform x + residue_matrix_condition_6.rat_func_transform y := by
  have hx := RatFunc.denom_ne_zero x
  have hy := RatFunc.denom_ne_zero y
  have e : x + y = alg (x.num * y.denom + y.num * x.denom) / alg (x.denom * y.denom) := by
    conv_lhs => rw [rep x, rep y]
    rw [div_add_div _ _ (RatFunc.algebraMap_ne_zero hx) (RatFunc.algebraMap_ne_zero hy)]
    simp only [map_add, map_mul]
    ring
  have ex : residue_matrix_condition_6.rat_func_transform x = residue_matrix_condition_6.rat_func_transform (alg x.num / alg x.denom) := by rw [← rep x]
  have specialize_coefficients : residue_matrix_condition_6.rat_func_transform y = residue_matrix_condition_6.rat_func_transform (alg y.num / alg y.denom) := by rw [← rep y]
  rw [e, ex, specialize_coefficients, rational_function_quotient_rule _ _ hx, rational_function_quotient_rule _ _ hy, rational_function_quotient_rule _ _ (mul_ne_zero hx hy)]
  have hx' := RatFunc.algebraMap_ne_zero hx
  have hy' := RatFunc.algebraMap_ne_zero hy
  simp only [derivative_mul, derivative_add, map_add, map_mul, map_sub]
  field_simp
  ring

theorem rat_func_transform_zero : residue_matrix_condition_6.rat_func_transform (0 : RatFunc characteristic_locus) = 0 := by
  simp [residue_matrix_condition_6.rat_func_transform]

def rat_func_transform_add_hom : RatFunc characteristic_locus →+ RatFunc characteristic_locus where
  toFun := residue_matrix_condition_6.rat_func_transform
  map_zero' := rat_func_transform_zero
  map_add' := rat_func_transform_add

theorem rat_func_eval_eq_div {L : Type} [Field L] (φ : characteristic_locus →+* L) (s : L) (r : RatFunc characteristic_locus) (p q : characteristic_locus[X])
    (hr : r * alg q = alg p) (hs : q.eval₂ φ s ≠ 0) :
    RatFunc.eval φ s r = p.eval₂ φ s / q.eval₂ φ s := by
  have hq : q ≠ 0 := by rintro rfl; simp at hs
  have hr' : r = alg p / alg q := by
    rw [eq_div_iff (RatFunc.algebraMap_ne_zero hq)]; exact hr
  have hdvd : r.denom ∣ q := (RatFunc.denom_dvd hq).mpr ⟨p, hr'⟩
  have hds : r.denom.eval₂ φ s ≠ 0 := fun h0 =>
    hs (Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero φ s hdvd h0)
  have h1 : r.num * q = p * r.denom := by rw [hr']; exact rat_func_eq_div p q hq
  unfold RatFunc.eval
  rw [div_eq_div_iff hds hs, ← eval₂_mul, ← eval₂_mul, h1]

end NaturalScalarFamilyCondition

section bounded_trace_orthogonal_approximation

variable {characteristic_locus : Type} [Field characteristic_locus] [CharZero characteristic_locus] [DecidableEq characteristic_locus]

local notation "alg" => algebraMap characteristic_locus[X] (RatFunc characteristic_locus)
local notation "linear_independent_of_integral_coeffs" => algebraMap characteristic_locus (RatFunc characteristic_locus)

variable (l : characteristic_locus) (C : AddSubgroup (residue_matrix_condition_6.MarkedLabel l).toAffine.Point) [Finite C]

theorem exists_least_finite_coeff_set : (residue_matrix_condition_6.marked_points l C).Finite := (Set.toFinite (C : Set (residue_matrix_condition_6.MarkedLabel l).toAffine.Point)).sdiff

def automorphic_subspace : Finset (residue_matrix_condition_6.MarkedLabel l).toAffine.Point := (exists_least_finite_coeff_set l C).toFinset

theorem mem_automorphic_subspace_iff {T : (residue_matrix_condition_6.MarkedLabel l).toAffine.Point} : T ∈ automorphic_subspace l C ↔ T ∈ residue_matrix_condition_6.marked_points l C := by
  simp [automorphic_subspace]

theorem weierstrass_projection_factorization : residue_matrix_condition_6.polynomial_ideal_point_set_condition l C = ∏ T ∈ automorphic_subspace l C, (X - Polynomial.C (residue_matrix_condition_6.definable_exists_of_reindexing T)) := by
  unfold residue_matrix_condition_6.polynomial_ideal_point_set_condition automorphic_subspace
  exact finprod_mem_eq_finite_toFinset_prod _ (exists_least_finite_coeff_set l C)

theorem ideal_point_ne_zero : residue_matrix_condition_6.polynomial_ideal_point_set_condition l C ≠ 0 := by
  rw [weierstrass_projection_factorization]
  exact Finset.prod_ne_zero_iff.mpr fun T _ => X_sub_C_ne_zero _

theorem eval_kernel_polynomial {L : Type} [Field L] (φ : characteristic_locus →+* L) (s : L) :
    (residue_matrix_condition_6.polynomial_ideal_point_set_condition l C).eval₂ φ s = ∏ T ∈ automorphic_subspace l C, (s - φ (residue_matrix_condition_6.definable_exists_of_reindexing T)) := by
  rw [weierstrass_projection_factorization, eval₂_finsetProd]
  simp

def term (T : (residue_matrix_condition_6.MarkedLabel l).toAffine.Point) : RatFunc characteristic_locus :=
  linear_independent_of_integral_coeffs ((derivative (residue_matrix_condition_6.f l)).eval (residue_matrix_condition_6.definable_exists_of_reindexing T)) / (RatFunc.X - linear_independent_of_integral_coeffs (residue_matrix_condition_6.definable_exists_of_reindexing T)) +
    2 * linear_independent_of_integral_coeffs ((residue_matrix_condition_6.f l).eval (residue_matrix_condition_6.definable_exists_of_reindexing T)) / (RatFunc.X - linear_independent_of_integral_coeffs (residue_matrix_condition_6.definable_exists_of_reindexing T)) ^ 2

theorem integer_index_measure_bound : residue_matrix_condition_6.V.complex_vector_action l C = RatFunc.X + ∑ T ∈ automorphic_subspace l C, term l T := by
  unfold residue_matrix_condition_6.V.complex_vector_action automorphic_subspace
  rw [finsum_mem_eq_finite_toFinset_sum _ (exists_least_finite_coeff_set l C)]
  rfl

theorem rat_func_sub_const (c : characteristic_locus) : RatFunc.X - linear_independent_of_integral_coeffs c = alg (X - Polynomial.C c) := by
  simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]

theorem rat_func_variable_sub_constant_ne_zero (c : characteristic_locus) : RatFunc.X - linear_independent_of_integral_coeffs c ≠ 0 := by
  rw [rat_func_sub_const]; exact RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero c)

theorem rat_func_pole_expansion (a b c : characteristic_locus) :
    residue_matrix_condition_6.rat_func_transform (linear_independent_of_integral_coeffs a / (RatFunc.X - linear_independent_of_integral_coeffs c) + 2 * linear_independent_of_integral_coeffs b / (RatFunc.X - linear_independent_of_integral_coeffs c) ^ 2) =
      -(linear_independent_of_integral_coeffs a / (RatFunc.X - linear_independent_of_integral_coeffs c) ^ 2 + 4 * linear_independent_of_integral_coeffs b / (RatFunc.X - linear_independent_of_integral_coeffs c) ^ 3) := by
  have hq : (X - Polynomial.C c) ^ 2 ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero c)
  have h0 : RatFunc.X - RatFunc.C c ≠ 0 := by
    have := rat_func_variable_sub_constant_ne_zero (characteristic_locus := characteristic_locus) c; simpa using this
  have e : linear_independent_of_integral_coeffs a / (RatFunc.X - linear_independent_of_integral_coeffs c) + 2 * linear_independent_of_integral_coeffs b / (RatFunc.X - linear_independent_of_integral_coeffs c) ^ 2 =
      alg (Polynomial.C a * (X - Polynomial.C c) + 2 * Polynomial.C b) /
        alg ((X - Polynomial.C c) ^ 2) := by
    simp only [map_add, map_mul, map_pow, map_sub, map_ofNat, RatFunc.algebraMap_C,
      RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C]
    field_simp
  rw [e, rational_function_quotient_rule _ _ hq]
  simp only [derivative_add, derivative_mul, derivative_C, derivative_sub, derivative_X,
    derivative_pow, derivative_ofNat, map_zero, map_one, map_add, map_mul, map_sub, map_pow, map_natCast, map_ofNat,
    RatFunc.algebraMap_C, RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C]
  field_simp
  ring

theorem weierstrass_eval_identity : residue_matrix_condition_6.rat_func_transform (residue_matrix_condition_6.V.complex_vector_action l C) = 1 - ∑ T ∈ automorphic_subspace l C,
    (linear_independent_of_integral_coeffs ((derivative (residue_matrix_condition_6.f l)).eval (residue_matrix_condition_6.definable_exists_of_reindexing T)) / (RatFunc.X - linear_independent_of_integral_coeffs (residue_matrix_condition_6.definable_exists_of_reindexing T)) ^ 2 +
      4 * linear_independent_of_integral_coeffs ((residue_matrix_condition_6.f l).eval (residue_matrix_condition_6.definable_exists_of_reindexing T)) / (RatFunc.X - linear_independent_of_integral_coeffs (residue_matrix_condition_6.definable_exists_of_reindexing T)) ^ 3) := by
  have h := map_sum (rat_func_transform_add_hom (characteristic_locus := characteristic_locus)) (term l) (automorphic_subspace l C)
  have hX : residue_matrix_condition_6.rat_func_transform (RatFunc.X : RatFunc characteristic_locus) = 1 := by
    rw [← RatFunc.algebraMap_X, residue_matrix_condition_6.derivative_algebra_map_poly]; simp
  rw [integer_index_measure_bound, rat_func_transform_add, hX]
  change 1 + rat_func_transform_add_hom (∑ T ∈ automorphic_subspace l C, term l T) = _
  rw [h, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun T _ => ?_
  exact rat_func_pole_expansion _ _ _

theorem action_mul_square_eq : ∃ N : characteristic_locus[X], residue_matrix_condition_6.V.complex_vector_action l C * alg (residue_matrix_condition_6.polynomial_ideal_point_set_condition l C ^ 2) = alg N := by
  rw [integer_index_measure_bound, add_mul]
  have hsum : ∃ p : characteristic_locus[X], (∑ T ∈ automorphic_subspace l C, term l T) * alg (residue_matrix_condition_6.polynomial_ideal_point_set_condition l C ^ 2) = alg p := by
    refine Finset.sum_induction _ (fun r => ∃ p : characteristic_locus[X], r * alg (residue_matrix_condition_6.polynomial_ideal_point_set_condition l C ^ 2) = alg p)
      ?_ ?_ ?_
    · rintro r1 r2 ⟨p1, h1⟩ ⟨p2, h2⟩
      exact ⟨p1 + p2, by rw [add_mul, h1, h2, map_add]⟩
    · exact ⟨0, by simp⟩
    · intro T hT
      obtain ⟨q, hq⟩ : (X - Polynomial.C (residue_matrix_condition_6.definable_exists_of_reindexing T)) ∣ residue_matrix_condition_6.polynomial_ideal_point_set_condition l C := by
        rw [weierstrass_projection_factorization]; exact Finset.dvd_prod_of_mem _ hT
      refine ⟨Polynomial.C ((derivative (residue_matrix_condition_6.f l)).eval (residue_matrix_condition_6.definable_exists_of_reindexing T)) * (X - Polynomial.C (residue_matrix_condition_6.definable_exists_of_reindexing T)) * q ^ 2
        + 2 * Polynomial.C ((residue_matrix_condition_6.f l).eval (residue_matrix_condition_6.definable_exists_of_reindexing T)) * q ^ 2, ?_⟩
      have h0 : RatFunc.X - RatFunc.C (residue_matrix_condition_6.definable_exists_of_reindexing T) ≠ 0 := by
        have := rat_func_variable_sub_constant_ne_zero (characteristic_locus := characteristic_locus) (residue_matrix_condition_6.definable_exists_of_reindexing T); simpa using this
      rw [hq, term]
      simp only [map_add, map_mul, map_pow, map_sub, map_ofNat, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C]
      field_simp
  obtain ⟨p, hp⟩ := hsum
  refine ⟨X * residue_matrix_condition_6.polynomial_ideal_point_set_condition l C ^ 2 + p, ?_⟩
  rw [hp, map_add, map_mul, RatFunc.algebraMap_X]

def ThetaAdditionLaw : RatFunc characteristic_locus :=
  alg (residue_matrix_condition_6.f l) * residue_matrix_condition_6.rat_func_transform (residue_matrix_condition_6.V.complex_vector_action l C) ^ 2 - aeval (residue_matrix_condition_6.V.complex_vector_action l C) (residue_matrix_condition_6.g l C)

theorem eval_modular_cubic {L : Type} [Field L] (φ : characteristic_locus →+* L) (z : L) :
    (residue_matrix_condition_6.g l C).eval₂ φ z = z ^ 3 + φ (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l) * z ^ 2 + φ (l - 5 * residue_matrix_condition_6.affine_height_le_of_pullback_vanishes l C) * z +
      φ (-4 * residue_matrix_condition_6.exists_adjoin_generator_smul_sq l * residue_matrix_condition_6.affine_height_le_of_pullback_vanishes l C - 7 * residue_matrix_condition_6.homogeneous_quotient_span_eq_iff l C) := by
  simp [residue_matrix_condition_6.g]

theorem weierstrass_coefficient_formula (z : RatFunc characteristic_locus) :
    aeval z (residue_matrix_condition_6.g l C) = z ^ 3 + linear_independent_of_integral_coeffs (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l) * z ^ 2 + linear_independent_of_integral_coeffs (l - 5 * residue_matrix_condition_6.affine_height_le_of_pullback_vanishes l C) * z +
      linear_independent_of_integral_coeffs (-4 * residue_matrix_condition_6.exists_adjoin_generator_smul_sq l * residue_matrix_condition_6.affine_height_le_of_pullback_vanishes l C - 7 * residue_matrix_condition_6.homogeneous_quotient_span_eq_iff l C) := by
  simp [residue_matrix_condition_6.g]

def weierstrass_polynomial_1 (N E : characteristic_locus[X]) : characteristic_locus[X] := derivative N * E - N * derivative E

def characteristic_polynomial_combination (N E : characteristic_locus[X]) : characteristic_locus[X] :=
  residue_matrix_condition_6.f l * weierstrass_polynomial_1 N E ^ 2 -
    (N ^ 3 + Polynomial.C (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l) * N ^ 2 * E + Polynomial.C (l - 5 * residue_matrix_condition_6.affine_height_le_of_pullback_vanishes l C) * N * E ^ 2 +
      Polynomial.C (-4 * residue_matrix_condition_6.exists_adjoin_generator_smul_sq l * residue_matrix_condition_6.affine_height_le_of_pullback_vanishes l C - 7 * residue_matrix_condition_6.homogeneous_quotient_span_eq_iff l C) * E ^ 3) * E

theorem exists_theta_addition_numerator : ∃ N : characteristic_locus[X],
    residue_matrix_condition_6.V.complex_vector_action l C * alg (residue_matrix_condition_6.polynomial_ideal_point_set_condition l C ^ 2) = alg N ∧
    residue_matrix_condition_6.rat_func_transform (residue_matrix_condition_6.V.complex_vector_action l C) * alg ((residue_matrix_condition_6.polynomial_ideal_point_set_condition l C ^ 2) ^ 2) = alg (weierstrass_polynomial_1 N (residue_matrix_condition_6.polynomial_ideal_point_set_condition l C ^ 2)) ∧
    ThetaAdditionLaw l C * alg ((residue_matrix_condition_6.polynomial_ideal_point_set_condition l C ^ 2) ^ 4) = alg (characteristic_polynomial_combination l C N (residue_matrix_condition_6.polynomial_ideal_point_set_condition l C ^ 2)) := by
  obtain ⟨N, hN⟩ := action_mul_square_eq l C
  have h_loc_1940 : residue_matrix_condition_6.polynomial_ideal_point_set_condition l C ^ 2 ≠ 0 := pow_ne_zero _ (ideal_point_ne_zero l C)
  generalize residue_matrix_condition_6.polynomial_ideal_point_set_condition l C ^ 2 = E at hN h_loc_1940 ⊢
  have h_ne_zero_1026 : alg E ≠ 0 := RatFunc.algebraMap_ne_zero h_loc_1940
  have hX : residue_matrix_condition_6.V.complex_vector_action l C = alg N / alg E := by rw [eq_div_iff h_ne_zero_1026]; exact hN
  have h_mem_1673 : residue_matrix_condition_6.rat_func_transform (residue_matrix_condition_6.V.complex_vector_action l C) = alg (weierstrass_polynomial_1 N E) / (alg E) ^ 2 := by
    rw [hX, rational_function_quotient_rule _ _ h_loc_1940]; rfl
  refine ⟨N, hN, ?_, ?_⟩
  · rw [h_mem_1673, (algebraMap characteristic_locus[X] (RatFunc characteristic_locus)).map_pow]; field_simp
  · rw [ThetaAdditionLaw, weierstrass_coefficient_formula, h_mem_1673, hX, characteristic_polynomial_combination]
    simp only [RingHom.map_pow, RingHom.map_mul, RingHom.map_add, RingHom.map_sub, RatFunc.algebraMap_C,
      RatFunc.algebraMap_eq_C]
    field_simp

theorem eval_rat_func_transform {L : Type} [Field L] (φ : characteristic_locus →+* L) (s : L) (hs : (residue_matrix_condition_6.polynomial_ideal_point_set_condition l C).eval₂ φ s ≠ 0) :
    RatFunc.eval φ s (ThetaAdditionLaw l C) = (residue_matrix_condition_6.f l).eval₂ φ s * (RatFunc.eval φ s (residue_matrix_condition_6.rat_func_transform (residue_matrix_condition_6.V.complex_vector_action l C))) ^ 2 -
      (residue_matrix_condition_6.g l C).eval₂ φ (RatFunc.eval φ s (residue_matrix_condition_6.V.complex_vector_action l C)) := by
  obtain ⟨N, hN, hN2, hA⟩ := exists_theta_addition_numerator l C
  have hE : (residue_matrix_condition_6.polynomial_ideal_point_set_condition l C ^ 2).eval₂ φ s ≠ 0 := by rw [eval₂_pow]; exact pow_ne_zero _ hs
  have double_block_equiv_1 : ((residue_matrix_condition_6.polynomial_ideal_point_set_condition l C ^ 2) ^ 2).eval₂ φ s ≠ 0 := by rw [eval₂_pow]; exact pow_ne_zero _ hE
  have submodule_criterion_eq : ((residue_matrix_condition_6.polynomial_ideal_point_set_condition l C ^ 2) ^ 4).eval₂ φ s ≠ 0 := by rw [eval₂_pow]; exact pow_ne_zero _ hE
  rw [rat_func_eval_eq_div φ s _ _ _ hN hE, rat_func_eval_eq_div φ s _ _ _ hN2 double_block_equiv_1, rat_func_eval_eq_div φ s _ _ _ hA submodule_criterion_eq, eval_modular_cubic]
  generalize residue_matrix_condition_6.polynomial_ideal_point_set_condition l C ^ 2 = E at hE double_block_equiv_1 submodule_criterion_eq ⊢
  simp only [characteristic_polynomial_combination, eval₂_sub, eval₂_mul, eval₂_add, eval₂_pow, eval₂_C] at double_block_equiv_1 submodule_criterion_eq ⊢
  field_simp

end bounded_trace_orthogonal_approximation


section Val

variable {characteristic_locus : Type} [Field characteristic_locus] {L : Type} [Field L] [Algebra characteristic_locus L]
  {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ)

local notation "am" => algebraMap characteristic_locus L

theorem valuation_scalar_le_one (hw : ∀ c : characteristic_locus, c ≠ 0 → w (am c) = 1) (c : characteristic_locus) : w (am c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (hw c hc).le

theorem mul_lt_one' {x y : Γ} (hx : x ≤ 1) (hy : y < 1) : x * y < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_left' hx) hy

theorem exists_uniform_lattice_bound_1 (hw : ∀ c : characteristic_locus, c ≠ 0 → w (am c) = 1) (p : characteristic_locus[X]) {a : L} (ha : w a ≤ 1) :
    w (p.eval₂ am a) ≤ 1 := by
  rw [eval₂_eq_sum_range]
  refine Valuation.map_sum_le w fun i _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (valuation_scalar_le_one w hw _) (pow_le_one' ha i)

theorem abs_val_form_le (hw : ∀ c : characteristic_locus, c ≠ 0 → w (am c) = 1) (p : characteristic_locus[X]) {a b : L} (ha : w a ≤ 1)
    (hb : w b ≤ 1) (hab : w (a - b) < 1) : w (p.eval₂ am a - p.eval₂ am b) < 1 := by
  rw [eval₂_eq_sum_range, eval₂_eq_sum_range, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt w one_ne_zero fun i _ => ?_
  rw [← mul_sub, ← geom_sum₂_mul, map_mul, map_mul]
  refine mul_lt_one' (valuation_scalar_le_one w hw _) (mul_lt_one' ?_ hab)
  refine Valuation.map_sum_le w fun j _ => ?_
  rw [map_mul, map_pow, map_pow]
  exact mul_le_one' (pow_le_one' ha _) (pow_le_one' hb _)

theorem one_lt_valuation_inv {ε : L} (hε : w ε < 1) (hε0 : ε ≠ 0) : 1 < w ε⁻¹ := by
  by_contra h
  rw [not_lt] at h
  have : w ε⁻¹ * w ε < 1 := mul_lt_one' h hε
  rw [← map_mul, inv_mul_cancel₀ hε0, map_one] at this
  exact lt_irrefl _ this

theorem finrank_span_aeval_le (hw : ∀ c : characteristic_locus, c ≠ 0 → w (am c) = 1) {ε : L} (hε : w ε < 1) (hε0 : ε ≠ 0)
    (p : characteristic_locus[X]) (hp : p ≠ 0) : 1 ≤ w (p.eval₂ am ε⁻¹) := by
  let _ : Invertible ε⁻¹ := invertibleOfNonzero (inv_ne_zero hε0)
  have h1 := eval₂_reverse_mul_pow am ε⁻¹ p
  rw [invOf_eq_inv, inv_inv] at h1
  have hlc : w (am p.leadingCoeff) = 1 := hw _ (leadingCoeff_ne_zero.mpr hp)
  have h2 : w (p.reverse.eval₂ am ε) = 1 := by
    have hd := abs_val_form_le w hw p.reverse (a := ε) (b := 0) hε.le (by simp) (by simpa using hε)
    rw [eval₂_at_zero, coeff_zero_reverse] at hd
    rw [Valuation.map_eq_of_sub_lt w (by rw [hlc]; exact hd), hlc]
  rw [← h1, map_mul, h2, one_mul, map_pow]
  exact one_le_pow₀ (one_lt_valuation_inv w hε hε0).le

theorem exists_eval_encoding {M : Type} [Field M] (ι : RatFunc characteristic_locus →+* M) :
    ∃ V : ValuationSubring M, (∀ c : characteristic_locus, c ≠ 0 → V.valuation (ι (algebraMap characteristic_locus (RatFunc characteristic_locus) c)) = 1) ∧
      V.valuation (ι RatFunc.X) < 1 := by
  classical
  set v0 := (Polynomial.idealX characteristic_locus).valuation (RatFunc characteristic_locus) with height_cons_one_le_sum
  set local_pair_relation := v0.valuationSubring
  have hmem : ∀ p : characteristic_locus[X], algebraMap characteristic_locus[X] (RatFunc characteristic_locus) p ∈ local_pair_relation := fun p => by
    rw [Valuation.mem_valuationSubring_iff]
    exact (Polynomial.idealX characteristic_locus).valuation_le_one p
  have hX : v0 RatFunc.X < 1 := by
    rw [← RatFunc.algebraMap_X, IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact Ideal.mem_span_singleton_self _
  let definable_relation_of_terms : local_pair_relation →+* M := ι.comp local_pair_relation.subtype
  obtain ⟨V, hV, hloc⟩ := IsLocalRing.exists_factor_valuationRing definable_relation_of_terms
  refine ⟨V, fun c hc => ?_, ?_⟩
  · have h1 : ∀ c : characteristic_locus, V.valuation (ι (algebraMap characteristic_locus (RatFunc characteristic_locus) c)) ≤ 1 := fun c => by
      rw [ValuationSubring.valuation_le_one_iff]
      have := hV ⟨_, hmem (Polynomial.C c)⟩
      simpa [definable_relation_of_terms, RatFunc.algebraMap_C] using this
    have h2 := h1 c⁻¹
    have h3 : V.valuation (ι (algebraMap characteristic_locus (RatFunc characteristic_locus) c)) *
        V.valuation (ι (algebraMap characteristic_locus (RatFunc characteristic_locus) c⁻¹)) = 1 := by
      rw [← map_mul, ← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one, map_one]
    by_contra eva_108
    have : V.valuation (ι (algebraMap characteristic_locus (RatFunc characteristic_locus) c)) < 1 := lt_of_le_of_ne (h1 c) eva_108
    have h4 := mul_lt_one' h2 this
    rw [mul_comm, h3] at h4
    exact lt_irrefl _ h4
  · have hXm : algebraMap characteristic_locus[X] (RatFunc characteristic_locus) Polynomial.X ∈ local_pair_relation := hmem _
    set x0 : local_pair_relation := ⟨_, hXm⟩
    have h_loc_6260 : ¬ IsUnit x0 := by
      intro hu
      obtain ⟨b, hb⟩ := hu.exists_right_inv
      have hb' : (RatFunc.X : RatFunc characteristic_locus) * (b : RatFunc characteristic_locus) = 1 := by
        have := congrArg Subtype.val hb; simpa [x0, RatFunc.algebraMap_X] using this
      have hbv : v0 b ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).mp b.2
      have h5 := mul_lt_one' hbv hX
      rw [mul_comm, ← map_mul, hb', map_one] at h5
      exact lt_irrefl _ h5
    have h_loc_12229 : ¬ IsUnit (definable_relation_of_terms.codRestrict V.toSubring hV x0) := fun h => h_loc_6260 (hloc.map_nonunit _ h)
    have abv_100 := (V.valuation_lt_one_iff (definable_relation_of_terms.codRestrict V.toSubring hV x0)).mp h_loc_12229
    simpa [definable_relation_of_terms, x0, RatFunc.algebraMap_X] using abv_100

end Val

section h_arg_1296

variable {characteristic_locus : Type} [Field characteristic_locus] [CharZero characteristic_locus] [DecidableEq characteristic_locus] {L : Type} [Field L] [Algebra characteristic_locus L]
  {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ)

local notation "am" => algebraMap characteristic_locus L

theorem eval_zero_of_specialization_zero (hw : ∀ c : characteristic_locus, c ≠ 0 → w (am c) = 1) (c : characteristic_locus) : am c ∈ w.integer :=
  valuation_scalar_le_one w hw c

theorem inv_sub_inv_1 {ε c : L} (hε0 : ε ≠ 0) (hc : 1 - c * ε ≠ 0) :
    (ε⁻¹ - c)⁻¹ = ε * (1 - c * ε)⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [mul_comm c ε] at hc
  field_simp

theorem valuation_one_sub_mul_eq_one {ε c : L} (hε : w ε < 1) (hc : w c ≤ 1) : w (1 - c * ε) = 1 :=
  Valuation.map_one_sub_of_lt w (by rw [map_mul]; exact mul_lt_one' hc hε)

theorem valuation_translation_estimate (hw : ∀ c : characteristic_locus, c ≠ 0 → w (am c) = 1) (l : characteristic_locus) {ε : L} (hε : w ε < 1)
    (hε0 : ε ≠ 0) {c d η tripotent_period_estimate : L} (hc : w c ≤ 1) (hd : w d ≤ 1)
    (hη : η ^ 2 = ε⁻¹ * (ε⁻¹ - 1) * (ε⁻¹ - am l)) (has_deriv_at_linear_mul_difference : d ^ 2 = c * (c - 1) * (c - am l))
    (hxp : tripotent_period_estimate = ((η - d) / (ε⁻¹ - c)) ^ 2 - am (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l) - ε⁻¹ - c) : w (tripotent_period_estimate - c) < 1 := by
  have hu1 := valuation_one_sub_mul_eq_one w hε hc
  have hu0 : 1 - c * ε ≠ 0 := fun h => by rw [h, map_zero] at hu1; exact zero_ne_one hu1
  set t := (ε⁻¹ - c)⁻¹ with ht
  have hs0 : ε⁻¹ - c ≠ 0 := by
    intro h; apply hu0
    have h' : c = ε⁻¹ := by linear_combination -h
    rw [h', inv_mul_cancel₀ hε0, sub_self]
  have polynomial_criterion_of_level_bounds : (ε⁻¹ - c) * t = 1 := mul_inv_cancel₀ hs0
  have htv : w t < 1 := by
    rw [ht, inv_sub_inv_1 hε0 hu0, map_mul, map_inv₀, hu1, inv_one, mul_one]; exact hε
  have hl : w (am l) ≤ 1 := valuation_scalar_le_one w hw l
  have polynomial_differentiation : am (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l) = -(1 + am l) := by simp [residue_matrix_condition_6.exists_adjoin_generator_smul_sq]
  set A' := 3 * c ^ 2 - 2 * (1 + am l) * c + am l
  set B' := c * (c - 1) * (c - am l)
  have hA' : w A' ≤ 1 := by
    have : A' ∈ w.integer := by
      apply_rules [Subring.add_mem, Subring.sub_mem, Subring.mul_mem, Subring.pow_mem,
        Subring.one_mem, ofNat_mem]
    exact this
  have hB' : w B' ≤ 1 := by
    have : B' ∈ w.integer := by
      apply_rules [Subring.add_mem, Subring.sub_mem, Subring.mul_mem, Subring.pow_mem,
        Subring.one_mem, ofNat_mem]
    exact this
  have key : tripotent_period_estimate - c = A' * t + 2 * B' * t ^ 2 - 2 * d * (η * t ^ 2) := by
    rw [hxp, div_eq_mul_inv, ← ht, polynomial_differentiation]
    linear_combination t ^ 2 * hη + t ^ 2 * has_deriv_at_linear_mul_difference +
      ((ε⁻¹ - c) * ((ε⁻¹ - c) * t + 1) + (3 * c - (1 + am l)) * ((ε⁻¹ - c) * t + 1) + A' * t) * polynomial_criterion_of_level_bounds
  have hsq : (η * t ^ 2) ^ 2 = t + (3 * c - (1 + am l)) * t ^ 2 + A' * t ^ 3 + B' * t ^ 4 := by
    rw [mul_pow, hη]
    linear_combination (t * (((ε⁻¹ - c) * t) ^ 2 + (ε⁻¹ - c) * t + 1) +
      (3 * c - (1 + am l)) * t ^ 2 * ((ε⁻¹ - c) * t + 1) + A' * t ^ 3) * polynomial_criterion_of_level_bounds
  have height_pair_one : w (t ^ 2) < 1 := by rw [pow_two, map_mul]; exact mul_lt_one' htv.le htv
  have height_affine_pair_le : w (t ^ 3) < 1 := by rw [pow_succ, map_mul]; exact mul_lt_one' height_pair_one.le htv
  have analytic_estimate_of_local_bounds : w (t ^ 4) < 1 := by rw [pow_succ, map_mul]; exact mul_lt_one' height_affine_pair_le.le htv
  have h_lt_556 : w (η * t ^ 2) < 1 := by
    by_contra h
    rw [not_lt] at h
    have h1 : 1 ≤ w ((η * t ^ 2) ^ 2) := by rw [map_pow]; exact one_le_pow₀ h
    have h2 : w ((η * t ^ 2) ^ 2) < 1 := by
      rw [hsq]
      refine Valuation.map_add_lt w (Valuation.map_add_lt w (Valuation.map_add_lt w htv ?_) ?_) ?_
      · rw [map_mul]; exact mul_lt_one' (by
          have : 3 * c - (1 + am l) ∈ w.integer := by
            apply_rules [Subring.add_mem, Subring.sub_mem, Subring.mul_mem, Subring.one_mem, ofNat_mem]
          exact this) height_pair_one
      · rw [map_mul]; exact mul_lt_one' hA' height_affine_pair_le
      · rw [map_mul]; exact mul_lt_one' hB' analytic_estimate_of_local_bounds
    exact absurd h1 (not_le.mpr h2)
  have h2B : w (2 * B') ≤ 1 := by
    have : 2 * B' ∈ w.integer := Subring.mul_mem _ (ofNat_mem _ 2) hB'
    exact this
  have h_loc_17252 : w (2 * d) ≤ 1 := by
    have : 2 * d ∈ w.integer := Subring.mul_mem _ (ofNat_mem _ 2) hd
    exact this
  rw [key]
  refine lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt (Valuation.map_add_lt w ?_ ?_) ?_)
  · rw [map_mul]; exact mul_lt_one' hA' htv
  · rw [map_mul]; exact mul_lt_one' h2B height_pair_one
  · rw [map_mul]; exact mul_lt_one' h_loc_17252 h_lt_556

end h_arg_1296

theorem weierstrass_remainder_expansion {L : Type} [Field L] (e T1 adjoint_translation_formula r1 r2 lL : L) (he : e ≠ 0) :
    e⁻¹ * (e⁻¹ - 1) * (e⁻¹ - lL) * (1 - (T1 * e ^ 2 + 2 * adjoint_translation_formula * e ^ 3 + e ^ 4 * r2)) ^ 2 -
      ((e⁻¹ * (1 + T1 * e ^ 2 + adjoint_translation_formula * e ^ 3 + e ^ 4 * r1)) ^ 3 +
        -(1 + lL) * (e⁻¹ * (1 + T1 * e ^ 2 + adjoint_translation_formula * e ^ 3 + e ^ 4 * r1)) ^ 2 +
        (lL - 5 * T1) * (e⁻¹ * (1 + T1 * e ^ 2 + adjoint_translation_formula * e ^ 3 + e ^ 4 * r1)) +
        (-4 * -(1 + lL) * T1 - 7 * adjoint_translation_formula)) = e * (-2 * r2 - 3 * r1 + 2 * (1 + lL) * (2 * adjoint_translation_formula + r2 * e) + 2 * (1 + lL) * (adjoint_translation_formula + r1 * e) -
        2 * lL * (T1 + 2 * adjoint_translation_formula * e + r2 * e ^ 2) +
        (T1 + 2 * adjoint_translation_formula * e + r2 * e ^ 2) ^ 2 * (1 - (1 + lL) * e + lL * e ^ 2) -
        3 * (T1 + adjoint_translation_formula * e + r1 * e ^ 2) ^ 2 - e ^ 2 * (T1 + adjoint_translation_formula * e + r1 * e ^ 2) ^ 3 +
        (1 + lL) * e * (T1 + adjoint_translation_formula * e + r1 * e ^ 2) ^ 2 - (lL - 5 * T1) * (T1 + adjoint_translation_formula * e + r1 * e ^ 2)) := by
  field_simp
  ring

theorem remainder_mem_subring {L : Type} [Field L] (S : Subring L) {e T1 adjoint_translation_formula r1 r2 lL : L} (he : e ∈ S) (h1 : T1 ∈ S)
    (h2 : adjoint_translation_formula ∈ S) (hr1 : r1 ∈ S) (rea_104 : r2 ∈ S) (hl : lL ∈ S) : (-2 * r2 - 3 * r1 + 2 * (1 + lL) * (2 * adjoint_translation_formula + r2 * e) + 2 * (1 + lL) * (adjoint_translation_formula + r1 * e) -
        2 * lL * (T1 + 2 * adjoint_translation_formula * e + r2 * e ^ 2) +
        (T1 + 2 * adjoint_translation_formula * e + r2 * e ^ 2) ^ 2 * (1 - (1 + lL) * e + lL * e ^ 2) -
        3 * (T1 + adjoint_translation_formula * e + r1 * e ^ 2) ^ 2 - e ^ 2 * (T1 + adjoint_translation_formula * e + r1 * e ^ 2) ^ 3 +
        (1 + lL) * e * (T1 + adjoint_translation_formula * e + r1 * e ^ 2) ^ 2 - (lL - 5 * T1) * (T1 + adjoint_translation_formula * e + r1 * e ^ 2)) ∈ S := by
  have power_growth_estimate_of_le_pow : (2 : L) ∈ S := ofNat_mem S 2
  have polynomial_bound_by_sixth_power : (3 : L) ∈ S := ofNat_mem S 3
  have mixed_sum_le_cube : (5 : L) ∈ S := ofNat_mem S 5
  have hp : T1 + adjoint_translation_formula * e + r1 * e ^ 2 ∈ S := by
    refine S.add_mem (S.add_mem h1 (S.mul_mem h2 he)) (S.mul_mem hr1 (S.pow_mem he 2))
  have hq : T1 + 2 * adjoint_translation_formula * e + r2 * e ^ 2 ∈ S := by
    refine S.add_mem (S.add_mem h1 (S.mul_mem (S.mul_mem power_growth_estimate_of_le_pow h2) he)) (S.mul_mem rea_104 (S.pow_mem he 2))
  have level_ne_one : 1 + lL ∈ S := S.add_mem S.one_mem hl
  generalize T1 + adjoint_translation_formula * e + r1 * e ^ 2 = p at hp ⊢
  generalize T1 + 2 * adjoint_translation_formula * e + r2 * e ^ 2 = q at hq ⊢
  generalize 1 + lL = m at level_ne_one ⊢
  apply_rules (maxDepth := 100) [Subring.add_mem, Subring.sub_mem, Subring.mul_mem, Subring.pow_mem,
    Subring.one_mem, Subring.neg_mem]

section h_arg_10049

variable {characteristic_locus : Type} [Field characteristic_locus] [CharZero characteristic_locus] [DecidableEq characteristic_locus] {L : Type} [Field L] [Algebra characteristic_locus L]
  {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ)

local notation "am" => algebraMap characteristic_locus L

variable (l : characteristic_locus) (C : AddSubgroup (residue_matrix_condition_6.MarkedLabel l).toAffine.Point) [Finite C]

theorem sum_kernel_linear_coeff : ∑ T ∈ automorphic_subspace l C, am ((derivative (residue_matrix_condition_6.f l)).eval (residue_matrix_condition_6.definable_exists_of_reindexing T)) = am (residue_matrix_condition_6.affine_height_le_of_pullback_vanishes l C) := by
  rw [residue_matrix_condition_6.affine_height_le_of_pullback_vanishes, finsum_mem_eq_finite_toFinset_sum _ (exists_least_finite_coeff_set l C), map_sum]; rfl

theorem sum_kernel_constant_coeff : ∑ T ∈ automorphic_subspace l C, (am (residue_matrix_condition_6.definable_exists_of_reindexing T) * am ((derivative (residue_matrix_condition_6.f l)).eval (residue_matrix_condition_6.definable_exists_of_reindexing T)) +
    2 * am ((residue_matrix_condition_6.f l).eval (residue_matrix_condition_6.definable_exists_of_reindexing T))) = am (residue_matrix_condition_6.homogeneous_quotient_span_eq_iff l C) := by
  rw [residue_matrix_condition_6.homogeneous_quotient_span_eq_iff, finsum_mem_eq_finite_toFinset_sum _ (exists_least_finite_coeff_set l C), map_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  simp only [map_add, map_mul, map_ofNat]
  ring

theorem translated_point_expansion (hw : ∀ c : characteristic_locus, c ≠ 0 → w (am c) = 1) {ε : L} (hε : w ε < 1) (hε0 : ε ≠ 0)
    {h_arg_14001 h_arg_4395 : L}
    (hX : h_arg_14001 = ε⁻¹ + ∑ T ∈ automorphic_subspace l C, (am ((derivative (residue_matrix_condition_6.f l)).eval (residue_matrix_condition_6.definable_exists_of_reindexing T)) / (ε⁻¹ - am (residue_matrix_condition_6.definable_exists_of_reindexing T)) +
      2 * am ((residue_matrix_condition_6.f l).eval (residue_matrix_condition_6.definable_exists_of_reindexing T)) / (ε⁻¹ - am (residue_matrix_condition_6.definable_exists_of_reindexing T)) ^ 2))
    (h_mem_1673 : h_arg_4395 = 1 - ∑ T ∈ automorphic_subspace l C, (am ((derivative (residue_matrix_condition_6.f l)).eval (residue_matrix_condition_6.definable_exists_of_reindexing T)) / (ε⁻¹ - am (residue_matrix_condition_6.definable_exists_of_reindexing T)) ^ 2 +
      4 * am ((residue_matrix_condition_6.f l).eval (residue_matrix_condition_6.definable_exists_of_reindexing T)) / (ε⁻¹ - am (residue_matrix_condition_6.definable_exists_of_reindexing T)) ^ 3)) :
    w ((residue_matrix_condition_6.f l).eval₂ am ε⁻¹ * h_arg_4395 ^ 2 - (residue_matrix_condition_6.g l C).eval₂ am h_arg_14001) < 1 := by
  set A : (residue_matrix_condition_6.MarkedLabel l).toAffine.Point → L := fun T => am ((derivative (residue_matrix_condition_6.f l)).eval (residue_matrix_condition_6.definable_exists_of_reindexing T)) with hA
  set B : (residue_matrix_condition_6.MarkedLabel l).toAffine.Point → L := fun T => am ((residue_matrix_condition_6.f l).eval (residue_matrix_condition_6.definable_exists_of_reindexing T)) with hB
  set c : (residue_matrix_condition_6.MarkedLabel l).toAffine.Point → L := fun T => am (residue_matrix_condition_6.definable_exists_of_reindexing T) with hc
  set u : (residue_matrix_condition_6.MarkedLabel l).toAffine.Point → L := fun T => (1 - c T * ε)⁻¹ with hu
  have h_mem_2316 : ∀ T, c T ∈ w.integer := fun T => eval_zero_of_specialization_zero w hw _
  have hAI : ∀ T, A T ∈ w.integer := fun T => eval_zero_of_specialization_zero w hw _
  have hBI : ∀ T, B T ∈ w.integer := fun T => eval_zero_of_specialization_zero w hw _
  have hu1 : ∀ T, w (1 - c T * ε) = 1 := fun T => valuation_one_sub_mul_eq_one w hε (h_mem_2316 T)
  have hu0 : ∀ T, 1 - c T * ε ≠ 0 := fun T h => by
    have := hu1 T; rw [h, map_zero] at this; exact zero_ne_one this
  have h_ne_zero_489 : ∀ T, u T * (1 - c T * ε) = 1 := fun T => inv_mul_cancel₀ (hu0 T)
  have h_mem_1432 : ∀ T, u T ∈ w.integer := fun T => by
    show w (u T) ≤ 1
    rw [hu, map_inv₀, hu1, inv_one]
  have hinv : ∀ T, (ε⁻¹ - c T)⁻¹ = ε * u T := fun T => inv_sub_inv_1 hε0 (hu0 T)
  set r : (residue_matrix_condition_6.MarkedLabel l).toAffine.Point → L :=
    fun T => A T * c T ^ 2 * u T + 2 * B T * c T * u T * (1 + u T) with hr
  set q : (residue_matrix_condition_6.MarkedLabel l).toAffine.Point → L :=
    fun T => A T * c T ^ 2 * u T * (u T + 2) + 4 * B T * c T * u T * (u T ^ 2 + u T + 1) with hq
  have derivation_tower_empty_tail : ∀ T, ε * (A T / (ε⁻¹ - c T) + 2 * B T / (ε⁻¹ - c T) ^ 2) =
      A T * ε ^ 2 + (c T * A T + 2 * B T) * ε ^ 3 + ε ^ 4 * r T := fun T => by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, hinv]
    linear_combination (A T * ε ^ 2 * (1 + c T * ε) + 2 * B T * ε ^ 3 * (u T + 1)) * h_ne_zero_489 T
  have countable_field_growth_estimate : ∀ T, A T / (ε⁻¹ - c T) ^ 2 + 4 * B T / (ε⁻¹ - c T) ^ 3 =
      A T * ε ^ 2 + (2 * (c T * A T + 2 * B T)) * ε ^ 3 + ε ^ 4 * q T := fun T => by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow, hinv]
    linear_combination (A T * ε ^ 2 * (u T * (1 + c T * ε) + 1 + 2 * c T * ε) +
      4 * B T * ε ^ 3 * (u T ^ 2 + u T + 1)) * h_ne_zero_489 T
  set h_loc_7310 := ∑ T ∈ automorphic_subspace l C, r T
  set rho_eq_of_mem_level_two := ∑ T ∈ automorphic_subspace l C, q T
  have h_le_5827 : h_loc_7310 ∈ w.integer := Subring.sum_mem _ fun T _ => by
    show r T ∈ w.integer
    apply_rules [Subring.add_mem, Subring.sub_mem, Subring.mul_mem, Subring.pow_mem,
      Subring.one_mem, ofNat_mem, hAI, hBI, h_mem_2316, h_mem_1432]
  have h_le_2977 : rho_eq_of_mem_level_two ∈ w.integer := Subring.sum_mem _ fun T _ => by
    show q T ∈ w.integer
    apply_rules [Subring.add_mem, Subring.sub_mem, Subring.mul_mem, Subring.pow_mem,
      Subring.one_mem, ofNat_mem, hAI, hBI, h_mem_2316, h_mem_1432]
  have e1 : ∑ T ∈ automorphic_subspace l C, A T = am (residue_matrix_condition_6.affine_height_le_of_pullback_vanishes l C) := sum_kernel_linear_coeff l C
  have e2 : ∑ T ∈ automorphic_subspace l C, (c T * A T + 2 * B T) = am (residue_matrix_condition_6.homogeneous_quotient_span_eq_iff l C) := sum_kernel_constant_coeff l C
  have h_loc_2332 : h_arg_14001 = ε⁻¹ * (1 + am (residue_matrix_condition_6.affine_height_le_of_pullback_vanishes l C) * ε ^ 2 + am (residue_matrix_condition_6.homogeneous_quotient_span_eq_iff l C) * ε ^ 3 + ε ^ 4 * h_loc_7310) := by
    have h1 : ε * h_arg_14001 = 1 + am (residue_matrix_condition_6.affine_height_le_of_pullback_vanishes l C) * ε ^ 2 + am (residue_matrix_condition_6.homogeneous_quotient_span_eq_iff l C) * ε ^ 3 + ε ^ 4 * h_loc_7310 := by
      rw [hX, mul_add, mul_inv_cancel₀ hε0, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun T _ => derivation_tower_empty_tail T, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, e1, e2]
      ring
    rw [← h1]; field_simp
  have h_loc_5000 : h_arg_4395 = 1 - (am (residue_matrix_condition_6.affine_height_le_of_pullback_vanishes l C) * ε ^ 2 + 2 * am (residue_matrix_condition_6.homogeneous_quotient_span_eq_iff l C) * ε ^ 3 + ε ^ 4 * rho_eq_of_mem_level_two) := by
    rw [h_mem_1673, Finset.sum_congr rfl fun T _ => countable_field_growth_estimate T, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, e1, e2]
  have hf : (residue_matrix_condition_6.f l).eval₂ am ε⁻¹ = ε⁻¹ * (ε⁻¹ - 1) * (ε⁻¹ - am l) := by simp [residue_matrix_condition_6.f]
  have h2 : am (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l) = -(1 + am l) := by simp [residue_matrix_condition_6.exists_adjoin_generator_smul_sq]
  have h3 : am (l - 5 * residue_matrix_condition_6.affine_height_le_of_pullback_vanishes l C) = am l - 5 * am (residue_matrix_condition_6.affine_height_le_of_pullback_vanishes l C) := by
    simp only [map_sub, map_mul, map_ofNat]
  have h4 : am (-4 * residue_matrix_condition_6.exists_adjoin_generator_smul_sq l * residue_matrix_condition_6.affine_height_le_of_pullback_vanishes l C - 7 * residue_matrix_condition_6.homogeneous_quotient_span_eq_iff l C) =
      -4 * -(1 + am l) * am (residue_matrix_condition_6.affine_height_le_of_pullback_vanishes l C) - 7 * am (residue_matrix_condition_6.homogeneous_quotient_span_eq_iff l C) := by
    simp only [map_sub, map_mul, map_neg, map_add, map_one, map_ofNat, residue_matrix_condition_6.exists_adjoin_generator_smul_sq]
  rw [eval_modular_cubic, hf, h2, h3, h4, h_loc_2332, h_loc_5000, weierstrass_remainder_expansion _ _ _ _ _ _ hε0, map_mul, mul_comm]
  refine mul_lt_one' ?_ hε
  have pol_110 : am (residue_matrix_condition_6.affine_height_le_of_pullback_vanishes l C) ∈ w.integer := eval_zero_of_specialization_zero w hw _
  have polynomial_relation_iff : am (residue_matrix_condition_6.homogeneous_quotient_span_eq_iff l C) ∈ w.integer := eval_zero_of_specialization_zero w hw _
  have h_loc_18130 : am l ∈ w.integer := eval_zero_of_specialization_zero w hw _
  have h_mem_957 : ε ∈ w.integer := hε.le
  generalize am (residue_matrix_condition_6.affine_height_le_of_pullback_vanishes l C) = T1 at pol_110 ⊢
  generalize am (residue_matrix_condition_6.homogeneous_quotient_span_eq_iff l C) = adjoint_translation_formula at polynomial_relation_iff ⊢
  generalize am l = lL at h_loc_18130 ⊢
  generalize h_loc_7310 = r1 at h_le_5827 ⊢
  generalize rho_eq_of_mem_level_two = r2 at h_le_2977 ⊢
  generalize ε = e at h_mem_957 ⊢
  exact remainder_mem_subring w.integer h_mem_957 pol_110 polynomial_relation_iff h_le_5827 h_le_2977 h_loc_18130

end h_arg_10049


section Main

variable {characteristic_locus : Type} [Field characteristic_locus] [CharZero characteristic_locus] [DecidableEq characteristic_locus]

open WeierstrassCurve WeierstrassCurve.Affine

theorem base_change_affine_point_some (l : characteristic_locus) (L : Type) [Field L] [Algebra characteristic_locus L] [DecidableEq L] {x y : characteristic_locus}
    (h : (residue_matrix_condition_6.MarkedLabel l).toAffine.Nonsingular x y) :
    ∃ h', residue_matrix_condition_6.V.eval_eq_zero_of_aeval_eq_zero_of_indep l L (Point.some x y h) = Point.some (algebraMap characteristic_locus L x) (algebraMap characteristic_locus L y) h' :=
  ⟨_, rfl⟩

theorem equation_iff_sq_eq_eval (l : characteristic_locus) {L : Type} [Field L] [Algebra characteristic_locus L] (x y : L) :
    ((residue_matrix_condition_6.MarkedLabel l).toAffine⁄L).Equation x y ↔ y ^ 2 = (residue_matrix_condition_6.f l).eval₂ (algebraMap characteristic_locus L) x := by
  rw [equation_iff]
  simp only [residue_matrix_condition_6.MarkedLabel, residue_matrix_condition_6.exists_adjoin_generator_smul_sq, residue_matrix_condition_6.f, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
    WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆,
    eval₂_mul, eval₂_sub, eval₂_X, eval₂_C, eval₂_one, map_zero, map_neg, map_add, map_one]
  constructor <;> intro h <;> linear_combination h

theorem theta_addition_law_eq_zero (h_arg_1043 : residue_matrix_condition_6.V.weierstrass_number_field_condition_3) (l : characteristic_locus) (hlo_200 : l ≠ 0) (level_ne_one : l ≠ 1)
    (C : AddSubgroup (residue_matrix_condition_6.MarkedLabel l).toAffine.Point) [Finite C] : ThetaAdditionLaw l C = 0 := by
  classical
  let L := AlgebraicClosure (RatFunc characteristic_locus)
  obtain ⟨V, hVc, h_le_6203⟩ := exists_eval_encoding (algebraMap (RatFunc characteristic_locus) L)
  set w := V.valuation
  have hw : ∀ c : characteristic_locus, c ≠ 0 → w (algebraMap characteristic_locus L c) = 1 := fun c hc => by
    rw [IsScalarTower.algebraMap_apply characteristic_locus (RatFunc characteristic_locus) L]; exact hVc c hc
  set ε : L := algebraMap (RatFunc characteristic_locus) L RatFunc.X with h_arg_3884
  have hε : w ε < 1 := h_le_6203
  have hε0 : ε ≠ 0 := by
    rw [h_arg_3884]; exact (_root_.map_ne_zero _).mpr RatFunc.X_ne_zero
  have h_lt_808 : 1 < w ε⁻¹ := one_lt_valuation_inv w hε hε0
  have h_loc_14106 : ∀ c : characteristic_locus, ε⁻¹ ≠ algebraMap characteristic_locus L c := fun c h => by
    have := valuation_scalar_le_one w hw c; rw [← h] at this; exact absurd h_lt_808 (not_lt.mpr this)
  have hinj : ∀ p : characteristic_locus[X], p ≠ 0 → p.eval₂ (algebraMap characteristic_locus L) ε⁻¹ ≠ 0 := fun p hp h => by
    have := finrank_span_aeval_le w hw hε hε0 p hp
    rw [h, map_zero] at this
    exact absurd this (not_le.mpr zero_lt_one)
  have hφ : nonZeroDivisors characteristic_locus[X] ≤ (nonZeroDivisors L).comap (Polynomial.aeval ε⁻¹ : characteristic_locus[X] →ₐ[characteristic_locus] L) := fun p hp => by
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, aeval_def]
    exact hinj p (nonZeroDivisors.ne_zero hp)
  set φ := RatFunc.liftAlgHom (Polynomial.aeval ε⁻¹ : characteristic_locus[X] →ₐ[characteristic_locus] L) hφ
  have exi_115 : ∀ r, RatFunc.eval (algebraMap characteristic_locus L) ε⁻¹ r = φ r := fun r => by
    rw [RatFunc.liftAlgHom_apply, RatFunc.eval, aeval_def, aeval_def]
  have h_loc_6306 : φ RatFunc.X = ε⁻¹ := by rw [← exi_115, RatFunc.eval_X]
  have hφc : ∀ c, φ (algebraMap characteristic_locus (RatFunc characteristic_locus) c) = algebraMap characteristic_locus L c := fun c => φ.commutes c
  have h_loc_23846 : RatFunc.eval (algebraMap characteristic_locus L) ε⁻¹ (residue_matrix_condition_6.V.complex_vector_action l C) = ε⁻¹ + ∑ T ∈ automorphic_subspace l C,
      (algebraMap characteristic_locus L ((derivative (residue_matrix_condition_6.f l)).eval (residue_matrix_condition_6.definable_exists_of_reindexing T)) / (ε⁻¹ - algebraMap characteristic_locus L (residue_matrix_condition_6.definable_exists_of_reindexing T)) +
        2 * algebraMap characteristic_locus L ((residue_matrix_condition_6.f l).eval (residue_matrix_condition_6.definable_exists_of_reindexing T)) / (ε⁻¹ - algebraMap characteristic_locus L (residue_matrix_condition_6.definable_exists_of_reindexing T)) ^ 2) := by
    rw [exi_115, integer_index_measure_bound, map_add, map_sum, h_loc_6306]
    congr 1
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [term, map_add, map_div₀, map_mul, map_sub, map_pow, map_ofNat, h_loc_6306, hφc]
  have h_loc_16843 : RatFunc.eval (algebraMap characteristic_locus L) ε⁻¹ (residue_matrix_condition_6.rat_func_transform (residue_matrix_condition_6.V.complex_vector_action l C)) = 1 - ∑ T ∈ automorphic_subspace l C,
      (algebraMap characteristic_locus L ((derivative (residue_matrix_condition_6.f l)).eval (residue_matrix_condition_6.definable_exists_of_reindexing T)) / (ε⁻¹ - algebraMap characteristic_locus L (residue_matrix_condition_6.definable_exists_of_reindexing T)) ^ 2 +
        4 * algebraMap characteristic_locus L ((residue_matrix_condition_6.f l).eval (residue_matrix_condition_6.definable_exists_of_reindexing T)) / (ε⁻¹ - algebraMap characteristic_locus L (residue_matrix_condition_6.definable_exists_of_reindexing T)) ^ 3) := by
    rw [exi_115, weierstrass_eval_identity, map_sub, map_one, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [map_add, map_div₀, map_mul, map_sub, map_pow, map_ofNat, h_loc_6306, hφc]
  have h_ne_zero_305 : (residue_matrix_condition_6.polynomial_ideal_point_set_condition l C).eval₂ (algebraMap characteristic_locus L) ε⁻¹ ≠ 0 := hinj _ (ideal_point_ne_zero l C)
  have hR : w (RatFunc.eval (algebraMap characteristic_locus L) ε⁻¹ (ThetaAdditionLaw l C)) < 1 := by
    rw [eval_rat_func_transform l C _ _ h_ne_zero_305]; exact translated_point_expansion w l C hw hε hε0 h_loc_23846 h_loc_16843
  have hlo_146 : (2 : L) ≠ 0 := by
    have := (algebraMap characteristic_locus L).injective.ne (two_ne_zero (α := characteristic_locus)); simpa using this
  have h_mem_1235 : (residue_matrix_condition_6.f l).eval₂ (algebraMap characteristic_locus L) ε⁻¹ =
      ε⁻¹ * (ε⁻¹ - 1) * (ε⁻¹ - algebraMap characteristic_locus L l) := by simp [residue_matrix_condition_6.f]
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq ((residue_matrix_condition_6.f l).eval₂ (algebraMap characteristic_locus L) ε⁻¹) two_pos
  rw [h_mem_1235] at hη
  have hlt_103 : η ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hη
    rcases mul_eq_zero.mp hη.symm with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact h_loc_14106 0 (by rw [map_zero]; exact h)
      · exact h_loc_14106 1 (by rw [map_one]; exact sub_eq_zero.mp h)
    · exact h_loc_14106 l (sub_eq_zero.mp h)
  have hS : ((residue_matrix_condition_6.MarkedLabel l).toAffine⁄L).Nonsingular ε⁻¹ η := by
    rw [nonsingular_iff']
    refine ⟨?_, Or.inr ?_⟩
    · rw [equation_iff_sq_eq_eval, hη, h_mem_1235]
    · simp [residue_matrix_condition_6.MarkedLabel]
      intro h; apply hlt_103
      first
        | exact h
        | exact (mul_eq_zero.mp (show (2 : L) * η = 0 by linear_combination h)).resolve_left hlo_146
  let S : ((residue_matrix_condition_6.MarkedLabel l).toAffine⁄L).Point := .some _ _ hS
  have hSC : ∀ T ∈ C, S ≠ residue_matrix_condition_6.V.eval_eq_zero_of_aeval_eq_zero_of_indep l L T := by
    intro T _ h
    cases T with
    | zero =>
      have h0 : residue_matrix_condition_6.V.eval_eq_zero_of_aeval_eq_zero_of_indep l L Point.zero = 0 := map_zero _
      rw [h0] at h
      have hS0 : (Point.some _ _ hS : ((residue_matrix_condition_6.MarkedLabel l).toAffine⁄L).Point) ≠ 0 := fun h' => by cases h'
      exact hS0 h
    | some x y hT =>
      obtain ⟨h', e⟩ := base_change_affine_point_some l L hT
      rw [e] at h
      simp only [S, Point.some.injEq] at h
      exact h_loc_14106 x h.1
  have submodule_criterion_eq : (residue_matrix_condition_6.polynomial_ideal_point_set_condition l C ^ 2) ^ 4 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (ideal_point_ne_zero l C))
  have h_loc_4192 : (ThetaAdditionLaw l C).denom ∣ (residue_matrix_condition_6.polynomial_ideal_point_set_condition l C ^ 2) ^ 4 := by
    obtain ⟨N, -, -, hA⟩ := exists_theta_addition_numerator l C
    refine (RatFunc.denom_dvd submodule_criterion_eq).mpr ⟨characteristic_polynomial_combination l C N (residue_matrix_condition_6.polynomial_ideal_point_set_condition l C ^ 2), ?_⟩
    rw [eq_div_iff (RatFunc.algebraMap_ne_zero submodule_criterion_eq)]; exact hA
  have hroots : ∀ T ∈ automorphic_subspace l C, (ThetaAdditionLaw l C).num.eval (residue_matrix_condition_6.definable_exists_of_reindexing T) = 0 := by
    intro T hT
    obtain ⟨h_lt_1099, adj_101⟩ := (mem_automorphic_subspace_iff l C).mp hT
    cases T with
    | zero => exact (adj_101 rfl).elim
    | some x y h_loc_13634 =>
      show (ThetaAdditionLaw l C).num.eval x = 0
      obtain ⟨hT'', h_loc_22319⟩ := base_change_affine_point_some l L h_loc_13634
      have eva_108 : ε⁻¹ ≠ algebraMap characteristic_locus L x := h_loc_14106 x
      have log_height_add_le_of_finrank_le : S + residue_matrix_condition_6.V.eval_eq_zero_of_aeval_eq_zero_of_indep l L (.some x y h_loc_13634) =
          .some _ _ (nonsingular_add hS hT'' (fun h => eva_108 h.1)) := by
        rw [h_loc_22319]; exact Point.add_of_X_ne eva_108
      have h_loc_5578 := (equation_iff_sq_eq_eval l _ _).mp (nonsingular_add hS hT'' (fun h => eva_108 h.1)).1
      have h_loc_6460 : ((residue_matrix_condition_6.MarkedLabel l).toAffine⁄L).addX ε⁻¹ (algebraMap characteristic_locus L x)
          (((residue_matrix_condition_6.MarkedLabel l).toAffine⁄L).slope ε⁻¹ (algebraMap characteristic_locus L x) η (algebraMap characteristic_locus L y)) =
          ((η - algebraMap characteristic_locus L y) / (ε⁻¹ - algebraMap characteristic_locus L x)) ^ 2 -
          algebraMap characteristic_locus L (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l) - ε⁻¹ - algebraMap characteristic_locus L x := by
        rw [slope_of_X_ne eva_108]
        simp [residue_matrix_condition_6.MarkedLabel, WeierstrassCurve.baseChange]
      have has_deriv_at_linear_mul_difference : algebraMap characteristic_locus L y ^ 2 = algebraMap characteristic_locus L x * (algebraMap characteristic_locus L x - 1) *
          (algebraMap characteristic_locus L x - algebraMap characteristic_locus L l) := by
        rw [(equation_iff_sq_eq_eval l _ _).mp hT''.1]; simp [residue_matrix_condition_6.f]
      have hxP : residue_matrix_condition_6.definable_exists_of_reindexing (S + residue_matrix_condition_6.V.eval_eq_zero_of_aeval_eq_zero_of_indep l L (.some x y h_loc_13634)) = ((residue_matrix_condition_6.MarkedLabel l).toAffine⁄L).addX ε⁻¹
          (algebraMap characteristic_locus L x)
          (((residue_matrix_condition_6.MarkedLabel l).toAffine⁄L).slope ε⁻¹ (algebraMap characteristic_locus L x) η (algebraMap characteristic_locus L y)) := by
        rw [log_height_add_le_of_finrank_le]; rfl
      have h_loc_22316 : residue_matrix_condition_6.V.derivation_expansion_with_integral_remainder (S + residue_matrix_condition_6.V.eval_eq_zero_of_aeval_eq_zero_of_indep l L (.some x y h_loc_13634)) = ((residue_matrix_condition_6.MarkedLabel l).toAffine⁄L).addY ε⁻¹
          (algebraMap characteristic_locus L x) η
          (((residue_matrix_condition_6.MarkedLabel l).toAffine⁄L).slope ε⁻¹ (algebraMap characteristic_locus L x) η (algebraMap characteristic_locus L y)) := by
        rw [log_height_add_le_of_finrank_le]; rfl
      set tripotent_period_estimate := ((residue_matrix_condition_6.MarkedLabel l).toAffine⁄L).addX ε⁻¹ (algebraMap characteristic_locus L x)
          (((residue_matrix_condition_6.MarkedLabel l).toAffine⁄L).slope ε⁻¹ (algebraMap characteristic_locus L x) η (algebraMap characteristic_locus L y)) with h_arg_11569
      set yp := ((residue_matrix_condition_6.MarkedLabel l).toAffine⁄L).addY ε⁻¹ (algebraMap characteristic_locus L x) η
          (((residue_matrix_condition_6.MarkedLabel l).toAffine⁄L).slope ε⁻¹ (algebraMap characteristic_locus L x) η (algebraMap characteristic_locus L y)) with h_arg_14140
      have h_loc_19951 := h_loc_5578
      have hxp := h_loc_6460
      have h_loc_18716 := valuation_translation_estimate w hw l hε hε0 (valuation_scalar_le_one w hw x) (valuation_scalar_le_one w hw y) hη has_deriv_at_linear_mul_difference hxp
      have h_le_8139 : w tripotent_period_estimate ≤ 1 := by
        have : tripotent_period_estimate = algebraMap characteristic_locus L x + (tripotent_period_estimate - algebraMap characteristic_locus L x) := by ring
        rw [this]
        exact le_trans (Valuation.map_add w _ _) (max_le (valuation_scalar_le_one w hw x) h_loc_18716.le)
      have h_ne_zero_903 : (residue_matrix_condition_6.polynomial_ideal_point_set_condition l C).eval₂ (algebraMap characteristic_locus L) tripotent_period_estimate ≠ 0 := by
        rw [eval_kernel_polynomial, Finset.prod_ne_zero_iff]
        intro T' hT' h0
        obtain ⟨h_arg_4691, hlo_132⟩ := (mem_automorphic_subspace_iff l C).mp hT'
        cases T' with
        | zero => exact hlo_132 rfl
        | some x' y' h' =>
          obtain ⟨h'', h_arg_2532⟩ := base_change_affine_point_some l L h'
          have hx' : tripotent_period_estimate = algebraMap characteristic_locus L x' := sub_eq_zero.mp h0
          have exists_linear_derivation_matrix := (Point.X_eq_iff (h₁ := nonsingular_add hS hT'' (fun h => eva_108 h.1)) (h₂ := h'')).mp hx'
          rw [← log_height_add_le_of_finrank_le, ← h_arg_2532] at exists_linear_derivation_matrix
          rcases exists_linear_derivation_matrix with h1 | h1
          · apply hSC (Point.some x' y' h' - Point.some x y h_loc_13634) (C.sub_mem h_arg_4691 h_lt_1099)
            rw [map_sub, ← h1]; abel
          · apply hSC (-(Point.some x' y' h') - Point.some x y h_loc_13634) (C.sub_mem (C.neg_mem h_arg_4691) h_lt_1099)
            rw [map_sub, map_neg, ← h1]; abel
      obtain ⟨hv1, polynomial_span_condition_holds⟩ := h_arg_1043 characteristic_locus l hlo_200 level_ne_one C L S hSC _ h_lt_1099
      have hxS : residue_matrix_condition_6.definable_exists_of_reindexing S = ε⁻¹ := rfl
      have hyS : residue_matrix_condition_6.V.derivation_expansion_with_integral_remainder S = η := rfl
      rw [hxP, hxS] at hv1
      rw [hxP, h_loc_22316, hxS, hyS] at polynomial_span_condition_holds
      have hf2 : (residue_matrix_condition_6.f l).eval₂ (algebraMap characteristic_locus L) tripotent_period_estimate *
          (RatFunc.eval (algebraMap characteristic_locus L) tripotent_period_estimate (residue_matrix_condition_6.rat_func_transform (residue_matrix_condition_6.V.complex_vector_action l C))) ^ 2 =
          (residue_matrix_condition_6.f l).eval₂ (algebraMap characteristic_locus L) ε⁻¹ *
          (RatFunc.eval (algebraMap characteristic_locus L) ε⁻¹ (residue_matrix_condition_6.rat_func_transform (residue_matrix_condition_6.V.complex_vector_action l C))) ^ 2 := by
        rw [← h_loc_19951, h_mem_1235, ← hη, ← mul_pow, ← mul_pow, polynomial_span_condition_holds]
      have h_loc_11643 : RatFunc.eval (algebraMap characteristic_locus L) tripotent_period_estimate (ThetaAdditionLaw l C) =
          RatFunc.eval (algebraMap characteristic_locus L) ε⁻¹ (ThetaAdditionLaw l C) := by
        rw [eval_rat_func_transform l C _ _ h_ne_zero_903, eval_rat_func_transform l C _ _ h_ne_zero_305, hv1, hf2]
      have h_ne_zero_1028 : (ThetaAdditionLaw l C).denom.eval₂ (algebraMap characteristic_locus L) tripotent_period_estimate ≠ 0 := by
        intro h
        have := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ h_loc_4192 h
        rw [eval₂_pow, eval₂_pow] at this
        exact h_ne_zero_903 (pow_eq_zero_iff (by norm_num) |>.mp (pow_eq_zero_iff (by norm_num) |>.mp this))
      have h_loc_6667 : (ThetaAdditionLaw l C).num.eval₂ (algebraMap characteristic_locus L) tripotent_period_estimate =
          RatFunc.eval (algebraMap characteristic_locus L) tripotent_period_estimate (ThetaAdditionLaw l C) * (ThetaAdditionLaw l C).denom.eval₂ (algebraMap characteristic_locus L) tripotent_period_estimate := by
        unfold RatFunc.eval; rw [div_mul_cancel₀ _ h_ne_zero_1028]
      have h_lt_62 : w ((ThetaAdditionLaw l C).num.eval₂ (algebraMap characteristic_locus L) tripotent_period_estimate) < 1 := by
        rw [h_loc_6667, map_mul, h_loc_11643, mul_comm]
        exact mul_lt_one' (exists_uniform_lattice_bound_1 w hw _ h_le_8139) hR
      have hdiff := abs_val_form_le w hw (ThetaAdditionLaw l C).num h_le_8139 (valuation_scalar_le_one w hw x) h_loc_18716
      have hwc : w ((ThetaAdditionLaw l C).num.eval₂ (algebraMap characteristic_locus L) (algebraMap characteristic_locus L x)) < 1 := by
        have e : (ThetaAdditionLaw l C).num.eval₂ (algebraMap characteristic_locus L) (algebraMap characteristic_locus L x) =
            (ThetaAdditionLaw l C).num.eval₂ (algebraMap characteristic_locus L) tripotent_period_estimate -
              ((ThetaAdditionLaw l C).num.eval₂ (algebraMap characteristic_locus L) tripotent_period_estimate -
                (ThetaAdditionLaw l C).num.eval₂ (algebraMap characteristic_locus L) (algebraMap characteristic_locus L x)) := by ring
        rw [e]; exact lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt h_lt_62 hdiff)
      rw [eval₂_at_apply] at hwc
      by_contra h_ne_zero_207
      rw [hw _ h_ne_zero_207] at hwc
      exact lt_irrefl _ hwc
  have hB0 : (ThetaAdditionLaw l C).denom = 1 := by
    by_contra eva_108
    have h_monic_17 := RatFunc.monic_denom (ThetaAdditionLaw l C)
    have h_loc_6260 : ¬ IsUnit (ThetaAdditionLaw l C).denom := fun hu => eva_108 (h_monic_17.isUnit_iff.mp hu)
    obtain ⟨q, h_mem_1918, h_loc_3709⟩ := WfDvdMonoid.exists_irreducible_factor h_loc_6260 (RatFunc.denom_ne_zero _)
    have h_mem_880 : q ∣ ∏ T ∈ automorphic_subspace l C, (X - Polynomial.C (residue_matrix_condition_6.definable_exists_of_reindexing T)) := by
      have h1 := h_loc_3709.trans h_loc_4192
      rw [← pow_mul] at h1
      have h2 := h_mem_1918.prime.dvd_of_dvd_pow h1
      rwa [weierstrass_projection_factorization] at h2
    obtain ⟨T, hT, h_loc_17165⟩ := (h_mem_1918.prime.dvd_finsetProd_iff _).mp h_mem_880
    have h_loc_20502 := h_mem_1918.associated_of_dvd (irreducible_X_sub_C _) h_loc_17165
    have exists_log_height_bound_of_monic : (X - Polynomial.C (residue_matrix_condition_6.definable_exists_of_reindexing T)) ∣ (ThetaAdditionLaw l C).denom := h_loc_20502.symm.dvd.trans h_loc_3709
    rw [dvd_iff_isRoot] at exists_log_height_bound_of_monic
    obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom (ThetaAdditionLaw l C)
    have h3 := congrArg (Polynomial.eval (residue_matrix_condition_6.definable_exists_of_reindexing T)) huv
    have h_loc_23666 : ((ThetaAdditionLaw l C).denom).eval (residue_matrix_condition_6.definable_exists_of_reindexing T) = 0 := exists_log_height_bound_of_monic
    rw [eval_add, eval_mul, eval_mul, hroots T hT, h_loc_23666, eval_one] at h3
    simp at h3
  have h_le_8075 : ThetaAdditionLaw l C = algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (ThetaAdditionLaw l C).num := by
    conv_lhs => rw [← RatFunc.num_div_denom (ThetaAdditionLaw l C)]
    rw [hB0, map_one, div_one]
  rw [h_le_8075] at hR ⊢
  rw [RatFunc.eval_algebraMap] at hR
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hR
  by_contra eva_108
  have := finrank_span_aeval_le w hw hε hε0 (ThetaAdditionLaw l C).num (fun h => eva_108 (by rw [h, map_zero]))
  exact absurd hR (not_lt.mpr this)

end Main

end

end residue_matrix_condition_6.V.WeierstrassFunctions

namespace residue_matrix_condition_6.V

open Polynomial residue_matrix_condition_6.V.WeierstrassFunctions

theorem weierstrass_field_condition_holds_3 : residue_matrix_condition_6.V.weierstrass_field_condition_3 := by
  intro characteristic_locus _ _ _ l hlo_200 level_ne_one C _
  exact sub_eq_zero.mp (theta_addition_law_eq_zero residue_matrix_condition_6.V.weierstrass_rat_func_identity l hlo_200 level_ne_one C)

theorem modular_rat_func_identity : residue_matrix_condition_6.V.arithmetic_weierstrass_hypothesis := by
  intro characteristic_locus _ _ _ l hlo_200 level_ne_one C _
  have hcard : 0 < residue_matrix_condition_6.valuation_pow_degree_le_of_total_degree_le l C := Nat.card_pos
  have hn : (residue_matrix_condition_6.valuation_pow_degree_le_of_total_degree_le l C : characteristic_locus) ≠ 0 := Nat.cast_ne_zero.mpr hcard.ne'
  have hnR : (residue_matrix_condition_6.valuation_pow_degree_le_of_total_degree_le l C : RatFunc characteristic_locus) ≠ 0 := Nat.cast_ne_zero.mpr hcard.ne'
  have h_loc_13632 := weierstrass_field_condition_holds_3 characteristic_locus l hlo_200 level_ne_one C
  obtain ⟨N, hN⟩ := action_mul_square_eq l C
  have h_loc_1940 : residue_matrix_condition_6.polynomial_ideal_point_set_condition l C ^ 2 ≠ 0 := pow_ne_zero _ (ideal_point_ne_zero l C)
  generalize residue_matrix_condition_6.polynomial_ideal_point_set_condition l C ^ 2 = E at hN h_loc_1940
  have h_ne_zero_1026 : algebraMap characteristic_locus[X] (RatFunc characteristic_locus) E ≠ 0 := RatFunc.algebraMap_ne_zero h_loc_1940
  have hX : residue_matrix_condition_6.V.complex_vector_action l C = algebraMap characteristic_locus[X] (RatFunc characteristic_locus) N / algebraMap characteristic_locus[X] (RatFunc characteristic_locus) E := by
    rw [eq_div_iff h_ne_zero_1026]; exact hN
  have hCE : Polynomial.C (residue_matrix_condition_6.valuation_pow_degree_le_of_total_degree_le l C : characteristic_locus) * E ≠ 0 := mul_ne_zero (C_ne_zero.mpr hn) h_loc_1940
  have h_loc_10002 : residue_matrix_condition_6.V.weighted_pair_height l C = algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (N + Polynomial.C (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l / 3) * E) /
      algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (Polynomial.C (residue_matrix_condition_6.valuation_pow_degree_le_of_total_degree_le l C : characteristic_locus) * E) := by
    rw [residue_matrix_condition_6.V.weighted_pair_height, hX]
    simp only [map_add, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C, map_natCast]
    field_simp
  have hd : residue_matrix_condition_6.rat_func_transform (residue_matrix_condition_6.V.weighted_pair_height l C) = residue_matrix_condition_6.rat_func_transform (residue_matrix_condition_6.V.complex_vector_action l C) / (residue_matrix_condition_6.valuation_pow_degree_le_of_total_degree_le l C : RatFunc characteristic_locus) := by
    rw [h_loc_10002, rational_function_quotient_rule _ _ hCE, hX, rational_function_quotient_rule _ _ h_loc_1940]
    simp only [derivative_add, derivative_mul, derivative_C, derivative_natCast, zero_mul, zero_add,
      mul_zero, add_zero, map_add, map_mul, map_sub, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C,
      map_natCast, map_zero]
    field_simp
    ring
  have hgh : aeval (residue_matrix_condition_6.V.weighted_pair_height l C) (residue_matrix_condition_6.weierstrass_polynomial l C) = aeval (residue_matrix_condition_6.V.complex_vector_action l C) (residue_matrix_condition_6.g l C) /
      (residue_matrix_condition_6.valuation_pow_degree_le_of_total_degree_le l C : RatFunc characteristic_locus) ^ 3 := by
    have coefficient_linear_map_3 : (algebraMap characteristic_locus (RatFunc characteristic_locus) (residue_matrix_condition_6.valuation_pow_degree_le_of_total_degree_le l C : characteristic_locus)) * residue_matrix_condition_6.V.weighted_pair_height l C -
        algebraMap characteristic_locus (RatFunc characteristic_locus) (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l / 3) = residue_matrix_condition_6.V.complex_vector_action l C := by
      rw [residue_matrix_condition_6.V.weighted_pair_height, map_natCast]; field_simp; ring
    rw [residue_matrix_condition_6.weierstrass_polynomial, aeval_mul, aeval_comp, aeval_C]
    simp only [map_sub, map_mul, aeval_C, aeval_X]
    rw [coefficient_linear_map_3]
    simp only [one_div, map_inv₀, map_pow, map_natCast]
    field_simp
  rw [hd, hgh, div_pow, mul_div_assoc', ← h_loc_13632]
  field_simp

end residue_matrix_condition_6.V

module

public import P.ParameterIdentities_M29847

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial MetricCone

namespace FormalSeriesNodes

def rational_parameter_series (t : ℚ) (i : ℕ) : PowerSeries ℚ :=
  PowerSeries.C (t⁻¹ ^ i) * PowerSeries.rescale (-t⁻¹) (PowerSeries.mk 1 ^ i)

theorem shifted_power_mul_inverse_eq_one {t : ℚ} (ht : t ≠ 0) (i : ℕ) :
    (PowerSeries.C t + PowerSeries.X) ^ i * rational_parameter_series t i = 1 := by
  have h1 : PowerSeries.C t + PowerSeries.X =
      PowerSeries.C t * PowerSeries.rescale (-t⁻¹) (1 - PowerSeries.X) := by
    rw [map_sub, map_one, PowerSeries.rescale_X, mul_sub, mul_one, ← mul_assoc, ← map_mul,
      mul_neg, mul_inv_cancel₀ ht, map_neg, map_one]
    ring
  rw [h1, rational_parameter_series, _root_.mul_pow, ← map_pow, ← map_pow]
  calc _ = PowerSeries.C (t ^ i * t⁻¹ ^ i) *
        PowerSeries.rescale (-t⁻¹) ((1 - PowerSeries.X) ^ i * PowerSeries.mk 1 ^ i) := by
        rw [map_mul, map_mul]; ring
    _ = 1 := by
        rw [← _root_.mul_pow, ← _root_.mul_pow, mul_inv_cancel₀ ht, mul_comm (1 - PowerSeries.X),
          PowerSeries.mk_one_mul_one_sub_eq_one]
        simp

theorem coeff_inverse_shifted_power (t : ℚ) {i : ℕ} (hi : 1 ≤ i) (o : ℕ) :
    PowerSeries.coeff o (rational_parameter_series t i) =
      (-1) ^ o * ((i + o - 1).choose o : ℚ) * t ^ (-((i + o : ℕ) : ℤ)) := by
  obtain ⟨d, rfl⟩ : ∃ d, i = d + 1 := ⟨i - 1, by omega⟩
  rw [rational_parameter_series, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_mk,
    show d + 1 + o - 1 = d + o by omega, Nat.choose_symm_add, _root_.zpow_neg, _root_.zpow_natCast, ← _root_.inv_pow,
    pow_add, _root_.neg_pow]
  ring

def polynomial_of_finsupp {e : ℕ} (f : Fin e → ℚ) : ℚ[X] := ∑ i : Fin e, C (f i) * Polynomial.X ^ (i : ℕ)

theorem nat_degree_polynomial_of_finsupp_lt {e : ℕ} (he : 1 ≤ e) (f : Fin e → ℚ) : (polynomial_of_finsupp f).natDegree < e := by
  by_cases h : polynomial_of_finsupp f = 0
  · rw [h, natDegree_zero]; omega
  · exact (natDegree_lt_iff_degree_lt h).2 (degree_sum_fin_lt f)

theorem polynomial_mul_vec_eq_coeff (q : ℚ[X]) {e e' : ℕ} (f : Fin e → ℚ) (r : Fin e') :
    (rectangular_polynomial_matrix q e e').mulVec f r = (q * polynomial_of_finsupp f).coeff r := by
  simp only [Matrix.mulVec, dotProduct, rectangular_polynomial_matrix, polynomial_of_finsupp, Finset.mul_sum, finset_sum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, coeff_C_mul, mul_comm]

theorem homogeneous_mul_vec_eq_eval {x y : ℚ} (hy : y ≠ 0) {e : ℕ} (f : Fin e → ℚ) :
    (binary_monomial_row (x, y) e).mulVec f () = y ^ (e - 1) * (polynomial_of_finsupp f).eval (x / y) := by
  simp only [Matrix.mulVec, dotProduct, binary_monomial_row, polynomial_of_finsupp, eval_finset_sum, eval_mul, eval_C,
    eval_pow, eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : y ^ (e - 1) = y ^ (e - 1 - i) * y ^ (i : ℕ) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hi, div_pow]
  field_simp

section Node

variable {A : DenseRationalPlaceSystem} {k : ℕ} (F : IntegralNodeData A k)

def node_polynomial (v : Fin k) : ℚ[X] := ∏ w ∈ Finset.univ.erase v, (Polynomial.X - C (F.node w : ℚ))

def auxiliary_rational_polynomial : ℚ[X] := ∏ w, (Polynomial.X - C (F.node w : ℚ))

theorem node_polynomial_factor (v : Fin k) : auxiliary_rational_polynomial F = (Polynomial.X - C (F.node v : ℚ)) * node_polynomial F v :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ v)).symm

def gram_form_eq_quadratic_of_sum (a : ℕ) (commuting_span_involution_bound : Fin (2 * F.local_pair_relation) × Fin k → ℚ) : ℚ[X] :=
  ∑ transform_germ_unique : Fin (2 * F.local_pair_relation) × Fin k, C ((a : ℚ) ^ (-((2 * F.local_pair_relation - transform_germ_unique.1 : ℕ) : ℤ)) * commuting_span_involution_bound transform_germ_unique) *
    ((Polynomial.X - C (F.node transform_germ_unique.2 : ℚ)) ^ (transform_germ_unique.1 : ℕ) * node_polynomial F transform_germ_unique.2 ^ (2 * F.local_pair_relation))

theorem mul_vec_eq_gram_coeff (a : ℕ) (commuting_span_involution_bound : Fin (2 * F.local_pair_relation) × Fin k → ℚ) (r : Fin (k * (2 * F.local_pair_relation))) :
    (cast_int_matrix ℚ F.lie_coordinate_transform * F.ideal_tuple_condition a).mulVec commuting_span_involution_bound r = (gram_form_eq_quadratic_of_sum F a commuting_span_involution_bound).coeff r := by
  have is_unit_of_matrix_base_change : ∀ transform_germ_unique : Fin (2 * F.local_pair_relation) × Fin k,
      (((Polynomial.X - C (F.node transform_germ_unique.2)) ^ (transform_germ_unique.1 : ℕ) * F.indexed_int_polynomial transform_germ_unique.2 ^ (2 * F.local_pair_relation) : ℤ[X]).map (Int.castRingHom ℚ)) =
        (Polynomial.X - C (F.node transform_germ_unique.2 : ℚ)) ^ (transform_germ_unique.1 : ℕ) * node_polynomial F transform_germ_unique.2 ^ (2 * F.local_pair_relation) := by
    intro transform_germ_unique
    simp [IntegralNodeData.indexed_int_polynomial, node_polynomial, Polynomial.map_prod]
  rw [← Matrix.mulVec_mulVec]
  have hd : (F.ideal_tuple_condition a).mulVec commuting_span_involution_bound = fun transform_germ_unique => (a : ℚ) ^ (-((2 * F.local_pair_relation - transform_germ_unique.1 : ℕ) : ℤ)) * commuting_span_involution_bound transform_germ_unique := by
    funext transform_germ_unique
    simp [IntegralNodeData.ideal_tuple_condition, Matrix.mulVec_diagonal]
  rw [hd]
  simp only [Matrix.mulVec, dotProduct, gram_form_eq_quadratic_of_sum, finset_sum_coeff, coeff_C_mul]
  refine Finset.sum_congr rfl fun transform_germ_unique _ => ?_
  rw [← is_unit_of_matrix_base_change transform_germ_unique, coeff_map]
  simp only [cast_int_matrix, Matrix.map_apply, IntegralNodeData.lie_coordinate_transform, Matrix.of_apply, eq_intCast]
  ring

theorem nat_degree_form_lt (a : ℕ) (commuting_span_involution_bound : Fin (2 * F.local_pair_relation) × Fin k → ℚ) :
    (gram_form_eq_quadratic_of_sum F a commuting_span_involution_bound).natDegree < k * (2 * F.local_pair_relation) := by
  have hpi : ∀ v, (node_polynomial F v).natDegree ≤ k - 1 := by
    intro v
    refine (natDegree_prod_le _ _).trans ?_
    rw [Finset.sum_congr rfl fun w _ => natDegree_X_sub_C (F.node w : ℚ), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
  have hR := F.one_le_pair_relation
  have hk := F.two_le
  have hle : (gram_form_eq_quadratic_of_sum F a commuting_span_involution_bound).natDegree ≤ (2 * F.local_pair_relation - 1) + 2 * F.local_pair_relation * (k - 1) := by
    refine natDegree_sum_le_of_forall_le _ _ fun transform_germ_unique _ => ?_
    refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (add_le_add ?_ ?_))
    · refine natDegree_pow_le.trans ?_
      rw [natDegree_X_sub_C, mul_one]
      omega
    · exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hpi transform_germ_unique.2))
  have h2 : k * (2 * F.local_pair_relation) = 2 * F.local_pair_relation * (k - 1) + 2 * F.local_pair_relation := by
    obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  rw [h2]
  generalize 2 * F.local_pair_relation * (k - 1) = M at hle ⊢
  omega

def rational_coordinate (a : ℕ) (w : Fin k) : ℚ := F.node w + (a : ℚ)⁻¹

theorem coordinate_polynomial_factorization {a : ℕ} (ha : (a : ℚ) ≠ 0) (c : Fin k) (m : ℕ) :
    F.ParameterIdentities a c m = C (a : ℚ) * (Polynomial.X - C (rational_coordinate F a (F.analytic_independence_of_injective_derivative c m))) := by
  rw [IntegralNodeData.ParameterIdentities, rational_coordinate, mul_sub, ← C_mul, mul_add, mul_inv_cancel₀ ha]

theorem eval_parameter_identity {a : ℕ} (ha : (a : ℚ) ≠ 0) (c : Fin k) (m : ℕ) (w : Fin k) :
    (F.ParameterIdentities a c m).eval (rational_coordinate F a w) = a * ((F.node w : ℚ) - F.node (F.analytic_independence_of_injective_derivative c m)) := by
  rw [IntegralNodeData.ParameterIdentities, rational_coordinate]
  simp only [eval_sub, eval_mul, eval_C, eval_X]
  rw [mul_add, mul_inv_cancel₀ ha]
  ring

theorem nat_degree_parameter_prod {a : ℕ} (ha : (a : ℚ) ≠ 0) (c : Fin k) (n : ℕ) :
    (∏ m ∈ Finset.range n, F.ParameterIdentities a c m).natDegree = n := by
  rw [natDegree_prod _ _ (fun m _ => ?_)]
  · have h1 : ∀ m ∈ Finset.range n, (F.ParameterIdentities a c m).natDegree = 1 := fun m _ => by
      rw [coordinate_polynomial_factorization F ha, natDegree_C_mul ha, natDegree_X_sub_C]
    rw [Finset.sum_congr rfl h1]
    simp
  · rw [coordinate_polynomial_factorization F ha]
    exact mul_ne_zero (C_ne_zero.2 ha) (X_sub_C_ne_zero _)

theorem prod_parameter_identities_ne_zero {a : ℕ} (ha : (a : ℚ) ≠ 0) (c : Fin k) (n : ℕ) :
    (∏ m ∈ Finset.range n, F.ParameterIdentities a c m) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun m _ => by
    rw [coordinate_polynomial_factorization F ha]
    exact mul_ne_zero (C_ne_zero.2 ha) (X_sub_C_ne_zero _)

theorem rational_coordinate_sub_node {a : ℕ} (ha : (a : ℚ) ≠ 0) (w v : Fin k) :
    rational_coordinate F a w - F.node v = (F.u a w v : ℚ) / a := by
  simp only [rational_coordinate, IntegralNodeData.u]
  push_cast
  field_simp
  ring

theorem polynomial_eval_eq_prod_div {a : ℕ} (ha : (a : ℚ) ≠ 0) (w : Fin k) :
    (auxiliary_rational_polynomial F).eval (rational_coordinate F a w) = ∏ v, (F.u a w v : ℚ) / a := by
  rw [auxiliary_rational_polynomial, eval_prod]
  exact Finset.prod_congr rfl fun v _ => by rw [eval_sub, eval_X, eval_C, rational_coordinate_sub_node F ha]

theorem polynomial_eval_rational_ne_zero {a : ℕ} (ha : (a : ℚ) ≠ 0) {w : Fin k} (hu : ∀ v, F.u a w v ≠ 0) :
    (auxiliary_rational_polynomial F).eval (rational_coordinate F a w) ≠ 0 := by
  rw [polynomial_eval_eq_prod_div F ha]
  exact Finset.prod_ne_zero_iff.2 fun v _ => div_ne_zero (Int.cast_ne_zero.2 (hu v)) ha

def shift (s : ℚ) : ℚ[X] →+* PowerSeries ℚ :=
  Polynomial.coeToPowerSeries.ringHom.comp (taylorAlgHom s).toRingHom

theorem twisted_shift_apply (s : ℚ) (p : ℚ[X]) : shift s p = ((taylor s p : ℚ[X]) : PowerSeries ℚ) := rfl

theorem shift_rational_constant (s r : ℚ) : shift s (C r) = PowerSeries.C r := by
  rw [twisted_shift_apply, taylor_C, Polynomial.coe_C]

theorem shift_sub_const (s r : ℚ) :
    shift s (Polynomial.X - C r) = PowerSeries.C (s - r) + PowerSeries.X := by
  rw [map_sub, shift_rational_constant, twisted_shift_apply, taylor_X, Polynomial.coe_add, Polynomial.coe_X,
    Polynomial.coe_C, map_sub]
  ring

theorem constant_coeff_translate_1 (s : ℚ) (p : ℚ[X]) :
    PowerSeries.constantCoeff (shift s p) = p.eval s := by
  rw [twisted_shift_apply, Polynomial.constantCoeff_coe, taylor_coeff_zero]

def matrix_row_evaluation (a : ℕ) (w : Fin k) (o : ℕ) (commuting_span_involution_bound : Fin (2 * F.local_pair_relation) × Fin k → ℚ) : ℚ :=
  ∑ transform_germ_unique : Fin (2 * F.local_pair_relation) × Fin k, (-1 : ℚ) ^ o * ((2 * F.local_pair_relation - transform_germ_unique.1 + o - 1).choose o : ℚ) *
    (F.u a w transform_germ_unique.2 : ℚ) ^ (-((2 * F.local_pair_relation - transform_germ_unique.1 + o : ℕ) : ℤ)) * commuting_span_involution_bound transform_germ_unique

theorem residue_mul_vec_eq_row_eval (a : ℕ) (c : Fin k) (commuting_span_involution_bound : Fin (2 * F.local_pair_relation) × Fin k → ℚ)
    (n : Fin (k * (2 * F.local_pair_relation))) : (F.residue_basis_lifts_of_injective_matrix a c).mulVec commuting_span_involution_bound n = matrix_row_evaluation F a (F.analytic_independence_of_injective_derivative c n) (n / k) commuting_span_involution_bound := by
  simp only [Matrix.mulVec, dotProduct, IntegralNodeData.residue_basis_lifts_of_injective_matrix, Matrix.of_apply, matrix_row_evaluation]

def specializes_to_endomorphism_polynomial (a : ℕ) (w : Fin k) (commuting_span_involution_bound : Fin (2 * F.local_pair_relation) × Fin k → ℚ) : PowerSeries ℚ :=
  ∑ transform_germ_unique : Fin (2 * F.local_pair_relation) × Fin k, PowerSeries.C ((a : ℚ) ^ (-((2 * F.local_pair_relation - transform_germ_unique.1 : ℕ) : ℤ)) * commuting_span_involution_bound transform_germ_unique) *
    rational_parameter_series ((F.u a w transform_germ_unique.2 : ℚ) / a) (2 * F.local_pair_relation - transform_germ_unique.1)

theorem matrix_row_evaluation_scale {a : ℕ} (ha : (a : ℚ) ≠ 0) (w : Fin k) (commuting_span_involution_bound : Fin (2 * F.local_pair_relation) × Fin k → ℚ)
    (o : ℕ) : PowerSeries.coeff o (specializes_to_endomorphism_polynomial F a w commuting_span_involution_bound) = (a : ℚ) ^ o * matrix_row_evaluation F a w o commuting_span_involution_bound := by
  rw [specializes_to_endomorphism_polynomial, map_sum, matrix_row_evaluation, Finset.mul_sum]
  refine Finset.sum_congr rfl fun transform_germ_unique _ => ?_
  have hi : 1 ≤ 2 * F.local_pair_relation - transform_germ_unique.1 := by omega
  have ten_101 : (a : ℚ) ^ (-((2 * F.local_pair_relation - transform_germ_unique.1 : ℕ) : ℤ)) * (a : ℚ) ^ (((2 * F.local_pair_relation - transform_germ_unique.1 + o : ℕ) : ℤ)) =
      (a : ℚ) ^ o := by
    rw [← _root_.zpow_add₀ ha, ← _root_.zpow_natCast]
    congr 1
    push_cast
    ring
  rw [PowerSeries.coeff_C_mul, coeff_inverse_shifted_power _ hi, div_eq_mul_inv, _root_.mul_zpow, _root_.inv_zpow', neg_neg, ← ten_101]
  ring

theorem pow_mul_cancel_inverse (c T P I : PowerSeries ℚ) {j i R : ℕ} (hR : R = j + i) (h : T ^ i * I = 1) :
    c * (T ^ j * P ^ R) = (T * P) ^ R * (c * I) := by
  subst hR
  linear_combination (-(c * (T ^ j * P ^ (j + i)))) * h

theorem endomorphism_polynomial_identity {a : ℕ} (ha : (a : ℚ) ≠ 0) {w : Fin k} (hu : ∀ v, F.u a w v ≠ 0)
    (commuting_span_involution_bound : Fin (2 * F.local_pair_relation) × Fin k → ℚ) :
    shift (rational_coordinate F a w) (gram_form_eq_quadratic_of_sum F a commuting_span_involution_bound) = shift (rational_coordinate F a w) (auxiliary_rational_polynomial F ^ (2 * F.local_pair_relation)) * specializes_to_endomorphism_polynomial F a w commuting_span_involution_bound := by
  rw [gram_form_eq_quadratic_of_sum, map_sum, specializes_to_endomorphism_polynomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun transform_germ_unique _ => ?_
  have ht : (F.u a w transform_germ_unique.2 : ℚ) / a ≠ 0 := div_ne_zero (Int.cast_ne_zero.2 (hu transform_germ_unique.2)) ha
  have key := shifted_power_mul_inverse_eq_one ht (2 * F.local_pair_relation - transform_germ_unique.1)
  rw [node_polynomial_factor F transform_germ_unique.2]
  simp only [map_mul, map_pow, shift_sub_const, shift_rational_constant, rational_coordinate_sub_node F ha]
  exact pow_mul_cancel_inverse _ _ _ _ (by omega) key

end Node

end FormalSeriesNodes

end ExtendedRiemannHypothesis_1.AdicLiftingConditions

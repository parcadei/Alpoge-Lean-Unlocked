module

public import P.SpecializesToEndomorphismPolynomial_M34927

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial MetricCone

namespace FormalSeriesNodes

section Node

variable {A : DenseRationalPlaceSystem} {k : ℕ} (F : IntegralNodeData A k)

theorem coeff_vanish_of_pow_dvd {a : ℕ} (ha : (a : ℚ) ≠ 0) {w : Fin k} (hu : ∀ v, F.u a w v ≠ 0)
    (commuting_span_involution_bound : Fin (2 * F.local_pair_relation) × Fin k → ℚ) {o : ℕ} {B : ℚ[X]}
    (hB : gram_form_eq_quadratic_of_sum F a commuting_span_involution_bound = (Polynomial.X - C (rational_coordinate F a w)) ^ o * B) :
    (∀ o' < o, PowerSeries.coeff o' (specializes_to_endomorphism_polynomial F a w commuting_span_involution_bound) = 0) ∧
      PowerSeries.coeff o (specializes_to_endomorphism_polynomial F a w commuting_span_involution_bound) =
        B.eval (rational_coordinate F a w) / (auxiliary_rational_polynomial F).eval (rational_coordinate F a w) ^ (2 * F.local_pair_relation) := by
  have eva_108 := polynomial_eval_rational_ne_zero F ha hu
  have h_ne_zero_368 : PowerSeries.constantCoeff (shift (rational_coordinate F a w) (auxiliary_rational_polynomial F ^ (2 * F.local_pair_relation))) =
      (auxiliary_rational_polynomial F).eval (rational_coordinate F a w) ^ (2 * F.local_pair_relation) := by
    rw [constant_coeff_translate_1, eval_pow]
  have h_loc_16678 : IsUnit (shift (rational_coordinate F a w) (auxiliary_rational_polynomial F ^ (2 * F.local_pair_relation))) :=
    PowerSeries.isUnit_iff_constantCoeff.2 (by rw [h_ne_zero_368]; exact (pow_ne_zero _ eva_108).isUnit)
  have local_valuation_transfer_of_variable_family : shift (rational_coordinate F a w) (auxiliary_rational_polynomial F ^ (2 * F.local_pair_relation)) * specializes_to_endomorphism_polynomial F a w commuting_span_involution_bound =
      PowerSeries.X ^ o * shift (rational_coordinate F a w) B := by
    rw [← endomorphism_polynomial_identity F ha hu, hB, map_mul, map_pow, shift_sub_const, sub_self, map_zero, zero_add]
  obtain ⟨G, hG⟩ : PowerSeries.X ^ o ∣ specializes_to_endomorphism_polynomial F a w commuting_span_involution_bound := h_loc_16678.dvd_mul_left.1 ⟨_, local_valuation_transfer_of_variable_family⟩
  have h2 : shift (rational_coordinate F a w) (auxiliary_rational_polynomial F ^ (2 * F.local_pair_relation)) * G = shift (rational_coordinate F a w) B := by
    rw [hG, mul_left_comm] at local_valuation_transfer_of_variable_family
    exact mul_left_cancel₀ (pow_ne_zero _ PowerSeries.X_ne_zero) local_valuation_transfer_of_variable_family
  refine ⟨fun o' ho' => ?_, ?_⟩
  · rw [hG, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  · rw [hG, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, eq_div_iff (pow_ne_zero _ eva_108)]
    have h3 := congrArg PowerSeries.constantCoeff h2
    rw [map_mul, h_ne_zero_368, constant_coeff_translate_1] at h3
    rw [← h3, mul_comm]

theorem card_equal_indices (c : Fin k) (n : ℕ) :
    ((Finset.range n).filter (fun m => F.analytic_independence_of_injective_derivative c m = F.analytic_independence_of_injective_derivative c n)).card = n / k := by
  have hk : 0 < k := by have := F.two_le; omega
  have h : ∀ m, F.analytic_independence_of_injective_derivative c m = F.analytic_independence_of_injective_derivative c n ↔ m ≡ n [MOD k] := by
    intro m
    simp only [IntegralNodeData.analytic_independence_of_injective_derivative, Fin.ext_iff]
    exact ⟨fun h => Nat.ModEq.add_right_cancel' _ h, fun h => Nat.ModEq.add_right _ h⟩
  rw [Finset.filter_congr (fun m _ => h m), ← Nat.count_eq_card_filter_range,
    Nat.count_modEq_card (b := n) hk n]
  simp

theorem row_eval_of_product_dvd {a : ℕ} (ha : (a : ℚ) ≠ 0) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    (commuting_span_involution_bound : Fin (2 * F.local_pair_relation) × Fin k → ℚ) (n : ℕ) (q : ℚ[X])
    (hP : gram_form_eq_quadratic_of_sum F a commuting_span_involution_bound = (∏ m ∈ Finset.range n, F.ParameterIdentities a c m) * q) :
    matrix_row_evaluation F a (F.analytic_independence_of_injective_derivative c n) (n / k) commuting_span_involution_bound =
      (∏ m ∈ (Finset.range n).filter (fun m => F.analytic_independence_of_injective_derivative c m ≠ F.analytic_independence_of_injective_derivative c n),
          (F.ParameterIdentities a c m).eval (rational_coordinate F a (F.analytic_independence_of_injective_derivative c n))) /
        (auxiliary_rational_polynomial F).eval (rational_coordinate F a (F.analytic_independence_of_injective_derivative c n)) ^ (2 * F.local_pair_relation) * q.eval (rational_coordinate F a (F.analytic_independence_of_injective_derivative c n)) := by
  have heq : ∏ m ∈ (Finset.range n).filter (fun m => F.analytic_independence_of_injective_derivative c m = F.analytic_independence_of_injective_derivative c n), F.ParameterIdentities a c m =
      (C (a : ℚ) * (Polynomial.X - C (rational_coordinate F a (F.analytic_independence_of_injective_derivative c n)))) ^ (n / k) := by
    rw [← card_equal_indices F c n, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun m hm => by rw [coordinate_polynomial_factorization F ha, (Finset.mem_filter.1 hm).2]
  have hB : gram_form_eq_quadratic_of_sum F a commuting_span_involution_bound = (Polynomial.X - C (rational_coordinate F a (F.analytic_independence_of_injective_derivative c n))) ^ (n / k) *
      (C ((a : ℚ) ^ (n / k)) * (∏ m ∈ (Finset.range n).filter (fun m => F.analytic_independence_of_injective_derivative c m ≠ F.analytic_independence_of_injective_derivative c n),
        F.ParameterIdentities a c m) * q) := by
    rw [hP, ← Finset.prod_filter_mul_prod_filter_not (Finset.range n)
      (fun m => F.analytic_independence_of_injective_derivative c m = F.analytic_independence_of_injective_derivative c n), heq, _root_.mul_pow, C_pow]
    ring
  have h1 := (coeff_vanish_of_pow_dvd F ha (hu _) commuting_span_involution_bound hB).2
  rw [matrix_row_evaluation_scale F ha] at h1
  apply mul_left_cancel₀ (pow_ne_zero (n / k) ha)
  rw [h1]
  simp only [eval_mul, eval_C, eval_prod]
  ring

theorem polynomial_of_coeff_eq_self {q : ℚ[X]} {e : ℕ} (hq : q.natDegree < e) :
    polynomial_of_finsupp (fun i : Fin e => q.coeff i) = q := by
  rw [polynomial_of_finsupp, Fin.sum_univ_eq_sum_range (fun i => C (q.coeff i) * Polynomial.X ^ i)]
  conv_rhs => rw [q.as_sum_range' e hq]
  simp [C_mul_X_pow_eq_monomial]

end Node

end FormalSeriesNodes

namespace IntegralNodeData

open FormalSeriesNodes

variable {A : DenseRationalPlaceSystem} {k : ℕ} (F : IntegralNodeData A k)

theorem exists_rational_node_multiplier {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    (n : Fin (k * (2 * F.local_pair_relation))) : ∃ lam : ℚ,
      |lam| = (a : ℚ) ^ (2 * (n : ℕ) + 1 - ((n : ℕ) / k)) *
          (∏ m ∈ (Finset.range n).filter (fun m => F.analytic_independence_of_injective_derivative c m ≠ F.analytic_independence_of_injective_derivative c n),
            |((F.node (F.analytic_independence_of_injective_derivative c n) - F.node (F.analytic_independence_of_injective_derivative c m) : ℤ) : ℚ)|) *
          ∏ v, |((F.u a (F.analytic_independence_of_injective_derivative c n) v : ℤ) : ℚ)| ^ (-((2 * F.local_pair_relation : ℕ) : ℤ)) ∧
      ∀ (f : Fin (k * (2 * F.local_pair_relation) - n) → ℚ) (commuting_span_involution_bound : Fin (2 * F.local_pair_relation) × Fin k → ℚ),
        (cast_int_matrix ℚ F.lie_coordinate_transform * F.ideal_tuple_condition a).mulVec commuting_span_involution_bound =
            (rectangular_polynomial_matrix (∏ m ∈ Finset.range n, F.ParameterIdentities a c m) (k * (2 * F.local_pair_relation) - n) (k * (2 * F.local_pair_relation))).mulVec f →
          (∀ m : Fin (k * (2 * F.local_pair_relation)), (m : ℕ) < n → (F.residue_basis_lifts_of_injective_matrix a c).mulVec commuting_span_involution_bound m = 0) ∧
            (F.residue_basis_lifts_of_injective_matrix a c).mulVec commuting_span_involution_bound n = lam * (binary_monomial_row (F.polynomial_node_pair a (F.analytic_independence_of_injective_derivative c n)) (k * (2 * F.local_pair_relation) - n)).mulVec f () := by
  have ha' : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine ⟨(a : ℚ) ^ (2 * (n : ℕ) + 1 - ((n : ℕ) / k)) *
      (∏ m ∈ (Finset.range n).filter (fun m => F.analytic_independence_of_injective_derivative c m ≠ F.analytic_independence_of_injective_derivative c n),
        ((F.node (F.analytic_independence_of_injective_derivative c n) - F.node (F.analytic_independence_of_injective_derivative c m) : ℤ) : ℚ)) *
      ∏ v, ((F.u a (F.analytic_independence_of_injective_derivative c n) v : ℤ) : ℚ) ^ (-((2 * F.local_pair_relation : ℕ) : ℤ)), ?_, ?_⟩
  · rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast, Finset.abs_prod, Finset.abs_prod]
    simp only [abs_zpow]
  intro f commuting_span_involution_bound hf
  have hP : gram_form_eq_quadratic_of_sum F a commuting_span_involution_bound = (∏ m ∈ Finset.range n, F.ParameterIdentities a c m) * polynomial_of_finsupp f := by
    refine Polynomial.ext fun r => ?_
    by_cases hr : r < k * (2 * F.local_pair_relation)
    · have := congrFun hf ⟨r, hr⟩
      rwa [mul_vec_eq_gram_coeff, polynomial_mul_vec_eq_coeff] at this
    · have h1 := nat_degree_form_lt F a commuting_span_involution_bound
      have h2 := nat_degree_polynomial_of_finsupp_lt (by omega : 1 ≤ k * (2 * F.local_pair_relation) - n) f
      have h3 := nat_degree_parameter_prod F ha' c n
      rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt]
      exact natDegree_mul_le.trans_lt (by omega)
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [residue_mul_vec_eq_row_eval]
    have h_mem_1416 : gram_form_eq_quadratic_of_sum F a commuting_span_involution_bound = (∏ i ∈ Finset.range (m : ℕ), F.ParameterIdentities a c i) *
        (F.ParameterIdentities a c (m : ℕ) * ((∏ i ∈ Finset.Ico ((m : ℕ) + 1) n, F.ParameterIdentities a c i) * polynomial_of_finsupp f)) := by
      rw [hP, ← Finset.prod_range_mul_prod_Ico _ hm.le, Finset.prod_eq_prod_Ico_succ_bot hm]
      ring
    rw [row_eval_of_product_dvd F ha' hu c commuting_span_involution_bound (m : ℕ) _ h_mem_1416]
    simp [eval_parameter_identity F ha']
  · rw [residue_mul_vec_eq_row_eval, row_eval_of_product_dvd F ha' hu c commuting_span_involution_bound n _ hP]
    have exists_ad_nilpotent_eigenvector_of_row_pairings : F.polynomial_node_pair a (F.analytic_independence_of_injective_derivative c n) =
        ((((a : ℤ) * F.node (F.analytic_independence_of_injective_derivative c n) + 1 : ℤ) : ℚ), (((a : ℤ) : ℤ) : ℚ)) := rfl
    have hs : ((((a : ℤ) * F.node (F.analytic_independence_of_injective_derivative c n) + 1 : ℤ) : ℚ)) / (((a : ℤ) : ℤ) : ℚ) =
        rational_coordinate F a (F.analytic_independence_of_injective_derivative c n) := by
      simp only [rational_coordinate]
      push_cast
      field_simp
    rw [exists_ad_nilpotent_eigenvector_of_row_pairings, homogeneous_mul_vec_eq_eval (by push_cast; exact ha'), hs, polynomial_eval_eq_prod_div F ha']
    have hU : ∏ v, ((F.u a (F.analytic_independence_of_injective_derivative c n) v : ℤ) : ℚ) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun v _ => Int.cast_ne_zero.2 (hu _ v)
    have hcard : ((Finset.range n).filter (fun m => F.analytic_independence_of_injective_derivative c m ≠ F.analytic_independence_of_injective_derivative c n)).card = n - n / k := by
      have := Finset.card_filter_add_card_filter_not (s := Finset.range (n : ℕ))
        (fun m => F.analytic_independence_of_injective_derivative c m = F.analytic_independence_of_injective_derivative c n)
      simp only [← ne_eq] at this
      rw [card_equal_indices, Finset.card_range] at this
      omega
    have h_loc_3778 : ∏ m ∈ (Finset.range n).filter (fun m => F.analytic_independence_of_injective_derivative c m ≠ F.analytic_independence_of_injective_derivative c n),
        (F.ParameterIdentities a c m).eval (rational_coordinate F a (F.analytic_independence_of_injective_derivative c n)) = (a : ℚ) ^ (n - n / k) *
          ∏ m ∈ (Finset.range n).filter (fun m => F.analytic_independence_of_injective_derivative c m ≠ F.analytic_independence_of_injective_derivative c n),
            ((F.node (F.analytic_independence_of_injective_derivative c n) - F.node (F.analytic_independence_of_injective_derivative c m) : ℤ) : ℚ) := by
      rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun m _ => by rw [eval_parameter_identity F ha']; push_cast; ring
    have height_ratio_le : ∏ v, ((F.u a (F.analytic_independence_of_injective_derivative c n) v : ℤ) : ℚ) / (a : ℚ) =
        (∏ v, ((F.u a (F.analytic_independence_of_injective_derivative c n) v : ℤ) : ℚ)) / (a : ℚ) ^ k := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hn : (n : ℕ) < k * (2 * F.local_pair_relation) := n.isLt
    have h_loc_2816 : (n : ℕ) / k ≤ n := Nat.div_le_self _ _
    have ten_101 : (a : ℚ) ^ (2 * (n : ℕ) + 1 - (n : ℕ) / k) =
        (a : ℚ) ^ ((n : ℕ) - (n : ℕ) / k) * ((a : ℚ) ^ k) ^ (2 * F.local_pair_relation) /
          (a : ℚ) ^ (k * (2 * F.local_pair_relation) - n - 1) := by
      rw [eq_div_iff (pow_ne_zero _ ha'), ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega
    rw [h_loc_3778, height_ratio_le, Finset.prod_zpow, ten_101, _root_.zpow_neg, _root_.zpow_natCast, Int.cast_natCast, div_pow]
    field_simp

theorem initial_rows_kernel_condition {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) {n : ℕ}
    (hn : n ≤ k * (2 * F.local_pair_relation)) (commuting_span_involution_bound : Fin (2 * F.local_pair_relation) × Fin k → ℚ)
    (h : ∀ m : Fin (k * (2 * F.local_pair_relation)), (m : ℕ) < n → (F.residue_basis_lifts_of_injective_matrix a c).mulVec commuting_span_involution_bound m = 0) :
    ∃ f : Fin (k * (2 * F.local_pair_relation) - n) → ℚ, (cast_int_matrix ℚ F.lie_coordinate_transform * F.ideal_tuple_condition a).mulVec commuting_span_involution_bound =
      (rectangular_polynomial_matrix (∏ m ∈ Finset.range n, F.ParameterIdentities a c m) (k * (2 * F.local_pair_relation) - n) (k * (2 * F.local_pair_relation))).mulVec f := by
  have ha' : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have key : ∀ n' ≤ n, ∃ q : ℚ[X], gram_form_eq_quadratic_of_sum F a commuting_span_involution_bound = (∏ m ∈ Finset.range n', F.ParameterIdentities a c m) * q := by
    intro n' hn'
    induction n' with
    | zero => exact ⟨gram_form_eq_quadratic_of_sum F a commuting_span_involution_bound, by simp⟩
    | succ n' ih =>
      obtain ⟨q, hq⟩ := ih (by omega)
      have h0 := h ⟨n', by omega⟩ (by simp only; omega)
      rw [residue_mul_vec_eq_row_eval, row_eval_of_product_dvd F ha' hu c commuting_span_involution_bound n' q hq] at h0
      have hμ : ∏ m ∈ (Finset.range n').filter (fun m => F.analytic_independence_of_injective_derivative c m ≠ F.analytic_independence_of_injective_derivative c n'),
          (F.ParameterIdentities a c m).eval (rational_coordinate F a (F.analytic_independence_of_injective_derivative c n')) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun m hm => by
          rw [eval_parameter_identity F ha']
          exact mul_ne_zero ha' (sub_ne_zero.2 (by exact_mod_cast F.inj.ne (Finset.mem_filter.1 hm).2.symm))
      have tan_101 : q.IsRoot (rational_coordinate F a (F.analytic_independence_of_injective_derivative c n')) := by
        rcases mul_eq_zero.1 h0 with h1 | h1
        · exact absurd h1 (div_ne_zero hμ (pow_ne_zero _ (polynomial_eval_rational_ne_zero F ha' (hu _))))
        · exact h1
      have height_ratio_le := mul_divByMonic_eq_iff_isRoot.2 tan_101
      refine ⟨C (a : ℚ)⁻¹ * (q /ₘ (Polynomial.X - C (rational_coordinate F a (F.analytic_independence_of_injective_derivative c n')))), ?_⟩
      rw [Finset.prod_range_succ, hq, coordinate_polynomial_factorization F ha']
      conv_lhs => rw [← height_ratio_le]
      rw [show ∀ L d : ℚ[X], L * ((Polynomial.X - C (rational_coordinate F a (F.analytic_independence_of_injective_derivative c n'))) * d) =
          L * (C (a : ℚ) * (Polynomial.X - C (rational_coordinate F a (F.analytic_independence_of_injective_derivative c n')))) * (C (a : ℚ)⁻¹ * d) from fun L d => by
        rw [show L * (C (a : ℚ) * (Polynomial.X - C (rational_coordinate F a (F.analytic_independence_of_injective_derivative c n')))) * (C (a : ℚ)⁻¹ * d) =
          L * ((Polynomial.X - C (rational_coordinate F a (F.analytic_independence_of_injective_derivative c n'))) * d) * C ((a : ℚ) * (a : ℚ)⁻¹) by rw [C_mul]; ring,
          mul_inv_cancel₀ ha', C_1, mul_one]]
  obtain ⟨q, hq⟩ := key n le_rfl
  by_cases tan_101 : q = 0
  · refine ⟨0, funext fun r => ?_⟩
    rw [mul_vec_eq_gram_coeff, hq, tan_101, mul_zero, coeff_zero, Matrix.mulVec_zero, Pi.zero_apply]
  · have exists_weighted_homogeneous_monic_relation : q.natDegree < k * (2 * F.local_pair_relation) - n := by
      have h1 := nat_degree_form_lt F a commuting_span_involution_bound
      rw [hq, natDegree_mul (prod_parameter_identities_ne_zero F ha' c n) tan_101, nat_degree_parameter_prod F ha' c n] at h1
      omega
    refine ⟨fun i => q.coeff i, funext fun r => ?_⟩
    rw [mul_vec_eq_gram_coeff, polynomial_mul_vec_eq_coeff, polynomial_of_coeff_eq_self exists_weighted_homogeneous_monic_relation, hq]

end IntegralNodeData

end ExtendedRiemannHypothesis_1.AdicLiftingConditions

import P.NormKroneckerEqMul_M89961
import P.DerivationTripleMul_M82132
import P.IsWeightedHomogeneousPderiv_M86456
import P.WeightedHomogeneousPow_M68125
import P.WeightedComponentHomogeneousMul_M31227

noncomputable section
namespace w_arith.IntegralPoints_1
open MvPolynomial D

namespace weighted_homogeneous_block_relations
variable {K : Type} [Field K]

theorem weighted_degree_partial_derivative {p : ℕ} (hp : 1 ≤ p) (ω : Fin 3 → ℕ) {u : block_matrix_data K} {n : ℤ}
    (hu : u.IsWeightedHomogeneous (fun v => (norm_kronecker_eq_mul ω p v : ℤ)) n) :
    (block_derivation p K u).IsWeightedHomogeneous (fun v => (norm_kronecker_eq_mul ω p v : ℤ)) (n - ω 1) := by
  have e0 : ((norm_kronecker_eq_mul ω p ((1 : Fin 3), (0 : Fin 2)) : ℕ) : ℤ) = ω 1 := by simp [norm_kronecker_eq_mul]
  have e1 : ((norm_kronecker_eq_mul ω p ((1 : Fin 3), (1 : Fin 2)) : ℕ) : ℤ) = p * ω 1 := by simp [norm_kronecker_eq_mul]
  have h0 := is_weighted_homogeneous_pderiv hu ((1 : Fin 3), (0 : Fin 2))
  have h1 := is_weighted_homogeneous_pderiv hu ((1 : Fin 3), (1 : Fin 2))
  have hX := MvPolynomial.isWeightedHomogeneous_X K (fun v => (norm_kronecker_eq_mul ω p v : ℤ)) ((1 : Fin 3), (0 : Fin 2))
  have h2 := (hX.pow (p - 1)).mul h1
  rw [e0] at h0 h2
  rw [e1] at h2
  rw [block_derivation_eq_pderiv_sub]
  refine weighted_homogeneous_sub h0 ?_
  convert h2 using 1
  rw [nsmul_eq_mul, Nat.cast_sub hp]
  ring

theorem weighted_derivative_sequence_homogeneous {p : ℕ} (hp : 1 ≤ p) (ω : Fin 3 → ℕ) {g u : block_matrix_data K} {eg e : ℤ}
    (hg : g.IsWeightedHomogeneous (fun v => (norm_kronecker_eq_mul ω p v : ℤ)) eg)
    (hu : u.IsWeightedHomogeneous (fun v => (norm_kronecker_eq_mul ω p v : ℤ)) e) (j : ℕ) :
    (weighted_derivative_sequence (block_derivation p K) g u (j + 1)).IsWeightedHomogeneous (fun v => (norm_kronecker_eq_mul ω p v : ℤ))
      (e + (j : ℤ) * eg - ((j : ℤ) + 1) * (ω 1 : ℤ)) := by
  induction j with
  | zero =>
    have h := weighted_degree_partial_derivative (K := K) hp ω hu
    show (block_derivation p K u).IsWeightedHomogeneous _ _
    convert h using 1
    push_cast
    ring
  | succ j ih =>
    have hng := weighted_degree_partial_derivative hp ω hg
    have h1 := hg.mul (weighted_degree_partial_derivative hp ω ih)
    have h2 := (MvPolynomial.isWeightedHomogeneous_C (fun v => (norm_kronecker_eq_mul ω p v : ℤ)) ((2 * j + 1 : ℕ) : K)).mul (hng.mul ih)
    rw [map_natCast] at h2
    show (g * block_derivation p K (weighted_derivative_sequence (block_derivation p K) g u (j + 1)) -
      ((2 * j + 1 : ℕ) : block_matrix_data K) * (block_derivation p K g * weighted_derivative_sequence (block_derivation p K) g u (j + 1))).IsWeightedHomogeneous _ _
    refine weighted_homogeneous_sub ?_ ?_
    · convert h1 using 1
      push_cast
      ring
    · convert h2 using 1
      push_cast
      ring

theorem weighted_derivative_weight_relation {p : ℕ} (hp : 1 ≤ p) (ω : Fin 3 → ℕ) {g wei_121 u : block_matrix_data K} {eg e : ℤ}
    (hg : g.IsWeightedHomogeneous (fun v => (norm_kronecker_eq_mul ω p v : ℤ)) eg)
    (hw : wei_121.IsWeightedHomogeneous (fun v => (norm_kronecker_eq_mul ω p v : ℤ)) (eg + ω 1))
    (hu : u.IsWeightedHomogeneous (fun v => (norm_kronecker_eq_mul ω p v : ℤ)) e) :
    (proj p (block_derivation p K) g wei_121 u).IsWeightedHomogeneous (fun v => (norm_kronecker_eq_mul ω p v : ℤ)) (e + 2 * p * eg) := by
  unfold proj
  refine MvPolynomial.IsWeightedHomogeneous.add ?_ ?_
  · convert (hg.pow (2 * p)).mul hu using 1
    rw [nsmul_eq_mul]
    push_cast
    ring
  · refine weighted_homogeneous_sum_2 _ _ fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have h := ((((weighted_homogeneous_neg_coordinate hw).pow (k + 1)).mul
      (MvPolynomial.isWeightedHomogeneous_C (fun v => (norm_kronecker_eq_mul ω p v : ℤ)) (((k + 1).factorial : K)⁻¹))).mul
      (hg.pow (2 * p + 1 - 2 * (k + 1)))).mul (weighted_derivative_sequence_homogeneous hp ω hg hu k)
    rw [MvPolynomial.algebraMap_eq]
    convert h using 1
    rw [nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub (by omega : 2 * (k + 1) ≤ 2 * p + 1)]
    push_cast
    ring

end weighted_homogeneous_block_relations

theorem polynomial_specialization_holds_1 : weighted_homogeneous_block_relations := by
  intro p _ K _ _ ω eg D κ δ T e wei_121 tez_100 Q BoundedTranscendenceData hω hg hw1 h_loc_18451 hw0 h_arg_9909 hQ hΔ hmem hle
  obtain ⟨coefficient_linear_map_3, log_height_add_le_of_finrank_le, hdiff, h_loc_13933⟩ := derivation_combination p K (block_matrix_data K) (block_derivation p K) (block_derivation p K wei_121) wei_121 tez_100 hg rfl hw1
  have hX : ∀ k : ℕ, block_derivation p K (X ((2 : Fin 3), (0 : Fin 2)) ^ k) = 0 := fun k => by
    rw [Derivation.leibniz_pow, block_derivation_variable_eq_zero p K 2 (by decide), smul_zero, smul_zero]
  have h_loc_2631 : (proj p (block_derivation p K) (block_derivation p K wei_121) wei_121 (Q ^ T)).IsWeightedHomogeneous (norm_kronecker_eq_mul ω p) (T * D + 2 * p * eg) := by
    have h_lt_599 := (weighted_homogeneous_int_cast_iff (norm_kronecker_eq_mul ω p) _ _).2 h_loc_18451
    have h_loc_3938 := (weighted_homogeneous_int_cast_iff (norm_kronecker_eq_mul ω p) _ _).2 hw0
    rw [Nat.cast_add] at h_loc_3938
    have h_loc_17510 := (weighted_homogeneous_int_cast_iff (norm_kronecker_eq_mul ω p) _ _).2 (weighted_homogeneous_pow hQ T)
    have h := weighted_homogeneous_block_relations.weighted_derivative_weight_relation (Fact.out : p.Prime).one_lt.le ω h_lt_599 h_loc_3938 h_loc_17510
    refine (weighted_homogeneous_int_cast_iff (norm_kronecker_eq_mul ω p) _ _).1 ?_
    convert h using 1
    push_cast
    ring
  have exi_115 : ∀ ξ : Fin 3 × Fin 2 → K, eval ξ wei_121 = 0 →
      eval ξ (proj p (block_derivation p K) (block_derivation p K wei_121) wei_121 (Q ^ T)) =
        eval ξ (block_derivation p K wei_121) ^ (2 * p) * eval ξ Q ^ T := by
    intro ξ hξ
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (hdiff (Q ^ T))
    have h := congrArg (eval ξ) hr
    rw [map_mul, hξ, mul_zero, map_sub, map_mul, map_pow, map_pow] at h
    exact sub_eq_zero.1 h.symm
  obtain ⟨α, z, hz, h_loc_8258⟩ := Ideal.mem_span_insert.1 hmem
  have h_loc_13681 : (BoundedTranscendenceData ^ p * Q) ^ T -
      (α * X ((2 : Fin 3), (0 : Fin 2)) ^ (D + κ)) ^ T ∈ Ideal.span {wei_121, tez_100} := by
    rw [← Ideal.Quotient.eq, h_loc_8258]
    simp only [map_pow, map_add, (Ideal.Quotient.eq_zero_iff_mem).2 hz, add_zero]
  obtain ⟨E, E', h_loc_17983⟩ := Ideal.mem_span_pair.1 h_loc_13681
  have hc : block_derivation p K (BoundedTranscendenceData ^ (p * T)) = 0 := by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, Nat.cast_mul, CharP.cast_eq_zero (block_matrix_data K) p, zero_mul, zero_mul]
  have hlo_102 : BoundedTranscendenceData ^ (p * T) * proj p (block_derivation p K) (block_derivation p K wei_121) wei_121 (Q ^ T) =
      X ((2 : Fin 3), (0 : Fin 2)) ^ ((D + κ) * T) * proj p (block_derivation p K) (block_derivation p K wei_121) wei_121 (α ^ T) +
        (proj p (block_derivation p K) (block_derivation p K wei_121) wei_121 (wei_121 * E) + proj p (block_derivation p K) (block_derivation p K wei_121) wei_121 (tez_100 * E')) := by
    rw [← coefficient_linear_map_3 _ _ hc]
    have e' : BoundedTranscendenceData ^ (p * T) * Q ^ T =
        X ((2 : Fin 3), (0 : Fin 2)) ^ ((D + κ) * T) * α ^ T + (wei_121 * E + tez_100 * E') := by
      rw [pow_mul, ← mul_pow, pow_mul]
      linear_combination -h_loc_17983
    rw [e', log_height_add_le_of_finrank_le, log_height_add_le_of_finrank_le, coefficient_linear_map_3 _ _ (hX _)]
  rw [mul_comm] at hle
  have h_loc_17787 : BoundedTranscendenceData ^ (p * T) * proj p (block_derivation p K) (block_derivation p K wei_121) wei_121 (Q ^ T) ∈
      Ideal.span (Set.range ![X ((2 : Fin 3), (0 : Fin 2)) ^ e, wei_121 ^ p, tez_100]) := by
    have hsub : Ideal.span {wei_121 ^ p, tez_100} ≤
        Ideal.span (Set.range ![X ((2 : Fin 3), (0 : Fin 2)) ^ e, wei_121 ^ p, tez_100]) := by
      refine Ideal.span_le.2 ?_
      rintro x (rfl | rfl)
      · exact Ideal.subset_span ⟨1, rfl⟩
      · exact Ideal.subset_span ⟨2, rfl⟩
    rw [hlo_102]
    refine Ideal.add_mem _ ?_ (Ideal.add_mem _ (hsub (h_loc_13933 E).1) (hsub (h_loc_13933 E').2))
    rw [← Nat.add_sub_cancel' hle, pow_add, mul_assoc]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨0, rfl⟩)
  have h_mem_1227 : ∀ i, (![X ((2 : Fin 3), (0 : Fin 2)) ^ e, wei_121 ^ p, tez_100] i).IsWeightedHomogeneous (norm_kronecker_eq_mul ω p)
      (![e, p * (eg + ω 1), p * (eg + ω 1)] i) := by
    intro i
    fin_cases i
    · have h := weighted_homogeneous_pow (isWeightedHomogeneous_X K (norm_kronecker_eq_mul ω p) ((2 : Fin 3), (0 : Fin 2)))
        e
      simpa [norm_kronecker_eq_mul, hω] using h
    · exact weighted_homogeneous_pow hw0 p
    · exact h_arg_9909
  have hPe := (weighted_homogeneous_pow hΔ (p * T)).mul h_loc_2631
  obtain ⟨c, hc, h_loc_8932⟩ := proof_of_polynomial_elimination_condition K (norm_kronecker_eq_mul ω p) _ _ _ _ h_mem_1227 hPe h_loc_17787
  refine ⟨proj p (block_derivation p K) (block_derivation p K wei_121) wei_121 (Q ^ T), c 0, c 1, c 2, h_loc_2631, exi_115, ?_, (h_loc_8932 0).1, (h_loc_8932 1).1,
    (h_loc_8932 2).1⟩
  rw [hc, Fin.sum_univ_three]
  rfl

end w_arith.IntegralPoints_1

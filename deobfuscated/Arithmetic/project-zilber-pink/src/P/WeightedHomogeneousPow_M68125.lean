import P.ScalarTowerPolynomialComparison_M47438

noncomputable section
namespace w_arith.D
open MvPolynomial

section Rename
variable {K : Type} [CommRing K] {σ τ : Type}

theorem deriv_rename_eq_zero (D : Derivation K (MvPolynomial τ K) (MvPolynomial τ K)) (f : σ → τ)
    (h : ∀ i, D (X (f i)) = 0) (φ : MvPolynomial σ K) : D (rename f φ) = 0 := by
  induction φ using MvPolynomial.induction_on
  · rename_i c
    rw [rename_C]
    exact MvPolynomial.derivation_C D c
  · rename_i hφ hψ
    rw [map_add, map_add, hφ, hψ, add_zero]
  · rename_i φ i hφ
    rw [map_mul, rename_X, Derivation.leibniz, hφ, h, smul_zero, smul_zero, add_zero]

theorem weight_map_domain_of_compatible (w : σ → ℕ) (w' : τ → ℕ) (f : σ → τ) (hw : ∀ i, w' (f i) = w i) (d : σ →₀ ℕ) :
    Finsupp.weight w' (d.mapDomain f) = Finsupp.weight w d := by
  refine Finsupp.induction_linear d ?_ ?_ ?_
  · simp
  · intro d e hd he
    rw [Finsupp.mapDomain_add, map_add, map_add, hd, he]
  · intro i k
    rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single, hw]

theorem x_loc_4.weighted_homogeneous_rename_2 {w : σ → ℕ} {w' : τ → ℕ} (f : σ → τ) (hw : ∀ i, w' (f i) = w i)
    {φ : MvPolynomial σ K} {m : ℕ} (hφ : φ.IsWeightedHomogeneous w m) :
    (rename f φ).IsWeightedHomogeneous w' m := by
  classical
  rw [φ.as_sum, map_sum, ← mem_weightedHomogeneousSubmodule]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [rename_monomial, mem_weightedHomogeneousSubmodule]
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [weight_map_domain_of_compatible w w' f hw, hφ (mem_support_iff.1 hd)]

end Rename

section block_matrix_data
variable (p : ℕ) (K : Type) [Field K]

theorem block_derivation_variable_eq_zero (j : Fin 3) (hj : j ≠ 1) : block_derivation p K (X (j, 0)) = 0 := by
  classical
  simp [block_derivation, pderiv_X, hj]

theorem block_deriv_rename_eq_zero (Δ : MvPolynomial (Fin 2) K) :
    block_derivation p K (block_matrix_eval K (rename ![(0 : Fin 3), 2] Δ)) = 0 := by
  have : block_matrix_eval K (rename ![(0 : Fin 3), 2] Δ) = rename (fun i => ((![(0 : Fin 3), 2] i), (0 : Fin 2))) Δ := by
    simp only [block_matrix_eval, rename_rename]
    rfl
  rw [this]
  refine deriv_rename_eq_zero _ _ (fun i => ?_) Δ
  fin_cases i
  · exact block_derivation_variable_eq_zero p K 0 (by decide)
  · exact block_derivation_variable_eq_zero p K 2 (by decide)

theorem block_deriv_pow_eq_zero (k : ℕ) : block_derivation p K (X ((0 : Fin 3), (0 : Fin 2)) ^ k) = 0 := by
  rw [Derivation.leibniz_pow, block_derivation_variable_eq_zero p K 0 (by decide), smul_zero, smul_zero]

theorem block_eval_weighted_homogeneous (a : ℕ) {Δ : MvPolynomial (Fin 2) K} {δ : ℕ} (hΔ : Δ.IsHomogeneous δ) :
    (block_matrix_eval K (rename ![(0 : Fin 3), 2] Δ)).IsWeightedHomogeneous (exponent_table a p) δ := by
  have : block_matrix_eval K (rename ![(0 : Fin 3), 2] Δ) = rename (fun i => ((![(0 : Fin 3), 2] i), (0 : Fin 2))) Δ := by
    simp only [block_matrix_eval, rename_rename]
    rfl
  rw [this]
  refine x_loc_4.weighted_homogeneous_rename_2 _ (fun i => ?_) hΔ
  fin_cases i <;> simp [exponent_table, analytic_tensor_entry]

end block_matrix_data

section Arithmetic

theorem parameter_le_shift_bound (p N : ℕ) (hN : 1 ≤ N) : p ≤ 4 * N * shifted_commutator_sandwich_eq_zero p N := by
  unfold shifted_commutator_sandwich_eq_zero
  have hpos : 0 < 4 * N := by omega
  have h1 := Nat.div_add_mod (p + 4 * N - 1) (4 * N)
  have h2 := Nat.mod_lt (p + 4 * N - 1) hpos
  generalize 4 * N * ((p + 4 * N - 1) / (4 * N)) = s at h1 ⊢
  generalize (p + 4 * N - 1) % (4 * N) = r at h1 h2
  omega

theorem transform_cross_ratio_bound (p a N : ℕ) (ha : 1 ≤ a) (hN : 1 ≤ N) :
    p * (degree_sum_le_cubic_bound a N + 1) ≤ (canonical_transform p a N + shifted_commutator_sandwich_eq_zero p N) * cross_ratios_in_subfield a N := by
  have hk := parameter_le_shift_bound p N hN
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  generalize shifted_commutator_sandwich_eq_zero p (M + 1) = k at hk ⊢
  simp only [degree_sum_le_cubic_bound, canonical_transform, cross_ratios_in_subfield, Nat.add_sub_cancel]
  have h2 : p * (2 * a * M + 1) ≤ k * (8 * a * (M + 1) ^ 2) := by
    calc p * (2 * a * M + 1) ≤ p * (2 * a * (M + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ (4 * (M + 1) * k) * (2 * a * (M + 1)) := Nat.mul_le_mul_right _ hk
      _ = k * (8 * a * (M + 1) ^ 2) := by ring
  nlinarith [h2]

theorem transform_degree_identity (p a N : ℕ) (hN : 1 ≤ N) :
    cross_ratios_in_subfield a N * canonical_transform p a N + 2 * p * (a * (N - 1)) = p * degree_sum_le_cubic_bound a N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  simp only [degree_sum_le_cubic_bound, canonical_transform, Nat.add_sub_cancel]
  ring

end Arithmetic

theorem weighted_homogeneous_int_cast_iff {R σ : Type} [CommRing R] (w : σ → ℕ) (φ : MvPolynomial σ R) (n : ℕ) :
    φ.IsWeightedHomogeneous (fun i => (w i : ℤ)) (n : ℤ) ↔ φ.IsWeightedHomogeneous w n := by
  have hw : ∀ d : σ →₀ ℕ, Finsupp.weight (fun i => (w i : ℤ)) d = (Finsupp.weight w d : ℤ) := by
    intro d
    simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
  constructor
  · intro h d hd
    exact_mod_cast (hw d).symm.trans (h hd)
  · intro h d hd
    rw [hw, h hd]

theorem weighted_homogeneous_pow {R σ : Type} [CommRing R] {w : σ → ℕ} {φ : MvPolynomial σ R} {m : ℕ}
    (hφ : φ.IsWeightedHomogeneous w m) (n : ℕ) : (φ ^ n).IsWeightedHomogeneous w (n * m) := by
  simpa [smul_eq_mul] using hφ.pow n

theorem block_polynomial_estimate : polynomial_degree_condition_31 := by
  intro p _ K _ _ a N δ wei_121 tez_100 Q Δ hlo_156 h_arg_12410 h_loc_5274 ha hN hg hw1 h_loc_18451 hw0 h_arg_9909 hQ hΔ hmem
  obtain ⟨coefficient_linear_map_3, log_height_add_le_of_finrank_le, hdiff, h_loc_13933⟩ := hlo_156 p K (block_matrix_data K) (block_derivation p K) (block_derivation p K wei_121) wei_121 tez_100 hg rfl hw1
  have h_loc_2631 : (proj p (block_derivation p K) (block_derivation p K wei_121) wei_121 (Q ^ cross_ratios_in_subfield a N)).IsWeightedHomogeneous (exponent_table a p) (p * degree_sum_le_cubic_bound a N) := by
    have h_loc_12455 : wei_121.IsWeightedHomogeneous (exponent_table a p) (a * (N - 1) + a) := by
      have e : a * (N - 1) + a = a * N := by
        obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
        rw [Nat.add_sub_cancel]
        ring
      rw [e]
      exact hw0
    have h_lt_599 := (weighted_homogeneous_int_cast_iff (exponent_table a p) _ _).2 h_loc_18451
    have h_loc_3938 := (weighted_homogeneous_int_cast_iff (exponent_table a p) _ _).2 h_loc_12455
    rw [Nat.cast_add] at h_loc_3938
    have h_loc_17510 := (weighted_homogeneous_int_cast_iff (exponent_table a p) _ _).2 (weighted_homogeneous_pow hQ (cross_ratios_in_subfield a N))
    have h := h_arg_12410 p K a _ _ _ wei_121 _ h_lt_599 h_loc_3938 h_loc_17510
    have e : ((cross_ratios_in_subfield a N * canonical_transform p a N : ℕ) : ℤ) + 2 * p * ((a * (N - 1) : ℕ) : ℤ) = ((p * degree_sum_le_cubic_bound a N : ℕ) : ℤ) := by
      rw [← transform_degree_identity p a N hN]
      push_cast
      ring
    rw [e] at h
    exact (weighted_homogeneous_int_cast_iff (exponent_table a p) _ _).1 h
  have exi_115 : ∀ ξ : Fin 3 × Fin 2 → K, eval ξ wei_121 = 0 →
      eval ξ (proj p (block_derivation p K) (block_derivation p K wei_121) wei_121 (Q ^ cross_ratios_in_subfield a N)) =
        eval ξ (block_derivation p K wei_121) ^ (2 * p) * eval ξ Q ^ cross_ratios_in_subfield a N := by
    intro ξ hξ
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (hdiff (Q ^ cross_ratios_in_subfield a N))
    have h := congrArg (eval ξ) hr
    rw [map_mul, hξ, mul_zero, map_sub, map_mul, map_pow, map_pow] at h
    exact sub_eq_zero.1 h.symm
  obtain ⟨α, z, hz, h_loc_8258⟩ := Ideal.mem_span_insert.1 hmem
  have h_loc_13681 : (block_matrix_eval K (rename ![(0 : Fin 3), 2] Δ) ^ p * Q) ^ cross_ratios_in_subfield a N -
      (α * X ((0 : Fin 3), (0 : Fin 2)) ^ (canonical_transform p a N + shifted_commutator_sandwich_eq_zero p N)) ^ cross_ratios_in_subfield a N ∈ Ideal.span {wei_121, tez_100} := by
    rw [← Ideal.Quotient.eq, h_loc_8258]
    simp only [map_pow, map_add, (Ideal.Quotient.eq_zero_iff_mem).2 hz, add_zero]
  obtain ⟨E, E', h_loc_17983⟩ := Ideal.mem_span_pair.1 h_loc_13681
  have hc : block_derivation p K (block_matrix_eval K (rename ![(0 : Fin 3), 2] Δ) ^ (p * cross_ratios_in_subfield a N)) = 0 := by
    rw [Derivation.leibniz_pow, block_deriv_rename_eq_zero, smul_zero, smul_zero]
  have hlo_102 : block_matrix_eval K (rename ![(0 : Fin 3), 2] Δ) ^ (p * cross_ratios_in_subfield a N) * proj p (block_derivation p K) (block_derivation p K wei_121) wei_121 (Q ^ cross_ratios_in_subfield a N) =
      X ((0 : Fin 3), (0 : Fin 2)) ^ ((canonical_transform p a N + shifted_commutator_sandwich_eq_zero p N) * cross_ratios_in_subfield a N) * proj p (block_derivation p K) (block_derivation p K wei_121) wei_121 (α ^ cross_ratios_in_subfield a N) +
        (proj p (block_derivation p K) (block_derivation p K wei_121) wei_121 (wei_121 * E) + proj p (block_derivation p K) (block_derivation p K wei_121) wei_121 (tez_100 * E')) := by
    rw [← coefficient_linear_map_3 _ _ hc]
    have e : block_matrix_eval K (rename ![(0 : Fin 3), 2] Δ) ^ (p * cross_ratios_in_subfield a N) * Q ^ cross_ratios_in_subfield a N =
        X ((0 : Fin 3), (0 : Fin 2)) ^ ((canonical_transform p a N + shifted_commutator_sandwich_eq_zero p N) * cross_ratios_in_subfield a N) * α ^ cross_ratios_in_subfield a N + (wei_121 * E + tez_100 * E') := by
      rw [pow_mul, ← mul_pow, pow_mul]
      linear_combination -h_loc_17983
    rw [e, log_height_add_le_of_finrank_le, log_height_add_le_of_finrank_le, coefficient_linear_map_3 _ _ (block_deriv_pow_eq_zero p K _)]
  have hle := transform_cross_ratio_bound p a N ha hN
  have h_loc_17787 : block_matrix_eval K (rename ![(0 : Fin 3), 2] Δ) ^ (p * cross_ratios_in_subfield a N) * proj p (block_derivation p K) (block_derivation p K wei_121) wei_121 (Q ^ cross_ratios_in_subfield a N) ∈
      Ideal.span (Set.range ![X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (degree_sum_le_cubic_bound a N + 1)), wei_121 ^ p, tez_100]) := by
    have hsub : Ideal.span {wei_121 ^ p, tez_100} ≤
        Ideal.span (Set.range ![X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (degree_sum_le_cubic_bound a N + 1)), wei_121 ^ p, tez_100]) := by
      refine Ideal.span_le.2 ?_
      rintro x (rfl | rfl)
      · exact Ideal.subset_span ⟨1, rfl⟩
      · exact Ideal.subset_span ⟨2, rfl⟩
    rw [hlo_102]
    refine Ideal.add_mem _ ?_ (Ideal.add_mem _ (hsub (h_loc_13933 E).1) (hsub (h_loc_13933 E').2))
    rw [← Nat.add_sub_cancel' hle, pow_add, mul_assoc]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨0, rfl⟩)
  have h_mem_1227 : ∀ i, (![X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (degree_sum_le_cubic_bound a N + 1)), wei_121 ^ p, tez_100] i).IsWeightedHomogeneous (exponent_table a p)
      (![p * (degree_sum_le_cubic_bound a N + 1), p * (a * N), p * (a * N)] i) := by
    intro i
    fin_cases i
    · have h := weighted_homogeneous_pow (isWeightedHomogeneous_X K (exponent_table a p) ((0 : Fin 3), (0 : Fin 2)))
        (p * (degree_sum_le_cubic_bound a N + 1))
      simpa [exponent_table, analytic_tensor_entry] using h
    · exact weighted_homogeneous_pow hw0 p
    · exact h_arg_9909
  have hPe : (block_matrix_eval K (rename ![(0 : Fin 3), 2] Δ) ^ (p * cross_ratios_in_subfield a N) * proj p (block_derivation p K) (block_derivation p K wei_121) wei_121 (Q ^ cross_ratios_in_subfield a N)).IsWeightedHomogeneous
      (exponent_table a p) (p * (cross_ratios_in_subfield a N * δ + degree_sum_le_cubic_bound a N)) := by
    have h := (weighted_homogeneous_pow (block_eval_weighted_homogeneous p K a hΔ) (p * cross_ratios_in_subfield a N)).mul h_loc_2631
    have e : p * (cross_ratios_in_subfield a N * δ + degree_sum_le_cubic_bound a N) = p * cross_ratios_in_subfield a N * δ + p * degree_sum_le_cubic_bound a N := by ring
    rw [e]
    exact h
  obtain ⟨c, hc, h_loc_8932⟩ := h_loc_5274 K (exponent_table a p) _ _ _ _ h_mem_1227 hPe h_loc_17787
  refine ⟨proj p (block_derivation p K) (block_derivation p K wei_121) wei_121 (Q ^ cross_ratios_in_subfield a N), c 0, c 1, c 2, h_loc_2631, exi_115, ?_, (h_loc_8932 0).1, (h_loc_8932 1).1,
    (h_loc_8932 2).1⟩
  rw [hc, Fin.sum_univ_three]
  rfl

end w_arith.D

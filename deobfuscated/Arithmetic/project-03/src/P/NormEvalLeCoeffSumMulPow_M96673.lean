import P.SkolemPositivityCriterion_M16422

noncomputable section

namespace w_arith.Roth_1.Positivity_1

open w_arith.Roth_1.Subspace_1 Polynomial

theorem norm_eval_le_coeff_sum_mul_pow_2 {R : ℂ[X]} {n : ℕ} (hR : R.natDegree < n) {x : ℝ}
    (hx : 1 ≤ x) :
    ‖R.eval (x : ℂ)‖ ≤ (∑ k ∈ Finset.range n, ‖R.coeff k‖) * x ^ (n - 1) := by
  rw [eval_eq_sum_range' hR, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hx (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk))) (norm_nonneg _)

theorem conjugate_polynomial_sum_bound {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    (hinj : Function.Injective β) (h_ne_zero_1056 : ∀ i, β i ≠ 0) (h_ne_zero_368 : ∀ i, Q i ≠ 0) (hs : 0 < s)
    (hconj : ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ))
    (hS : ¬IsStableClass_1 β Q) (hL : ¬IsOscillatingClass_1 β Q) :
    1 ≤ dominantDegree_1 β Q ∧ ∃ j ∈ dominantIndices_1 β,
      β j ≠ (dominantModulus_1 β : ℂ) ∧ (Q j).natDegree = dominantDegree_1 β Q := by
  have hL' : ∀ m, 0 ≤ dominantLead_1 β Q m := fun m => not_lt.mp fun h => hL ⟨m, h⟩
  have hnorm : ∀ i ∈ dominantIndices_1 β, ‖β i‖ = dominantModulus_1 β :=
    fun i hi => (Finset.mem_filter.mp hi).2
  obtain ⟨i0, -, mul_vec_mem_kernel⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨⟨0, hs⟩, Finset.mem_univ _⟩ fun i => ‖β i‖₊
  have h_mem_106 : i0 ∈ dominantIndices_1 β := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    unfold dominantModulus_1
    rw [mul_vec_mem_kernel]
    exact (coe_nnnorm _).symm
  have hρ : 0 < dominantModulus_1 β := by
    rw [← hnorm i0 h_mem_106]
    exact norm_pos_iff.mpr (h_ne_zero_1056 i0)
  obtain ⟨eventually_eq_of_equal_invariants, h_arg_9270, hj0⟩ := Finset.exists_mem_eq_sup (dominantIndices_1 β) ⟨i0, h_mem_106⟩
    fun i => (Q i).natDegree
  change dominantDegree_1 β Q = (Q eventually_eq_of_equal_invariants).natDegree at hj0
  have hle : ∀ i ∈ dominantIndices_1 β, (Q i).natDegree ≤ dominantDegree_1 β Q :=
    fun i hi => Finset.le_sup (f := fun i => (Q i).natDegree) hi
  have he1 : 1 ≤ dominantDegree_1 β Q := by
    by_contra he
    have he0 : dominantDegree_1 β Q = 0 := by omega
    refine hS ⟨0, fun x _ m => ?_⟩
    have h_le_4700 : dominantPart_1 β Q x m = dominantLead_1 β Q m := by
      unfold dominantPart_1 dominantLead_1
      rw [he0]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hdi : (Q i).natDegree = 0 := by
        have := hle i hi
        omega
      rw [eq_C_of_natDegree_eq_zero hdi, eval_C, coeff_C_zero]
    rw [h_le_4700]
    exact hL' m
  refine ⟨he1, ?_⟩
  by_contra hcon
  push_neg at hcon
  have htop : ∀ i ∈ dominantIndices_1 β, (Q i).natDegree = dominantDegree_1 β Q →
      β i = (dominantModulus_1 β : ℂ) := fun i hi hd => by
    by_contra h
    exact hcon i hi h hd
  have h_loc_22632 : β eventually_eq_of_equal_invariants = (dominantModulus_1 β : ℂ) := htop eventually_eq_of_equal_invariants h_arg_9270 hj0.symm
  have hei_109 : ∀ i ∈ (dominantIndices_1 β).erase eventually_eq_of_equal_invariants, (Q i).natDegree < dominantDegree_1 β Q := by
    intro i hi
    obtain ⟨eva_108, reduce_prime_power⟩ := Finset.mem_erase.mp hi
    exact lt_of_le_of_ne (hle i reduce_prime_power) fun hd => eva_108 (hinj ((htop i reduce_prime_power hd).trans h_loc_22632.symm))
  obtain ⟨j, hj, h_ne_zero_1135⟩ := hconj eventually_eq_of_equal_invariants
  have h_loc_19520 : j = eventually_eq_of_equal_invariants := hinj (by rw [hj, h_loc_22632, Complex.conj_ofReal])
  rw [h_loc_19520] at h_ne_zero_1135
  obtain ⟨c, hc⟩ : ∃ c, (Q eventually_eq_of_equal_invariants).coeff (dominantDegree_1 β Q) = c := ⟨_, rfl⟩
  have h_loc_20477 : (c.re : ℂ) = c := by
    rw [← Complex.conj_eq_iff_re, ← hc]
    have := congrArg (fun P => P.coeff (dominantDegree_1 β Q)) h_ne_zero_1135
    simp only [coeff_map] at this
    exact this.symm
  have hc0 : c ≠ 0 := by
    rw [← hc, hj0]
    exact leadingCoeff_ne_zero.mpr (h_ne_zero_368 eventually_eq_of_equal_invariants)
  have hlead : ∀ m, dominantLead_1 β Q m = c.re * dominantModulus_1 β ^ m := by
    intro m
    unfold dominantLead_1
    rw [← Finset.add_sum_erase _ _ h_arg_9270,
      Finset.sum_eq_zero fun i hi => by rw [coeff_eq_zero_of_natDegree_lt (hei_109 i hi), zero_mul],
      add_zero, h_loc_22632, hc, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  have h_loc_4602 : 0 < c.re := by
    have h0 := hL' 0
    rw [hlead, pow_zero, mul_one] at h0
    refine lt_of_le_of_ne h0 fun h => hc0 ?_
    rw [← h_loc_20477, ← h, Complex.ofReal_zero]
  apply hS
  obtain ⟨R, hR⟩ : ∃ R, (Q eventually_eq_of_equal_invariants).eraseLead = R := ⟨_, rfl⟩
  have h_loc_23105 : R.natDegree < dominantDegree_1 β Q := by
    have := eraseLead_natDegree_le (Q eventually_eq_of_equal_invariants)
    rw [hR] at this
    omega
  have h_le_7731 : Q eventually_eq_of_equal_invariants = R + C c * X ^ dominantDegree_1 β Q := by
    have := eraseLead_add_C_mul_X_pow (Q eventually_eq_of_equal_invariants)
    rw [hR, leadingCoeff, ← hj0, hc] at this
    exact this.symm
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (∑ k ∈ Finset.range (dominantDegree_1 β Q), ‖R.coeff k‖) +
      ∑ i ∈ (dominantIndices_1 β).erase eventually_eq_of_equal_invariants,
        ∑ k ∈ Finset.range (dominantDegree_1 β Q), ‖(Q i).coeff k‖ := ⟨_, rfl⟩
  refine ⟨max 1 (M / c.re), fun x hx m => ?_⟩
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have h_loc_19113 : M ≤ x * c.re := (div_le_iff₀ h_loc_4602).mp ((le_max_right _ _).trans hx)
  have h_le_5234 : ∀ i ∈ dominantIndices_1 β, ‖β i ^ m‖ = dominantModulus_1 β ^ m :=
    fun i hi => by rw [norm_pow, hnorm i hi]
  have hsum : ∑ i ∈ dominantIndices_1 β, (Q i).eval (x : ℂ) * β i ^ m =
      ((x ^ dominantDegree_1 β Q * dominantModulus_1 β ^ m : ℝ) : ℂ) * c +
        (R.eval (x : ℂ) * β eventually_eq_of_equal_invariants ^ m +
          ∑ i ∈ (dominantIndices_1 β).erase eventually_eq_of_equal_invariants, (Q i).eval (x : ℂ) * β i ^ m) := by
    rw [← Finset.add_sum_erase _ _ h_arg_9270, h_le_7731, eval_add, eval_mul, eval_C, eval_pow, eval_X,
      h_loc_22632]
    push_cast
    ring
  have hw : ‖R.eval (x : ℂ) * β eventually_eq_of_equal_invariants ^ m +
      ∑ i ∈ (dominantIndices_1 β).erase eventually_eq_of_equal_invariants, (Q i).eval (x : ℂ) * β i ^ m‖ ≤
        M * x ^ (dominantDegree_1 β Q - 1) * dominantModulus_1 β ^ m := by
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖R.eval (x : ℂ) * β eventually_eq_of_equal_invariants ^ m‖ ≤ (∑ k ∈ Finset.range (dominantDegree_1 β Q),
        ‖R.coeff k‖) * x ^ (dominantDegree_1 β Q - 1) * dominantModulus_1 β ^ m := by
      rw [norm_mul, h_le_5234 eventually_eq_of_equal_invariants h_arg_9270]
      exact mul_le_mul_of_nonneg_right (norm_eval_le_coeff_sum_mul_pow_2 h_loc_23105 hx1)
        (pow_nonneg hρ.le _)
    have h2 : ‖∑ i ∈ (dominantIndices_1 β).erase eventually_eq_of_equal_invariants, (Q i).eval (x : ℂ) * β i ^ m‖ ≤
        (∑ i ∈ (dominantIndices_1 β).erase eventually_eq_of_equal_invariants, ∑ k ∈ Finset.range (dominantDegree_1 β Q),
          ‖(Q i).coeff k‖) * x ^ (dominantDegree_1 β Q - 1) * dominantModulus_1 β ^ m := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      rw [norm_mul, h_le_5234 i (Finset.mem_of_mem_erase hi)]
      exact mul_le_mul_of_nonneg_right
        (norm_eval_le_coeff_sum_mul_pow_2 (hei_109 i hi) hx1) (pow_nonneg hρ.le _)
    calc _ ≤ _ := add_le_add h1 h2
      _ = _ := by rw [hM]; ring
  unfold dominantPart_1
  rw [hsum, Complex.add_re, Complex.re_ofReal_mul]
  have twisted_real_part_cosine_bound := (abs_le.mp (Complex.abs_re_le_norm (R.eval (x : ℂ) * β eventually_eq_of_equal_invariants ^ m +
    ∑ i ∈ (dominantIndices_1 β).erase eventually_eq_of_equal_invariants, (Q i).eval (x : ℂ) * β i ^ m))).1
  have ten_101 : x ^ dominantDegree_1 β Q = x ^ (dominantDegree_1 β Q - 1) * x :=
    (pow_sub_one_mul (by omega) x).symm
  have height_bound_prod : 0 ≤ x ^ (dominantDegree_1 β Q - 1) * dominantModulus_1 β ^ m * (x * c.re - M) :=
    mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hρ.le _))
      (sub_nonneg.mpr h_loc_19113)
  rw [ten_101]
  nlinarith [twisted_real_part_cosine_bound, hw, height_bound_prod]

theorem finite_condition_of_cancellation (hcan : skolem_positivity_criterion_3) : skolem_growth_condition := by
  intro k H a u hu r hr s β Q complex_function_pairing hs hS hL
  exact conjugate_polynomial_sum_bound complex_function_pairing.1 complex_function_pairing.2.1 complex_function_pairing.2.2.1 hs
    (hcan k H a u hu r hr s β Q complex_function_pairing).2.2 hS hL

end w_arith.Roth_1.Positivity_1

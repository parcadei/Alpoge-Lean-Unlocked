import P.Value_M61093

noncomputable section
namespace ExplicitBounds_1.ArithmeticCoordinates.absolute_value_condition_12
open w_arith
open D Polynomial

variable {F : Type} [Field F]

section polynomial_degree_bound_condition_1

variable {K : Type} [Field K]

private lemma max_abs_one_le_of_pow_le {v : AbsoluteValue K ℝ} {w : K} {N : ℕ} {B : ℝ} (hN : N ≠ 0)
    (hB : 1 ≤ B)
    (h : 1 < v w → v w ^ N ≤ B * v w ^ (N - 1)) : max (v w) 1 ≤ B := by
  refine max_le ?_ hB
  rcases le_or_gt (v w) 1 with hw | hw
  · exact hw.trans hB
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  have hpos : 0 < v w ^ n := pow_pos (zero_lt_one.trans hw) _
  have := h hw
  simp only [Nat.succ_sub_one, pow_succ] at this
  rw [mul_comm B] at this
  exact le_of_mul_le_mul_left this hpos

private lemma determinant_summand_bound (v : AbsoluteValue K ℝ) {N : ℕ} (c : ℕ → K) {w : K} (hw : 1 ≤ v w) {k : ℕ}
    (hk : k ∈ Finset.range N) :
    v (c k * w ^ k) ≤ (∏ j ∈ Finset.range N, max (v (c j)) 1) * v w ^ (N - 1) := by
  rw [map_mul, map_pow]
  have hk' : k ≤ N - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)
  gcongr
  exact Finset.le_prod_max_one hk fun j => v (c j)

private lemma degree_ne_zero_of_monic_relation {N : ℕ} {c : ℕ → K} {w : K}
    (h : w ^ N + ∑ k ∈ Finset.range N, c k * w ^ k = 0) :
    N ≠ 0 := by
  rintro rfl
  simp at h

private lemma abs_pow_eq_abs_sum_of_root (v : AbsoluteValue K ℝ) {N : ℕ} {c : ℕ → K} {w : K}
    (h : w ^ N + ∑ k ∈ Finset.range N, c k * w ^ k = 0) :
    v w ^ N = v (∑ k ∈ Finset.range N, c k * w ^ k) := by
  rw [← map_pow, eq_neg_of_add_eq_zero_left h, AbsoluteValue.map_neg]

private lemma root_abs_le_degree_mul_prod (v : AbsoluteValue K ℝ) {N : ℕ} (c : ℕ → K) {w : K}
    (h : w ^ N + ∑ k ∈ Finset.range N, c k * w ^ k = 0) :
    max (v w) 1 ≤ N * ∏ k ∈ Finset.range N, max (v (c k)) 1 := by
  have hN := degree_ne_zero_of_monic_relation h
  have hP : 1 ≤ ∏ k ∈ Finset.range N, max (v (c k)) 1 :=
      Finset.one_le_prod₀ fun _ _ => le_max_right ..
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
  refine max_abs_one_le_of_pow_le hN (one_le_mul_of_one_le_of_one_le hN1 hP) fun hw => ?_
  rw [abs_pow_eq_abs_sum_of_root v h]
  refine (v.sum_le _ _).trans ?_
  calc ∑ k ∈ Finset.range N, v (c k * w ^ k)
      ≤ ∑ _k ∈ Finset.range N, (∏ j ∈ Finset.range N, max (v (c j)) 1) * v w ^ (N - 1) :=
        Finset.sum_le_sum fun k hk => determinant_summand_bound v c hw.le hk
    _ = N * (∏ j ∈ Finset.range N, max (v (c j)) 1) * v w ^ (N - 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

private lemma root_abs_le_prod {v : AbsoluteValue K ℝ}
    (wed_100 : IsNonarchimedean v) {N : ℕ}
    (c : ℕ → K) {w : K} (h : w ^ N + ∑ k ∈ Finset.range N, c k * w ^ k = 0) :
    max (v w) 1 ≤ ∏ k ∈ Finset.range N, max (v (c k)) 1 := by
  have hN := degree_ne_zero_of_monic_relation h
  have hs : (Finset.range N).Nonempty := Finset.nonempty_range_iff.mpr hN
  refine max_abs_one_le_of_pow_le hN (Finset.one_le_prod₀ fun _ _ => le_max_right ..) fun hw => ?_
  rw [abs_pow_eq_abs_sum_of_root v h]
  exact (wed_100.apply_sum_le_sup hs).trans (Finset.sup'_le hs _ fun k hk => determinant_summand_bound v c hw.le hk)

open Height AdmissibleAbsValues in
private lemma height_sum_le_product [AdmissibleAbsValues K] {N : ℕ} (c : ℕ → K) {w : K}
    (h : w ^ N + ∑ k ∈ Finset.range N, c k * w ^ k = 0) :
    mulHeight₁ w ≤ (N : ℝ) ^ totalWeight K * ∏ k ∈ Finset.range N, mulHeight₁ (c k) := by
  simp only [mulHeight₁_eq, totalWeight]
  rw [Finset.prod_mul_distrib, ← Multiset.prod_replicate, ← Multiset.map_const,
    ← finprod_prod_comm _ _ (by fun_prop), ← Multiset.prod_map_prod, ← mul_assoc,
        ← Multiset.prod_map_mul]
  simp only [Function.const_apply]
  gcongr
  · exact finprod_nonneg fun _ => by positivity
  · exact Multiset.prod_map_nonneg fun _ _ => by positivity
  · exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => by positivity) fun v _ =>
        root_abs_le_degree_mul_prod v c h
  · exact finprod_le_finprod₀ (by fun_prop) (fun _ => by positivity) (by fun_prop) fun v =>
      root_abs_le_prod (isNonarchimedean _ v.prop) c h

private lemma number_field_root_bound [NumberField K] {N : ℕ} (c : ℕ → K) {w : K}
    (h : w ^ N + ∑ k ∈ Finset.range N, c k * w ^ k = 0) :
    AbcStatement_1.ht w ≤ Real.log N + ∑ k ∈ Finset.range N, AbcStatement_1.ht (c k) := by
  have hN := degree_ne_zero_of_monic_relation h
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have exh_100 : Height.logHeight₁ w ≤ Module.finrank ℚ K * Real.log N +
      ∑ k ∈ Finset.range N, Height.logHeight₁ (c k) := by
    have h_le_1119 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    rw [Height.logHeight₁_eq_log_mulHeight₁, ← NumberField.totalWeight_eq_finrank K]
    refine (Real.log_le_log (Height.mulHeight₁_pos w) (height_sum_le_product c h)).trans_eq ?_
    rw [Real.log_mul (pow_ne_zero _ h_le_1119.ne')
      (Finset.prod_ne_zero_iff.mpr fun _ _ => Height.mulHeight₁_ne_zero _),
      Real.log_pow, Real.log_prod (fun _ _ => Height.mulHeight₁_ne_zero _)]
    rfl
  unfold AbcStatement_1.ht
  rw [← Finset.sum_div, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

end polynomial_degree_bound_condition_1

private lemma eval_homogeneous_zero_left {P : OrthogonalTripotentDecomposition F} {d : ℕ} (hP : P.IsHomogeneous d) (z : F) :
    MvPolynomial.eval ![0, z] P = P.coeff (Finsupp.single 1 d) * z ^ d := by
  rw [MvPolynomial.eval_eq', Finset.sum_eq_single (Finsupp.single 1 d)]
  · simp [Fin.prod_univ_two]
  · intro m hm eva_108
    have exists_weighted_homogeneous_monic_relation : m 0 + m 1 = d := by
      simpa [Finsupp.weight_eq_sum, Fin.sum_univ_two] using hP (MvPolynomial.mem_support_iff.mp hm)
    have h0 : m 0 ≠ 0 := by
      intro h0
      apply eva_108
      ext i
      fin_cases i
      · simpa using h0
      · simp only [h0, zero_add] at exists_weighted_homogeneous_monic_relation
        simpa using exists_weighted_homogeneous_monic_relation
    simp [Fin.prod_univ_two, zero_pow h0]
  · intro hm
    simp [MvPolynomial.notMem_support_iff.mp hm]

theorem height_ratio_of_vanishing [NumberField F] {N : ℕ} {G : (OrthogonalTripotentDecomposition F)[X]} (hF : CommonFormallyEtaleHypersurfaceChart 1 N G) {y z : F}
    (hz : z ≠ 0)
    (h : value_1 G 0 y z = 0) : AbcStatement_1.ht (y / z) ≤ bivariate_coefficient_height G + (N + 1) ^ 2 := by
  set c : ℕ → F := fun k => (G.coeff k).coeff (Finsupp.single 1 (N - k)) with hc
  have exi_115 : ∀ k ≤ N, MvPolynomial.eval ![0, z] (G.coeff k) = c k * z ^ (N - k) := fun k hk => by
    have := eval_homogeneous_zero_left (hF.hom k hk) z
    rw [one_mul] at this
    exact this
  have h_le_4422 : G.coeff N = 1 := hF.deg ▸ hF.monic.coeff_natDegree
  have hle_103 : c N = 1 := by simp [hc, h_le_4422]
  have hsum : ∑ k ∈ Finset.range (N + 1), c k * z ^ (N - k) * y ^ k = 0 := by
    rw [value_1, eval₂_eq_sum_range, hF.deg] at h
    rw [← h]
    exact Finset.sum_congr rfl fun k hk => by
      rw [exi_115 k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  have h_le_7404 : z ^ N ≠ 0 := pow_ne_zero _ hz
  have key : z ^ N * ((y / z) ^ N + ∑ k ∈ Finset.range N, c k * (y / z) ^ k) =
      ∑ k ∈ Finset.range (N + 1), c k * z ^ (N - k) * y ^ k := by
    rw [Finset.sum_range_succ, hle_103, Nat.sub_self, pow_zero, one_mul, one_mul, mul_add,
        Finset.mul_sum, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      have h_loc_21313 : k ≤ N := (Finset.mem_range.mp hk).le
      have integral_linear_independence : z ^ k ≠ 0 := pow_ne_zero _ hz
      rw [div_pow, ← pow_sub_mul_pow z h_loc_21313]
      field_simp
    · rw [div_pow]
      field_simp
  have scaled_root_bound : (y / z) ^ N + ∑ k ∈ Finset.range N, c k * (y / z) ^ k = 0 :=
    (mul_eq_zero.mp (key.trans hsum)).resolve_left h_le_7404
  have hnn : ∀ x : F, 0 ≤ AbcStatement_1.ht x := fun x =>
      div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have hP0 : ∀ P : OrthogonalTripotentDecomposition F, 0 ≤ hP_1 P := fun P => Finset.sum_nonneg fun _ _ => hnn _
  have h_loc_24255 : ∀ k, AbcStatement_1.ht (c k) ≤ hP_1 (G.coeff k) := fun k => by
    by_cases hm : Finsupp.single 1 (N - k) ∈ (G.coeff k).support
    · unfold D.hP_1
      exact Finset.single_le_sum (f := fun m => AbcStatement_1.ht ((G.coeff k).coeff m))
          (fun m _ => hnn _) hm
    · rw [show c k = 0 from MvPolynomial.notMem_support_iff.mp hm]
      simpa [AbcStatement_1.ht] using hP0 (G.coeff k)
  have h_loc_14233 : ∑ k ∈ Finset.range N, AbcStatement_1.ht (c k) ≤ bivariate_coefficient_height G := by
    classical
    refine (Finset.sum_le_sum fun k _ => h_loc_24255 k).trans ?_
    rw [← Finset.sum_subset (Finset.filter_subset (fun k => G.coeff k ≠ 0) (Finset.range N))
      (fun k hk hk' => by
        have : G.coeff k = 0 := by
          simp only [Finset.mem_filter, not_and, not_not] at hk'
          exact hk' hk
        simp [this, D.hP_1])]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk => Polynomial.mem_support_iff.mpr (Finset.mem_filter.mp hk).2) fun k _ _ => hP0 _
  have exh_100 : Real.log N ≤ N := Real.log_le_self (Nat.cast_nonneg N)
  have lie_103 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have := number_field_root_bound c scaled_root_bound
  nlinarith

end ExplicitBounds_1.ArithmeticCoordinates.absolute_value_condition_12

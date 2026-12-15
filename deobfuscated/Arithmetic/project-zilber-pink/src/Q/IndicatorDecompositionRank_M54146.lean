module
public import Q.ExistsBoundedCounterexampleCondition_M18194
public import Q.ExistsRationalIntertwinerOfWeightVanis_M11001
public import Q.ResidueSpecializationNeZero_M07981
public import Q.WeightSumBounds_M36501

@[expose] public section

noncomputable section
namespace MultivariatePolynomial_2
open MvPolynomial
open scoped Polynomial ENNReal

namespace IntegralPolynomialTests

theorem support_exponent_le_nat_degree {σ k : Type*} [CommRing k] [DecidableEq σ] (y : σ)
    {P : MvPolynomial σ k} {a : σ →₀ ℕ} (ha : a ∈ P.support) : a y ≤ (exists_rational_intertwiner_of_weight_vanishing y P).natDegree := by
  refine Polynomial.le_natDegree_of_ne_zero fun h => mem_support_iff.mp ha ?_
  have h1 := coeff_extract_variable y P (a y) (a.erase y)
  rw [h] at h1
  simpa [Finsupp.erase_add_single] using h1.symm
theorem indicator_decomposition_rank {σ k : Type*} [CommRing k] [Nontrivial k] [DecidableEq σ] {rk : σ → ℕ}
    (hrk : Function.Injective rk) {l : ℕ} {y : σ} (hy : rk y = l)
    {τ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k} (hτ : IndicatorDecomposition rk τ)
    {P : MvPolynomial σ k} (hP : P ∈ supported k {v | rk v < l + 1}) :
    exists_rational_intertwiner_of_weight_vanishing y (τ P) = Polynomial.taylor (τ (X y) - X y)
      ((exists_rational_intertwiner_of_weight_vanishing y P).map (τ : MvPolynomial σ k →+* MvPolynomial σ k)) := by
  have hr : τ (X y) - X y ∈ supported k {v | rk v < l} := hy ▸ hτ y
  have uniform_points_of_field_descent : y ∉ {v | rk v < l} := by simp [hy]
  rw [supported_eq_adjoin_X] at hP
  induction hP using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨v, wed_100, rfl⟩ := hx
    by_cases hvy : v = y
    · subst hvy
      rw [split_variable_self, Polynomial.map_X, Polynomial.taylor_X]
      conv_lhs => rw [← add_sub_cancel (X v) (τ (X v))]
      rw [map_add, split_variable_self, as_polynomial_eq_constant_of_supported uniform_points_of_field_descent hr]
    · have h_ne_zero_17 : rk v < l :=
        lt_of_le_of_ne (Nat.lt_succ_iff.mp wed_100) fun h => hvy (hrk (h.trans hy.symm))
      have h_loc_12933 : τ (X v) ∈ supported k {u | rk u < l} := by
        have h1 : X v ∈ supported k {u | rk u < l} := X_mem_supported.mpr h_ne_zero_17
        have h2 : τ (X v) - X v ∈ supported k {u | rk u < l} :=
          supported_mono (fun u (hu : rk u < rk v) => hu.trans h_ne_zero_17) (hτ v)
        simpa only [add_sub_cancel] using add_mem h1 h2
      rw [as_polynomial_eq_constant_of_supported uniform_points_of_field_descent h_loc_12933, split_variable_other hvy, Polynomial.map_C, Polynomial.taylor_C]
      rfl
  | algebraMap a => simp [algebraMap_eq, split_variable_constant]
  | add x z _ _ hx hz => simp only [map_add, Polynomial.map_add, hx, hz]
  | mul x z _ _ hx hz => simp only [map_mul, Polynomial.map_mul, hx, hz, Polynomial.taylor_mul]
end IntegralPolynomialTests

variable {σ α k : Type*} [Field k] {w rk : σ → ℕ}
  {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}

theorem elim (hw : ∀ v, 0 < w v) (hrk : Function.Injective rk) {P Q : MvPolynomial σ k}
    {N s M l : ℕ} (hP : P ≠ 0) (hPQ : IsRelPrime P Q)
    (hPl : P ∈ supported k {v | rk v < l + 1}) (hQl : Q ∈ supported k {v | rk v < l + 1})
    (hPN : weighted_polynomial_relation_1 w N P) (h_loc_7919 : weighted_polynomial_relation_1 w N Q) (hs : 0 < s) (hM : N ≤ M * s) :
    ∃ (R : MvPolynomial σ k) (N' s' : ℕ), R ≠ 0 ∧ R ∈ supported k {v | rk v < l} ∧ weighted_polynomial_relation_1 w N' R ∧
      0 < s' ∧ N' ≤ 8 * (M + 1) ^ 2 * s' ∧
      ∀ τ, IndicatorDecomposition rk τ → le_support_weight w s (τ P) → le_support_weight w s (τ Q) → le_support_weight w s' (τ R) := by
  classical
  have hM' : M ≤ 8 * (M + 1) ^ 2 := by nlinarith
  by_cases hl : P ∈ supported k {v | rk v < l}
  · exact ⟨P, N, s, hP, hl, hPN, hs, hM.trans (Nat.mul_le_mul_right s hM'), fun _ _ h _ => h⟩
  obtain ⟨y, hy⟩ : ∃ y, rk y = l := by
    by_contra h
    push_neg at h
    exact hl (supported_mono (fun v (wed_100 : rk v < l + 1) =>
      (lt_of_le_of_ne (Nat.lt_succ_iff.mp wed_100) (h v) : rk v < l)) hPl)
  have hm : 0 < (IntegralPolynomialTests.exists_rational_intertwiner_of_weight_vanishing y P).natDegree := by
    refine Nat.pos_of_ne_zero fun h0 => hl ?_
    rw [mem_supported] at hPl ⊢
    intro v wed_100
    obtain ⟨a, ha, hav⟩ := (mem_vars v).1 wed_100
    refine lt_of_le_of_ne (Nat.lt_succ_iff.mp (hPl wed_100)) fun h_ne_zero_17 => ?_
    have h1 := IntegralPolynomialTests.support_exponent_le_nat_degree y ha
    rw [h0, ← hrk (h_ne_zero_17.trans hy.symm)] at h1
    exact Finsupp.mem_support_iff.mp hav (Nat.le_zero.mp h1)
  have hR : Polynomial.resultant (IntegralPolynomialTests.exists_rational_intertwiner_of_weight_vanishing y P) (IntegralPolynomialTests.exists_rational_intertwiner_of_weight_vanishing y Q) ≠ 0 := by
    have e : Polynomial.resultant (IntegralPolynomialTests.exists_rational_intertwiner_of_weight_vanishing y P) (IntegralPolynomialTests.exists_rational_intertwiner_of_weight_vanishing y Q) =
        rename Subtype.val (Polynomial.resultant (IntegralPolynomialTests.split_variable_equiv (k := k) y P) (IntegralPolynomialTests.split_variable_equiv y Q)) := by
      simp only [IntegralPolynomialTests.nat_degree_split_variable]
      rw [IntegralPolynomialTests.split_variable_map_eq y P, IntegralPolynomialTests.split_variable_map_eq y Q, Polynomial.resultant_map_map]
      rfl
    have hfg : IsRelPrime (IntegralPolynomialTests.split_variable_equiv (k := k) y P) (IntegralPolynomialTests.split_variable_equiv y Q) := fun d hdP h_loc_1230 => by
      have h1 := map_dvd (IntegralPolynomialTests.split_variable_equiv (k := k) y).symm hdP
      have h2 := map_dvd (IntegralPolynomialTests.split_variable_equiv (k := k) y).symm h_loc_1230
      simp only [AlgEquiv.symm_apply_apply] at h1 h2
      simpa using (hPQ h1 h2).map (IntegralPolynomialTests.split_variable_equiv (k := k) y)
    have hf : IntegralPolynomialTests.split_variable_equiv (k := k) y P ≠ 0 := fun h => hP ((IntegralPolynomialTests.split_variable_equiv y).injective (by simp [h]))
    rw [e]
    exact fun h => IntegralPolynomialTests.residue_specialization_ne_zero hf hfg
      (rename_injective _ Subtype.val_injective (h.trans (map_zero _).symm))
  have h_lt_850 : ((IntegralPolynomialTests.exists_rational_intertwiner_of_weight_vanishing y P).natDegree + (IntegralPolynomialTests.exists_rational_intertwiner_of_weight_vanishing y Q).natDegree) * w y ≤ 2 * N := by
    have h1 := IntegralPolynomialTests.degree_mul_weight_le (y := y) hPN
    have h2 := IntegralPolynomialTests.degree_mul_weight_le (y := y) h_loc_7919
    rw [add_mul]
    linarith
  obtain ⟨hs', hN'⟩ := IntegralPolynomialTests.weight_sum_bounds (by omega) (hw y) hs hM h_lt_850
  refine ⟨_, _, _, hR, IntegralPolynomialTests.integral_coeff_eval_bound (supported k {v | rk v < l}).toSubring
    (IntegralPolynomialTests.coeff_supported_lower_rank hrk hy hPl) (IntegralPolynomialTests.coeff_supported_lower_rank hrk hy hQl) _ _,
    IntegralPolynomialTests.resultant_weight_bound (fun i => (IntegralPolynomialTests.weighted_relation_coeff hPN i).mono (Nat.sub_le _ _))
      (fun i => (IntegralPolynomialTests.weighted_relation_coeff h_loc_7919 i).mono (Nat.sub_le _ _)) _ _, hs', hN', ?_⟩
  intro τ hτ h_loc_12494 h_mem_2499
  have e : τ (Polynomial.resultant (IntegralPolynomialTests.exists_rational_intertwiner_of_weight_vanishing y P) (IntegralPolynomialTests.exists_rational_intertwiner_of_weight_vanishing y Q)) = Polynomial.resultant
      (IntegralPolynomialTests.exists_rational_intertwiner_of_weight_vanishing y (τ P)) (IntegralPolynomialTests.exists_rational_intertwiner_of_weight_vanishing y (τ Q)) (IntegralPolynomialTests.exists_rational_intertwiner_of_weight_vanishing y P).natDegree (IntegralPolynomialTests.exists_rational_intertwiner_of_weight_vanishing y Q).natDegree := by
    rw [IntegralPolynomialTests.indicator_decomposition_rank hrk hy hτ hPl, IntegralPolynomialTests.indicator_decomposition_rank hrk hy hτ hQl,
      IntegralPolynomialTests.resultant_taylor_eq _ _ _ Polynomial.natDegree_map_le Polynomial.natDegree_map_le,
      Polynomial.resultant_map_map]
    rfl
  rw [e]
  exact IntegralPolynomialTests.weighted_degree_resultant (fun i => IntegralPolynomialTests.weighted_degree_coeff h_loc_12494 i) (fun i => IntegralPolynomialTests.weighted_degree_coeff h_mem_2499 i) _ _
end MultivariatePolynomial_2

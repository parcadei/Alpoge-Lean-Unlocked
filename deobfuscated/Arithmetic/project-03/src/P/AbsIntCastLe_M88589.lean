module
public import P.ArithmeticDegreeCondition_M12419
public import Mathlib.NumberTheory.Height.NumberField

@[expose] public section

noncomputable section

namespace Corollaries_1.Curves_1

open NumberField Height Real Module MvPolynomial w_arith.V.EffectiveForm_1 AdmissibleAbsValues AbcStatement_1

variable {K : Type} [Field K]

private lemma abs_int_cast_le (v : AbsoluteValue K ℝ) (k : ℤ) : v (k : K) ≤ k.natAbs := by
  have log_height_nat_cast_le_finrank_mul : ∀ m : ℕ, v (m : K) ≤ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      push_cast
      calc v ((m : K) + 1) ≤ v (m : K) + v 1 := v.add_le _ _
        _ ≤ m + 1 := by rw [map_one]; linarith
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simpa using log_height_nat_cast_le_finrank_mul m
  · simpa [map_neg_eq_map] using log_height_nat_cast_le_finrank_mul m

private lemma abs_monomial_le_prod_max_pow {κ : Type} [Fintype κ] (v : AbsoluteValue K ℝ) {b : ℕ}
    {Q : MvPolynomial κ ℤ} (hQ : Q.totalDegree ≤ b) {s : κ →₀ ℕ} (hs : s ∈ Q.support)
    (z : κ → K) : v (∏ i ∈ s.support, z i ^ s i) ≤ ∏ c, max (v (z c)) 1 ^ b := by
  classical
  have exists_weighted_homogeneous_monic_relation : ∀ i, s i ≤ b := by
    intro i
    refine le_trans ?_ ((le_totalDegree hs).trans hQ)
    by_cases hi : i ∈ s.support
    · exact Finset.single_le_sum (f := fun j => s j) (fun _ _ => Nat.zero_le _) hi
    · simp [Finsupp.notMem_support_iff.mp hi]
  rw [map_prod]
  calc ∏ i ∈ s.support, v (z i ^ s i) ≤ ∏ i ∈ s.support, max (v (z i)) 1 ^ b := by
        refine Finset.prod_le_prod₀ (fun i _ => v.nonneg _) fun i _ => ?_
        rw [map_pow]
        calc v (z i) ^ s i ≤ max (v (z i)) 1 ^ s i :=
              pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _
          _ ≤ max (v (z i)) 1 ^ b := pow_le_pow_right₀ (le_max_right _ _) (exists_weighted_homogeneous_monic_relation i)
    _ ≤ ∏ c, max (v (z c)) 1 ^ b := by
        rw [← Finset.prod_sdiff (Finset.subset_univ s.support)]
        exact le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ => by positivity)
          (Finset.one_le_prod₀ fun _ _ => one_le_pow₀ (le_max_right _ _))

private lemma valuation_aeval_bound_2 {κ : Type} [Fintype κ] (v : AbsoluteValue K ℝ) {b : ℕ}
    {Q : MvPolynomial κ ℤ} (hQ : Bounded_1 b Q) (z : κ → K) :
    v (aeval z Q) ≤ 2 ^ b * ∏ c, max (v (z c)) 1 ^ b := by
  rw [aeval_def, eval₂_eq]
  calc v (∑ s ∈ Q.support, algebraMap ℤ K (Q.coeff s) * ∏ i ∈ s.support, z i ^ s i)
      ≤ ∑ s ∈ Q.support, v (algebraMap ℤ K (Q.coeff s) * ∏ i ∈ s.support, z i ^ s i) :=
        v.sum_le _ _
    _ ≤ ∑ s ∈ Q.support, ((Q.coeff s).natAbs : ℝ) * ∏ c, max (v (z c)) 1 ^ b := by
        refine Finset.sum_le_sum fun s hs => ?_
        rw [map_mul, eq_intCast]
        exact mul_le_mul (abs_int_cast_le v _) (abs_monomial_le_prod_max_pow v hQ.1 hs z) (v.nonneg _)
          (by positivity)
    _ = ((∑ s ∈ Q.support, (Q.coeff s).natAbs : ℕ) : ℝ) * ∏ c, max (v (z c)) 1 ^ b := by
        rw [← Finset.sum_mul]
        push_cast
        rfl
    _ ≤ 2 ^ b * ∏ c, max (v (z c)) 1 ^ b := by
        gcongr
        exact_mod_cast hQ.2

private lemma aeval_le_pow_of_bounded {κ : Type} [Fintype κ] {v : AbsoluteValue K ℝ}
    (wed_100 : IsNonarchimedean v) {b : ℕ} {Q : MvPolynomial κ ℤ} (hQ : Q.totalDegree ≤ b)
    (z : κ → K) : v (aeval z Q) ≤ ∏ c, max (v (z c)) 1 ^ b := by
  rw [aeval_def, eval₂_eq]
  rcases Q.support.eq_empty_or_nonempty with h | h
  · rw [h, Finset.sum_empty, map_zero]
    positivity
  refine (wed_100.apply_sum_le_sup h).trans (Finset.sup'_le h _ fun s hs => ?_)
  rw [map_mul, eq_intCast]
  calc v (Q.coeff s : K) * v (∏ i ∈ s.support, z i ^ s i)
      ≤ 1 * ∏ c, max (v (z c)) 1 ^ b :=
        mul_le_mul (IsNonarchimedean.apply_intCast_le_one (f := ⇑v) (by simp) (map_one v)
          (fun a => map_neg_eq_map v a) wed_100) (abs_monomial_le_prod_max_pow v hQ hs z) (v.nonneg _) zero_le_one
    _ = ∏ c, max (v (z c)) 1 ^ b := one_mul _

variable [AdmissibleAbsValues K]

private lemma nonarchimedean_power_property (x : K) (D : ℕ) :
    (fun v : nonarchAbsVal (K := K) => max (v.val x) 1 ^ D).HasFiniteMulSupport := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Function.HasFiniteMulSupport]
  refine Set.Finite.subset (AdmissibleAbsValues.hasFiniteMulSupport hx) fun v wed_100 => ?_
  rw [Function.mem_mulSupport] at wed_100 ⊢
  intro h
  apply wed_100
  simp [h]

private lemma finite_mul_support_nonarch_height {ι : Type} [Finite ι] {y : ι → K} (hy : y ≠ 0) :
    (fun v : nonarchAbsVal (K := K) => ⨆ j, v.val (y j)).HasFiniteMulSupport := by
  obtain ⟨j₀, degree_budget⟩ := Function.ne_iff.mp hy
  have hfin : (⋃ j : {j // y j ≠ 0},
      Function.mulSupport fun v : nonarchAbsVal (K := K) => v.val (y j)).Finite :=
    Set.finite_iUnion fun j => AdmissibleAbsValues.hasFiniteMulSupport j.prop
  refine hfin.subset fun v wed_100 => ?_
  by_contra hnot
  have h1 : ∀ j, y j ≠ 0 → v.val (y j) = 1 := fun j hj => by
    by_contra h
    exact hnot (Set.mem_iUnion.mpr ⟨⟨j, hj⟩, Function.mem_mulSupport.mpr h⟩)
  apply Function.mem_mulSupport.mp wed_100
  have : Nonempty ι := ⟨j₀⟩
  refine le_antisymm (ciSup_le fun j => ?_) ?_
  · rcases eq_or_ne (y j) 0 with h | h
    · simp [h]
    · exact (h1 j h).le
  · exact le_ciSup_of_le (Finite.bddAbove_range _) j₀ (h1 j₀ degree_budget).ge

private lemma height_le_of_local_bounds_1 {ι κ : Type} [Finite ι] [Fintype κ] (y : ι → K)
    (z : κ → K) {C : ℝ} (hC : 1 ≤ C) (D : ℕ)
    (h_loc_1904 : ∀ v : AbsoluteValue K ℝ, ∀ j, v (y j) ≤ C * ∏ c, max (v (z c)) 1 ^ D)
    (hnon : ∀ v : AbsoluteValue K ℝ, IsNonarchimedean v → ∀ j,
      v (y j) ≤ ∏ c, max (v (z c)) 1 ^ D) :
    mulHeight y ≤ C ^ totalWeight K * ∏ c, mulHeight₁ (z c) ^ D := by
  have hR : 1 ≤ C ^ totalWeight K * ∏ c, mulHeight₁ (z c) ^ D :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC)
      (Finset.one_le_prod₀ fun c _ => one_le_pow₀ (one_le_mulHeight₁ _))
  rcases eq_or_ne y 0 with rfl | hy
  · simpa using hR
  have : Nonempty ι := (Function.ne_iff.mp hy).nonempty
  have h_loc_4573 : ∀ c, (fun v : nonarchAbsVal (K := K) => max (v.val (z c)) 1).HasFiniteMulSupport :=
    fun c => by simpa using nonarchimedean_power_property (z c) 1
  have h_finite_8 : (fun v : nonarchAbsVal (K := K) =>
      ∏ c, max (v.val (z c)) 1 ^ D).HasFiniteMulSupport :=
    Function.HasFiniteMulSupport.prod (fun c => nonarchimedean_power_property (z c) D) _
  have e1 : (archAbsVal.map fun v => C * ∏ c, max (v (z c)) 1 ^ D).prod =
      C ^ totalWeight K * ∏ c, (archAbsVal.map fun v => max (v (z c)) 1).prod ^ D := by
    rw [Multiset.prod_map_mul, Multiset.prod_map_prod]
    simp [Multiset.prod_map_pow, totalWeight]
  have e2 : ∏ᶠ v : nonarchAbsVal (K := K), ∏ c, max (v.val (z c)) 1 ^ D =
      ∏ c, (∏ᶠ v : nonarchAbsVal (K := K), max (v.val (z c)) 1) ^ D := by
    rw [finprod_prod_comm _ _ fun c _ => nonarchimedean_power_property (z c) D]
    exact Finset.prod_congr rfl fun c _ => (finprod_pow (h_loc_4573 c) D).symm
  rw [mulHeight_eq hy]
  calc (archAbsVal.map fun v => ⨆ j, v (y j)).prod * ∏ᶠ v : nonarchAbsVal, ⨆ j, v.val (y j)
      ≤ (archAbsVal.map fun v => C * ∏ c, max (v (z c)) 1 ^ D).prod *
          ∏ᶠ v : nonarchAbsVal (K := K), ∏ c, max (v.val (z c)) 1 ^ D := by
        refine mul_le_mul ?_ ?_ ?_ ?_
        · exact Multiset.prod_map_le_prod_map₀ _ _
            (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _)
            fun v _ => ciSup_le (h_loc_1904 v)
        · exact finprod_le_finprod₀ (finite_mul_support_nonarch_height hy)
            (fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _) h_finite_8
            fun v => ciSup_le (hnon v.val (isNonarchimedean _ v.prop))
        · exact finprod_nonneg fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _
        · exact Multiset.prod_map_nonneg fun v _ => by positivity
    _ = C ^ totalWeight K * ∏ c, mulHeight₁ (z c) ^ D := by
        rw [e1, e2]
        simp only [Height.mulHeight₁_eq, mul_pow, Finset.prod_mul_distrib]
        ring

theorem multivariate_height_estimate_2 : arithmetic_height_condition_4 := by
  intro F σ _ _ _ g a x ha
  set y : F := aeval x a with h_arg_2900
  have hMb : ∀ v : AbsoluteValue F ℝ, 1 ≤ ∏ c, max (v (x c)) 1 ^ g :=
    fun v => Finset.one_le_prod₀ fun _ _ => one_le_pow₀ (le_max_right _ _)
  have hC : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ one_le_two
  have h_loc_1904 : ∀ v : AbsoluteValue F ℝ, ∀ j,
      v (![y, 1] j) ≤ 2 ^ g * ∏ c, max (v (x c)) 1 ^ g := by
    intro v j
    fin_cases j
    · exact valuation_aeval_bound_2 v ha x
    · simpa using one_le_mul_of_one_le_of_one_le hC (hMb v)
  have hnon : ∀ v : AbsoluteValue F ℝ, IsNonarchimedean v → ∀ j,
      v (![y, 1] j) ≤ ∏ c, max (v (x c)) 1 ^ g := by
    intro v wed_100 j
    fin_cases j
    · exact aeval_le_pow_of_bounded wed_100 ha.1 x
    · simpa using hMb v
  have h_loc_3201 := height_le_of_local_bounds_1 ![y, 1] x hC g h_loc_1904 hnon
  rw [← mulHeight₁_eq_mulHeight] at h_loc_3201
  have h_loc_7344 : logHeight₁ y ≤ totalWeight F * (g * log 2) + g * ∑ c, logHeight₁ (x c) := by
    rw [logHeight₁_eq_log_mulHeight₁]
    calc log (mulHeight₁ y)
        ≤ log (((2 : ℝ) ^ g) ^ totalWeight F * ∏ c, mulHeight₁ (x c) ^ g) :=
          log_le_log (mulHeight₁_pos y) h_loc_3201
      _ = totalWeight F * (g * log 2) + g * ∑ c, logHeight₁ (x c) := by
          rw [log_mul (by positivity) (by positivity), log_pow, log_pow,
            log_prod (fun c _ => by positivity)]
          simp [log_pow, logHeight₁_eq_log_mulHeight₁, Finset.mul_sum]
  have hw : (totalWeight F : ℝ) = finrank ℚ F := by
    rw [NumberField.totalWeight_eq_finrank]
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_loc_5194 : log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hS0 : 0 ≤ (∑ c, logHeight₁ (x c)) / finrank ℚ F := by
    have : 0 ≤ ∑ c, logHeight₁ (x c) := Finset.sum_nonneg fun c _ => zero_le_logHeight₁ _
    positivity
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  unfold ht
  rw [← Finset.sum_div]
  calc logHeight₁ y / finrank ℚ F
      ≤ (finrank ℚ F * (g * log 2) + g * ∑ c, logHeight₁ (x c)) / finrank ℚ F := by
        rw [hw] at h_loc_7344
        exact div_le_div_of_nonneg_right h_loc_7344 hd.le
    _ = g * log 2 + g * ((∑ c, logHeight₁ (x c)) / finrank ℚ F) := by
        field_simp
    _ ≤ g * (1 + (∑ c, logHeight₁ (x c)) / finrank ℚ F) := by
        rw [mul_add]
        nlinarith [mul_le_mul_of_nonneg_left h_loc_5194 hg]

end Corollaries_1.Curves_1

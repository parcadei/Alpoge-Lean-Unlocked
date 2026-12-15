module
public import P.CommonFormallyEtaleHypersurfaceChart_M18985

@[expose] public section

noncomputable section
namespace w_arith.V.ArithmeticReduction
open NumberField Module

theorem valuation_product_prime_powers {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (q : ℕ)
    (hq : ∀ q' : ℕ, q'.Prime → q' ≠ q → w (q' : F) = 1) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (k : ℕ → ℕ) :
    w ((∏ p ∈ P, p ^ k p : ℕ) : F) = if q ∈ P then w (q : F) ^ k q else 1 := by
  rw [Nat.cast_prod, map_prod]
  simp_rw [Nat.cast_pow, map_pow]
  split_ifs with h
  · rw [Finset.prod_eq_single q]
    · intro p hp eva_108
      rw [hq p (hP p hp) eva_108, one_pow]
    · intro h'
      exact absurd h h'
  · apply Finset.prod_eq_one
    intro p hp
    rw [hq p (hP p hp) (fun e => h (e ▸ hp)), one_pow]

theorem sum_log_primes_le_log_discriminant (F : Type) [Field F] [NumberField F] (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hd : ∀ p ∈ P, (p : ℤ) ∣ discr F) : ∑ p ∈ P, Real.log p ≤ Real.log |(discr F : ℝ)| := by
  have hdvd : (∏ p ∈ P, p) ∣ (discr F).natAbs :=
    Finset.prod_primes_dvd _ (fun p hp => (hP p hp).prime) (fun p hp => Int.natCast_dvd.1 (hd p hp))
  have has_matrix_derivative_at_ratio : (discr F).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (discr_ne_zero F)
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero has_matrix_derivative_at_ratio) hdvd
  have habs : |(discr F : ℝ)| = ((discr F).natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [← Real.log_prod (fun p hp => by exact_mod_cast (hP p hp).ne_zero), habs]
  apply Real.log_le_log (Finset.prod_pos fun p hp => by exact_mod_cast (hP p hp).pos)
  have hle' : ((∏ p ∈ P, p : ℕ) : ℝ) ≤ ((discr F).natAbs : ℝ) := by exact_mod_cast hle
  rwa [Nat.cast_prod] at hle'

theorem absolute_value_reduction_holds : absolute_value_reduction := by
  intro PB F _ _ n A hA hfin hn
  obtain ⟨q, hq, hsum⟩ := PB F
  classical
  have h_ne_zero_861 : (0 : ℝ) < A := by exact_mod_cast hA
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
  set T := hfin.toFinset with hT
  have mem_of_commutator_vanishes : ∀ w, w ∈ T ↔ n w ≠ 0 := fun w => by rw [hT, Set.Finite.mem_toFinset, Function.mem_support]
  have rat_norm_inv_two_le_one : ∀ w : FinitePlace F, (1 : ℝ) < q w := fun w => by exact_mod_cast (hq w).1.one_lt
  have h_loc_6039 : ∀ w : FinitePlace F, Real.log (q w) ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
    fun w => Real.log_le_log (by linarith [rat_norm_inv_two_le_one w]) (by exact_mod_cast (hq w).2.1)
  have hnn : ∀ w, 0 ≤ n w := fun w => by
    rcases hn w with h | h
    · exact h.ge
    · exact (Real.log_pos (rat_norm_inv_two_le_one w)).le.trans ((h_loc_6039 w).trans h)
  have h_le_4945 : ∀ w ∈ T, Real.log (q w) ≤ n w := fun w hw => by
    rcases hn w with h | h
    · exact absurd h ((mem_of_commutator_vanishes w).1 hw)
    · exact (h_loc_6039 w).trans h
  set Q := T.image q with hQ
  have hQp : ∀ p ∈ Q, p.Prime := by
    intro p hp
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hp
    exact (hq w).1
  have h_lt_110 : ∀ p ∈ Q, 0 < Real.log p := fun p hp => Real.log_pos (by exact_mod_cast (hQp p hp).one_lt)
  let quadratic_forms_eq_sum_embeddings : ℕ → ℝ := fun p => ∑ w ∈ T with q w = p, n w
  have h_le_4249 : ∀ p, 0 ≤ quadratic_forms_eq_sum_embeddings p := fun p => Finset.sum_nonneg fun w _ => hnn w
  have h_le_3854 : ∀ w ∈ T, n w ≤ quadratic_forms_eq_sum_embeddings (q w) := fun w hw =>
    Finset.single_le_sum (f := n) (fun w _ => hnn w) (Finset.mem_filter.2 ⟨hw, rfl⟩)
  have h_loc_15213 : ∑ᶠ w, n w = ∑ p ∈ Q, quadratic_forms_eq_sum_embeddings p := by
    rw [finsum_eq_sum n hfin, ← hT]
    exact (Finset.sum_fiberwise_of_maps_to (fun w hw => Finset.mem_image_of_mem q hw) n).symm
  have h_le_6758 : ∀ p ∈ Q, Real.log p ≤ quadratic_forms_eq_sum_embeddings p := by
    intro p hp
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hp
    exact (h_le_4945 w hw).trans (h_le_3854 w hw)
  let ideal_multiplicity_le : ℕ → Prop := fun p : ℕ => (p : ℤ) ∣ discr F ∨ A * Real.log p < quadratic_forms_eq_sum_embeddings p
  let k : ℕ → ℕ := fun p => if ideal_multiplicity_le p then ⌊quadratic_forms_eq_sum_embeddings p / (A * Real.log p)⌋₊ + 1 else 1
  have h_lt_380 : ∀ p, 0 < k p := fun p => by
    simp only [k]
    split_ifs <;> omega
  have h_cont_126 : ∀ p ∈ Q, ideal_multiplicity_le p → (k p : ℝ) * Real.log p ≤ quadratic_forms_eq_sum_embeddings p / A + Real.log p := by
    intro p hp hc
    have hl := h_lt_110 p hp
    have hx : (⌊quadratic_forms_eq_sum_embeddings p / (A * Real.log p)⌋₊ : ℝ) ≤ quadratic_forms_eq_sum_embeddings p / (A * Real.log p) :=
      Nat.floor_le (div_nonneg (h_le_4249 p) (mul_pos h_ne_zero_861 hl).le)
    simp only [k, ite_eq_left hc]
    push_cast
    calc ((⌊quadratic_forms_eq_sum_embeddings p / (A * Real.log p)⌋₊ : ℝ) + 1) * Real.log p ≤ (quadratic_forms_eq_sum_embeddings p / (A * Real.log p) + 1) * Real.log p := by
          gcongr
      _ = quadratic_forms_eq_sum_embeddings p / A + Real.log p := by rw [add_mul, one_mul, div_mul_eq_mul_div, mul_div_mul_right _ _ hl.ne']
  have valuation_condition_of_analytic_hypotheses : ∀ p ∈ Q, (k p : ℝ) * Real.log p ≤ 2 * quadratic_forms_eq_sum_embeddings p := by
    intro p hp
    by_cases hc : ideal_multiplicity_le p
    · have := h_cont_126 p hp hc
      have := div_le_self (h_le_4249 p) hA1
      linarith [h_le_6758 p hp]
    · simp only [k, ite_eq_right hc]
      push_cast
      linarith [h_le_6758 p hp, h_le_4249 p]
  set integral_transform_congruence := Q.filter ideal_multiplicity_le with one_sub_commutes_ad
  have h_mem_1611 : ∀ p ∈ integral_transform_congruence, p.Prime := fun p hp => hQp p (Finset.mem_filter.1 hp).1
  have com_102 := fun w => valuation_product_prime_powers (F := F) w (q w) (hq w).2.2.2.1
  refine ⟨∏ p ∈ Q, p ^ k p, T.filter (fun w => ideal_multiplicity_le (q w)), ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (hQp p hp).ne_zero
  · rw [h_loc_15213, Nat.cast_prod, Real.log_prod (fun p hp => by exact_mod_cast pow_ne_zero _ (hQp p hp).ne_zero),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [Nat.cast_pow, Real.log_pow]
    exact valuation_condition_of_analytic_hypotheses p hp
  · intro w hw
    obtain ⟨h_mem_1890, hc⟩ := Finset.mem_filter.1 hw
    rw [com_102 w Q hQp k, ite_eq_left (Finset.mem_image_of_mem q h_mem_1890)]
    have h0 : 0 < w (q w : F) := FinitePlace.pos_iff.2 (by exact_mod_cast (hq w).1.ne_zero)
    have h1 : w (q w : F) < 1 := (hq w).2.2.1.trans_lt (inv_lt_one_of_one_lt₀ (rat_norm_inv_two_le_one w))
    refine ⟨pow_lt_one₀ h0.le h1 (h_lt_380 (q w)).ne', ?_⟩
    rw [Real.log_pow]
    have has_independent_restrictions : Real.log (q w) ≤ -Real.log (w (q w : F)) := by
      have := Real.log_le_log h0 (hq w).2.2.1
      rw [Real.log_inv] at this
      linarith
    have hlt : quadratic_forms_eq_sum_embeddings (q w) < A * (k (q w) * Real.log (q w)) := by
      have hl := Real.log_pos (rat_norm_inv_two_le_one w)
      have := Nat.lt_floor_add_one (quadratic_forms_eq_sum_embeddings (q w) / (A * Real.log (q w)))
      rw [div_lt_iff₀ (mul_pos h_ne_zero_861 hl)] at this
      simp only [k, ite_eq_left hc]
      push_cast
      calc quadratic_forms_eq_sum_embeddings (q w) < _ := this
        _ = _ := by ring
    have h3 : (k (q w) : ℝ) * Real.log (q w) ≤ -((k (q w) : ℝ) * Real.log (w (q w : F))) := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left has_independent_restrictions (Nat.cast_nonneg _)
    have := mul_le_mul_of_nonneg_left h3 h_ne_zero_861.le
    linarith [h_le_3854 w h_mem_1890]
  · intro w hw
    by_cases h0 : n w = 0
    · exact Or.inl h0
    right
    have h_mem_1890 : w ∈ T := (mem_of_commutator_vanishes w).2 h0
    have hc : ¬ ideal_multiplicity_le (q w) := fun hc => hw (Finset.mem_filter.2 ⟨h_mem_1890, hc⟩)
    have hk : k (q w) = 1 := by simp only [k, ite_eq_right hc]
    simp only [ideal_multiplicity_le, not_or, not_lt] at hc
    rw [com_102 w Q hQp k, ite_eq_left (Finset.mem_image_of_mem q h_mem_1890), hk, pow_one]
    exact ⟨(hq w).2.2.2.2 hc.1,
      (h_le_3854 w h_mem_1890).trans (hc.2.trans (mul_le_mul_of_nonneg_left (h_loc_6039 w) h_ne_zero_861.le))⟩
  · have hm0 : (∏ p ∈ integral_transform_congruence, p ^ k p) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (h_mem_1611 p hp).ne_zero
    have heq : ∀ w ∈ T.filter (fun w => ideal_multiplicity_le (q w)),
        w ((∏ p ∈ Q, p ^ k p : ℕ) : F) = w ((∏ p ∈ integral_transform_congruence, p ^ k p : ℕ) : F) := by
      intro w hw
      obtain ⟨h_mem_1890, hc⟩ := Finset.mem_filter.1 hw
      rw [com_102 w Q hQp k, com_102 w integral_transform_congruence h_mem_1611 k, ite_eq_left (Finset.mem_image_of_mem q h_mem_1890),
        ite_eq_left (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem q h_mem_1890, hc⟩)]
    rw [Finset.sum_congr rfl fun w hw => congrArg (fun x => -Real.log x) (heq w hw)]
    refine (hsum _ _ hm0).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    rw [Nat.cast_prod, Real.log_prod (fun p hp => by exact_mod_cast pow_ne_zero _ (h_mem_1611 p hp).ne_zero)]
    simp_rw [Nat.cast_pow, Real.log_pow]
    have hdisc := sum_log_primes_le_log_discriminant F (integral_transform_congruence.filter fun p : ℕ => (p : ℤ) ∣ discr F)
      (fun p hp => h_mem_1611 p (Finset.mem_filter.1 hp).1) (fun p hp => (Finset.mem_filter.1 hp).2)
    have h_mem_588 : ∑ p ∈ integral_transform_congruence.filter (fun p : ℕ => ¬ (p : ℤ) ∣ discr F), Real.log p ≤ ∑ p ∈ Q, quadratic_forms_eq_sum_embeddings p / A := by
      calc _ ≤ ∑ p ∈ integral_transform_congruence.filter (fun p : ℕ => ¬ (p : ℤ) ∣ discr F), quadratic_forms_eq_sum_embeddings p / A := by
            refine Finset.sum_le_sum fun p hp => ?_
            obtain ⟨hpc, hnd⟩ := Finset.mem_filter.1 hp
            have hlt : A * Real.log p < quadratic_forms_eq_sum_embeddings p := ((Finset.mem_filter.1 hpc).2).resolve_left hnd
            rw [le_div_iff₀ h_ne_zero_861]
            linarith
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
            ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
            fun p _ _ => div_nonneg (h_le_4249 p) h_ne_zero_861.le
    have h_loc_16502 : ∑ p ∈ integral_transform_congruence, quadratic_forms_eq_sum_embeddings p / A ≤ ∑ p ∈ Q, quadratic_forms_eq_sum_embeddings p / A :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ => div_nonneg (h_le_4249 p) h_ne_zero_861.le
    have h_le_4957 : ∑ p ∈ Q, quadratic_forms_eq_sum_embeddings p / A = (∑ᶠ w, n w) / A := by rw [h_loc_15213, Finset.sum_div]
    calc ∑ p ∈ integral_transform_congruence, (k p : ℝ) * Real.log p ≤ ∑ p ∈ integral_transform_congruence, (quadratic_forms_eq_sum_embeddings p / A + Real.log p) :=
          Finset.sum_le_sum fun p hp => h_cont_126 p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2
      _ = ∑ p ∈ integral_transform_congruence, quadratic_forms_eq_sum_embeddings p / A + (∑ p ∈ integral_transform_congruence.filter (fun p : ℕ => (p : ℤ) ∣ discr F), Real.log p +
            ∑ p ∈ integral_transform_congruence.filter (fun p : ℕ => ¬ (p : ℤ) ∣ discr F), Real.log p) := by
          rw [Finset.sum_add_distrib, Finset.sum_filter_add_sum_filter_not]
      _ ≤ 2 * (∑ᶠ w, n w) / A + Real.log |(discr F : ℝ)| := by
          rw [mul_div_assoc]
          linarith

end w_arith.V.ArithmeticReduction

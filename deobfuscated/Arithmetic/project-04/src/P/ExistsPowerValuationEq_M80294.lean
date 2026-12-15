import P.ModelLiftingPrinciples_M96061

namespace w_arith.dyadic_derivation_condition.ValuationExtension_2

open Polynomial

variable {k L : Type} [Field k] [Field L] [Algebra k L]

private theorem exists_distinct_equal_valuations {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation L Γ) (s : Finset ℕ) (f : ℕ → L) (hsum : ∑ i ∈ s, f i = 0)
    (eva_108 : ∃ i ∈ s, f i ≠ 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ v (f i) = v (f j) ∧ f i ≠ 0 := by
  obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image (fun i => v (f i)) (by
    obtain ⟨i, hi, _⟩ := eva_108; exact ⟨i, hi⟩)
  have hg : v (f i₀) ≠ 0 := by
    obtain ⟨i, hi, hfi⟩ := eva_108
    intro h0
    have := hmax i hi
    rw [h0, le_zero_iff, Valuation.zero_iff] at this
    exact hfi this
  by_contra hcon
  push Not at hcon
  have hlt : ∀ j ∈ s.erase i₀, v (f j) < v (f i₀) := by
    intro j hj
    obtain ⟨hji, hjs⟩ := Finset.mem_erase.1 hj
    refine lt_of_le_of_ne (hmax j hjs) ?_
    intro heq
    exact ((Valuation.ne_zero_iff v).1 hg) (hcon i₀ hi₀ j hjs (Ne.symm hji) heq.symm)
  have h_mem_588 : v (∑ j ∈ s.erase i₀, f j) < v (f i₀) := v.map_sum_lt hg hlt
  have log_height_add_le_of_finrank_le : v (f i₀ + ∑ j ∈ s.erase i₀, f j) = v (f i₀) :=
    v.map_add_eq_of_lt_left h_mem_588
  rw [Finset.add_sum_erase s f hi₀, hsum, map_zero] at log_height_add_le_of_finrank_le
  exact hg log_height_add_le_of_finrank_le.symm

private theorem valuation_pow_sub_eq_div_1 {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation L Γ) {y a b : L} (hy : y ≠ 0) (hb : b ≠ 0) {i j : ℕ} (hij : i < j)
    (h : v (a * y ^ i) = v (b * y ^ j)) : v (y ^ (j - i)) = v (a / b) := by
  have hj : y ^ j = y ^ i * y ^ (j - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hij.le]
  have hvb : v b ≠ 0 := (Valuation.ne_zero_iff v).2 hb
  have h_ne_zero_625 : v (y ^ i) ≠ 0 := (Valuation.ne_zero_iff v).2 (pow_ne_zero _ hy)
  rw [hj, map_mul, map_mul, map_mul, ← mul_assoc, mul_comm (v b) (v (y ^ i)), mul_assoc,
    mul_comm (v a), mul_comm (v (y ^ i))] at h
  have h' : v a = v b * v (y ^ (j - i)) := mul_right_cancel₀ h_ne_zero_625 (by
    rw [mul_comm (v a), mul_comm (v b * _)]; simpa [mul_comm, mul_assoc, mul_left_comm] using h)
  rw [map_div₀, h', mul_div_cancel_left₀ _ hvb]

theorem exists_power_valuation_eq {O : ValuationSubring L} {E : IntermediateField k L} {y : L} (hy : y ≠ 0)
    (h_loc_18099 : IsAlgebraic E y) :
    ∃ e : ℕ, 0 < e ∧ ∃ a : L, a ∈ E ∧ a ≠ 0 ∧ O.valuation (y ^ e) = O.valuation a := by
  set P := minpoly E y with hP
  have h_monic_17 : P.Monic := minpoly.monic h_loc_18099.isIntegral
  set f : ℕ → L := fun i => algebraMap E L (P.coeff i) * y ^ i with hf
  have hsum : ∑ i ∈ Finset.range (P.natDegree + 1), f i = 0 := by
    have h0 := minpoly.aeval E y
    rw [aeval_eq_sum_range] at h0
    simpa [hf, Algebra.smul_def] using h0
  have eva_108 : ∃ i ∈ Finset.range (P.natDegree + 1), f i ≠ 0 := by
    refine ⟨P.natDegree, Finset.self_mem_range_succ _, ?_⟩
    simp only [hf, Polynomial.Monic.coeff_natDegree h_monic_17, map_one, one_mul]
    exact pow_ne_zero _ hy
  obtain ⟨i, -, j, -, hij, wed_100, hfi⟩ := exists_distinct_equal_valuations O.valuation _ f hsum eva_108
  have h_loc_7991 : f j ≠ 0 := by
    intro h0
    rw [h0, map_zero, Valuation.zero_iff] at wed_100
    exact hfi wed_100
  have hci : algebraMap E L (P.coeff i) ≠ 0 := left_ne_zero_of_mul hfi
  have hcj : algebraMap E L (P.coeff j) ≠ 0 := left_ne_zero_of_mul h_loc_7991
  have hmem : ∀ m n : ℕ, algebraMap E L (P.coeff m) / algebraMap E L (P.coeff n) ∈ E :=
    fun m n => E.div_mem (P.coeff m).2 (P.coeff n).2
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact ⟨j - i, Nat.sub_pos_of_lt hlt, _, hmem i j, div_ne_zero hci hcj,
      valuation_pow_sub_eq_div_1 O.valuation hy hcj hlt wed_100⟩
  · exact ⟨i - j, Nat.sub_pos_of_lt hlt, _, hmem j i, div_ne_zero hcj hci,
      valuation_pow_sub_eq_div_1 O.valuation hy hci hlt wed_100.symm⟩

end w_arith.dyadic_derivation_condition.ValuationExtension_2

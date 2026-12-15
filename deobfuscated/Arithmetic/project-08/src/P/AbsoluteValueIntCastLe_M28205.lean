module
public import P.SpecializedRootHeightBound_M59607

@[expose] public section

namespace Corollaries_1

open Height Height.AdmissibleAbsValues Real Module MvPolynomial

private noncomputable def exponent_vector_3 {D : ℕ} (k : Fin (D + 1) × Fin (D + 1)) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (k.1 : ℕ) + Finsupp.single 1 (k.2 : ℕ)

private lemma exponent_vector_zero {D : ℕ} (k : Fin (D + 1) × Fin (D + 1)) :
    exponent_vector_3 k 0 = k.1 := by
  simp [exponent_vector_3]

private lemma exponent_vector_one {D : ℕ} (k : Fin (D + 1) × Fin (D + 1)) :
    exponent_vector_3 k 1 = k.2 := by
  simp [exponent_vector_3]

private lemma exponent_vector_injective_1 (D : ℕ) :
    Function.Injective (exponent_vector_3 (D := D)) := by
  intro k k' h
  have h0 := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) h
  have h1 := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 1) h
  simp only [exponent_vector_zero, exponent_vector_one] at h0 h1
  exact Prod.ext (Fin.ext h0) (Fin.ext h1)

private lemma bivariate_eval_eq_double_sum {L : Type*} [Field L] [CharZero L]
    (B : MvPolynomial (Fin 2) ℚ) (D : ℕ) (hB : ∀ i, B.degreeOf i ≤ D) (x y : L) :
    aeval ![x, y] B = ∑ k : Fin (D + 1) × Fin (D + 1),
      algebraMap ℚ L (B.coeff (exponent_vector_3 k)) * (x ^ (k.1 : ℕ) * y ^ (k.2 : ℕ)) := by
  rw [aeval_def, eval₂_eq']
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  let F : (Fin 2 →₀ ℕ) → L := fun d ↦ algebraMap ℚ L (B.coeff d) * (x ^ d 0 * y ^ d 1)
  have hsub : B.support ⊆ Finset.univ.image (exponent_vector_3 (D := D)) := by
    intro d hd
    have h0 : d 0 < D + 1 := Nat.lt_succ_of_le ((monomial_le_degreeOf 0 hd).trans (hB 0))
    have h1 : d 1 < D + 1 := Nat.lt_succ_of_le ((monomial_le_degreeOf 1 hd).trans (hB 1))
    refine Finset.mem_image.mpr ⟨(⟨d 0, h0⟩, ⟨d 1, h1⟩), Finset.mem_univ _, ?_⟩
    ext i
    fin_cases i <;> simp [exponent_vector_3]
  calc ∑ d ∈ B.support, F d = ∑ d ∈ Finset.univ.image (exponent_vector_3 (D := D)), F d :=
        Finset.sum_subset hsub fun d _ hd ↦ by simp [F, notMem_support_iff.mp hd]
    _ = ∑ k : Fin (D + 1) × Fin (D + 1), F (exponent_vector_3 k) :=
        Finset.sum_image fun k _ k' _ h ↦ exponent_vector_injective_1 D h
    _ = _ := by simp [F, exponent_vector_zero, exponent_vector_one]

private lemma absolute_value_int_cast_le_2 {L : Type*} [Field L] (v : AbsoluteValue L ℝ) (z : ℤ) :
    v (z : L) ≤ |(z : ℝ)| := by
  have hn : ∀ n : ℕ, v (n : L) ≤ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      calc v ((n : L) + 1) ≤ v (n : L) + v 1 := v.add_le _ _
        _ ≤ n + 1 := by rw [map_one]; linarith
  rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
  · simpa using hn n
  · simpa using hn n

private lemma log_height_powers_le {K : Type*} [Field K] [AdmissibleAbsValues K] (x : K)
    (D : ℕ) : logHeight (fun i : Fin (D + 1) ↦ x ^ (i : ℕ)) ≤ D * logHeight₁ x := by
  have hx : ∀ _ : Fin D, (![x, 1] : Fin 2 → K) ≠ 0 := fun _ ↦ by simp
  have htable := logHeight_fun_prod_eq (x := fun _ : Fin D ↦ (![x, 1] : Fin 2 → K)) hx
  let f : Fin (D + 1) → Fin D → Fin 2 := fun i a ↦ if (a : ℕ) < i then 0 else 1
  have hcard : ∀ i : Fin (D + 1), (Finset.univ.filter fun a : Fin D ↦ (a : ℕ) < i).card = i := by
    intro i
    have hi : (i : ℕ) ≤ D := Nat.lt_succ_iff.mp i.isLt
    rw [show (Finset.univ.filter fun a : Fin D ↦ (a : ℕ) < i) =
        (Finset.univ : Finset (Fin i)).map (Fin.castLEEmb hi) by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro ha
        exact ⟨⟨a, ha⟩, rfl⟩
      · rintro ⟨b, rfl⟩
        exact b.isLt]
    simp
  have hf : (fun i : Fin (D + 1) ↦ x ^ (i : ℕ)) =
      (fun I : Fin D → Fin 2 ↦ ∏ a, (![x, 1] : Fin 2 → K) (I a)) ∘ f := by
    funext i
    simp only [Function.comp, f]
    have com_102 : ∀ a : Fin D, (![x, 1] : Fin 2 → K) (if (a : ℕ) < i then 0 else 1) =
        if (a : ℕ) < i then x else 1 := fun a ↦ by split_ifs <;> simp
    simp only [com_102, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hcard]
  rw [hf]
  calc _ ≤ _ := logHeight_comp_le _ _
    _ = _ := by
      rw [htable, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        logHeight₁_eq_logHeight]

private lemma archimedean_height_estimate {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*}
    [Finite ι] [Nonempty ι] (a : ι → K) (ha : a ≠ 0) (H : ℝ) (hH : 1 ≤ H)
    (h_loc_1904 : ∀ v ∈ archAbsVal (K := K), ∀ i, v (a i) ≤ H)
    (hnon : ∀ v ∈ nonarchAbsVal (K := K), ∀ i, v (a i) ≤ 1) :
    logHeight a ≤ totalWeight K * log H := by
  have hm : mulHeight a ≤ H ^ totalWeight K := by
    rw [mulHeight_eq ha]
    have h_loc_22083 : (archAbsVal.map fun v ↦ ⨆ i, v (a i)).prod ≤ H ^ totalWeight K := by
      rw [← Multiset.prod_replicate, totalWeight, ← Multiset.map_const']
      exact Multiset.prod_map_le_prod_map₀ _ _
        (fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v _) fun v wed_100 ↦ ciSup_le (h_loc_1904 v wed_100)
    have h_loc_21017 : ∏ᶠ v : nonarchAbsVal, ⨆ i, v.val (a i) ≤ 1 := by
      rcases (Function.mulSupport fun v : (nonarchAbsVal : Set (AbsoluteValue K ℝ)) ↦
          ⨆ i, v.val (a i)).finite_or_infinite with hf | hf
      · rw [finprod_eq_prod _ hf]
        exact Finset.prod_le_one₀ (fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _)
          fun v _ ↦ ciSup_le (hnon v.val v.prop)
      · rw [finprod_of_infinite_mulSupport hf]
    calc _ ≤ H ^ totalWeight K * 1 := mul_le_mul h_loc_22083 h_loc_21017
          (finprod_nonneg fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _) (by positivity)
      _ = _ := mul_one _
  rw [logHeight_eq_log_mulHeight, ← Real.log_pow]
  exact Real.log_le_log (mulHeight_pos a) hm

theorem bivariate_height_le : bivariate_height_bound := by
  intro L _ _ B D H x y hH hB hcoeff
  let A : Fin 2 × (Fin (D + 1) × Fin (D + 1)) → L := fun jacobian_matrix_identity ↦
    if jacobian_matrix_identity.1 = 0 then algebraMap ℚ L (B.coeff (exponent_vector_3 jacobian_matrix_identity.2))
    else if jacobian_matrix_identity.2 = 0 then 1 else 0
  let m : Fin (D + 1) × Fin (D + 1) → L := fun k ↦ x ^ (k.1 : ℕ) * y ^ (k.2 : ℕ)
  have coefficient_linear_map_3 : (![aeval ![x, y] B, 1] : Fin 2 → L) = fun j ↦ ∑ k, A (j, k) * m k := by
    funext j
    fin_cases j
    · simp [A, m, bivariate_eval_eq_double_sum B D hB x y]
    · simp [A, m]
  have h_loc_3471 := logHeight_linearMap_apply_le A m
  rw [← coefficient_linear_map_3, ← logHeight₁_eq_logHeight] at h_loc_3471
  have h_ne_zero_861 : A ≠ 0 := Function.ne_iff.mpr ⟨(1, 0), by simp [A]⟩
  have hA : logHeight A ≤ totalWeight L * log H := by
    refine archimedean_height_estimate A h_ne_zero_861 H hH (fun v _ jacobian_matrix_identity ↦ ?_) fun v wed_100 jacobian_matrix_identity ↦ ?_
    · obtain ⟨z, hz, h_mem_2001⟩ := hcoeff (exponent_vector_3 jacobian_matrix_identity.2)
      simp only [A]
      split_ifs
      · rw [hz, map_intCast]
        exact (absolute_value_int_cast_le_2 v z).trans h_mem_2001
      · rw [map_one]
        exact hH
      · rw [map_zero]
        linarith
    · obtain ⟨z, hz, -⟩ := hcoeff (exponent_vector_3 jacobian_matrix_identity.2)
      simp only [A]
      split_ifs
      · rw [hz, map_intCast]
        exact (isNonarchimedean v wed_100).apply_intCast_le_one (by simp) (map_one v)
          (fun a ↦ map_neg_eq_map v a) (n := z)
      · rw [map_one]
      · rw [map_zero]
        exact zero_le_one
  have hu : ∀ z : L, (fun i : Fin (D + 1) ↦ z ^ (i : ℕ)) ≠ 0 :=
    fun z ↦ Function.ne_iff.mpr ⟨0, by simp⟩
  have hm : logHeight m = logHeight (fun i : Fin (D + 1) ↦ x ^ (i : ℕ)) +
      logHeight (fun i : Fin (D + 1) ↦ y ^ (i : ℕ)) := logHeight_fun_mul_eq (hu x) (hu y)
  have hcard : (Nat.card (Fin (D + 1) × Fin (D + 1)) : ℝ) = ((D : ℝ) + 1) * ((D : ℝ) + 1) := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin]
    push_cast
    ring
  rw [hcard, Real.log_mul (by positivity) (by positivity), hm] at h_loc_3471
  have hpx := log_height_powers_le x D
  have hpy := log_height_powers_le y D
  have hlo_166 : (totalWeight L : ℝ) = finrank ℚ L := by
    exact_mod_cast NumberField.totalWeight_eq_finrank L
  rw [hlo_166] at h_loc_3471 hA
  have hn : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  change logHeight₁ (aeval ![x, y] B) / finrank ℚ L ≤ log H + 2 * log (D + 1) +
    D * (logHeight₁ x / finrank ℚ L + logHeight₁ y / finrank ℚ L)
  rw [div_le_iff₀ hn]
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (log H + 2 * log (D + 1) +
      D * (logHeight₁ x / finrank ℚ L + logHeight₁ y / finrank ℚ L)) * finrank ℚ L =
      finrank ℚ L * (log H + 2 * log (D + 1)) + D * logHeight₁ x + D * logHeight₁ y := by
    field_simp
    ring
  rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
  linear_combination h_loc_3471 + hA + hpx + hpy

end Corollaries_1

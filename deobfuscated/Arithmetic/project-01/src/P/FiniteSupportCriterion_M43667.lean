import P.ExistsGluedResidueData_M36312

namespace w_arith.AllDegreesForm_1

open Finset

private lemma mem_degree_window_iff_1 {r m : ℕ} {μ : Fin r →₀ ℕ} :
    μ ∈ witt_root_ceiling_bounds r m ↔ 1 ≤ μ.degree ∧ μ.degree < m := by
  simp only [witt_root_ceiling_bounds, mem_biUnion, mem_Ico, mem_finsuppAntidiag, subset_univ, and_true]
  constructor
  · rintro ⟨k, hk, hμ⟩
    have hd : μ.degree = k := (Finsupp.degree_eq_sum μ).trans hμ
    rw [hd]
    exact hk
  · intro h
    exact ⟨μ.degree, h, (Finsupp.degree_eq_sum μ).symm⟩

private lemma coeff_le_degree_of_nonneg {r : ℕ} (μ : Fin r →₀ ℕ) (i : Fin r) : μ i ≤ μ.degree := by
  rw [Finsupp.degree_eq_sum]
  exact single_le_sum (fun j _ => Nat.zero_le (μ j)) (mem_univ i)

private lemma mul_add_lt_mul_add {x x' c c' B : ℕ} (hx : x < x') (hc : c < B) :
    x * B + c < x' * B + c' :=
  calc x * B + c < x * B + B := by omega
    _ = (x + 1) * B := by ring
    _ ≤ x' * B := Nat.mul_le_mul_right B hx
    _ ≤ x' * B + c' := Nat.le_add_right _ _

private def shifted_multiindex_weight {r : ℕ} (m : ℕ) (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : ℕ :=
  ((m - (μ.degree - μ i₁)) * (m + 1) + (m - μ i₂)) * (m + 1) + μ i₁

private lemma index_weight_lt_of_transfer {r m : ℕ} {i₁ i₂ : Fin r} {μ ν : Fin r →₀ ℕ} (hμ : μ ∈ witt_root_ceiling_bounds r m)
    (hν : ν ∈ witt_root_ceiling_bounds r m) (h : ArithmeticProductHypotheses i₁ i₂ ν μ) : shifted_multiindex_weight m i₁ i₂ ν < shifted_multiindex_weight m i₁ i₂ μ := by
  have hμm := (mem_degree_window_iff_1.1 hμ).2
  have h_mem_876 := (mem_degree_window_iff_1.1 hν).2
  have hμ₁ := coeff_le_degree_of_nonneg μ i₁
  have hμ₂ := coeff_le_degree_of_nonneg μ i₂
  have hν₁ := coeff_le_degree_of_nonneg ν i₁
  have hν₂ := coeff_le_degree_of_nonneg ν i₂
  unfold shifted_multiindex_weight
  rcases h with (h | ⟨h₁, h₂⟩) | ⟨h₁, h₂, h₃⟩
  · exact mul_add_lt_mul_add (mul_add_lt_mul_add (by omega) (by omega)) (by omega)
  · rw [h₁]
    exact mul_add_lt_mul_add (by omega) (by omega)
  · rw [h₁, h₂]
    omega

private def transfer_multiindex {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : Fin r →₀ ℕ :=
  Finsupp.equivMapDomain (Equiv.swap i₁ i₂) μ

private lemma swap_exponents_apply {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) (j : Fin r) :
    transfer_multiindex i₁ i₂ μ j = μ (Equiv.swap i₁ i₂ j) := by
  simp [transfer_multiindex, Finsupp.equivMapDomain_apply]

private lemma degree_swap_exponents {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) :
    (transfer_multiindex i₁ i₂ μ).degree = μ.degree := by
  simp only [Finsupp.degree_eq_sum, swap_exponents_apply]
  exact Equiv.sum_comp (Equiv.swap i₁ i₂) (fun j => μ j)

private lemma swap_exponents_involutive {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) :
    transfer_multiindex i₁ i₂ (transfer_multiindex i₁ i₂ μ) = μ := by
  ext j
  simp [swap_exponents_apply]

private def bounded_exponent_vectors (r k : ℕ) : Finset (Fin r →₀ ℕ) :=
  (range (k + 1)).biUnion fun j => finsuppAntidiag univ j

private lemma mem_degree_finset_iff {r k : ℕ} {μ : Fin r →₀ ℕ} :
    μ ∈ bounded_exponent_vectors r k ↔ μ.degree ≤ k := by
  simp only [bounded_exponent_vectors, mem_biUnion, mem_range, mem_finsuppAntidiag, subset_univ, and_true]
  constructor
  · rintro ⟨j, hj, hμ⟩
    have hd : μ.degree = j := (Finsupp.degree_eq_sum μ).trans hμ
    omega
  · intro h
    exact ⟨μ.degree, by omega, (Finsupp.degree_eq_sum μ).symm⟩

private lemma card_multiindices_le_2 (r k : ℕ) : (bounded_exponent_vectors r k).card ≤ (r + 1) ^ k := by
  induction k with
  | zero =>
    have hsub : bounded_exponent_vectors r 0 ⊆ {0} := by
      intro μ hμ
      rw [mem_degree_finset_iff, Finsupp.degree_eq_sum, Nat.le_zero, sum_eq_zero_iff] at hμ
      rw [mem_singleton]
      ext j
      simpa using hμ j (mem_univ j)
    simpa using card_le_card hsub
  | succ k ih =>
    have hsub : bounded_exponent_vectors r (k + 1) ⊆ ((univ : Finset (Option (Fin r))) ×ˢ bounded_exponent_vectors r k).image
        fun p => p.2 + p.1.elim 0 fun i => Finsupp.single i 1 := by
      intro μ hμ
      rw [mem_degree_finset_iff] at hμ
      rw [mem_image]
      by_cases hk : μ.degree ≤ k
      · exact ⟨(none, μ), mem_product.2 ⟨mem_univ _, mem_degree_finset_iff.2 hk⟩, by simp⟩
      · have eva_108 : ∃ i, μ i ≠ 0 := by
          by_contra szp_100
          simp only [not_exists, not_not] at szp_100
          rw [Finsupp.degree_eq_sum, sum_eq_zero fun i _ => szp_100 i] at hk
          omega
        obtain ⟨i, hi⟩ := eva_108
        have hle : Finsupp.single i 1 ≤ μ := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi)
        have log_height_add_le_of_finrank_le : μ - Finsupp.single i 1 + Finsupp.single i 1 = μ := tsub_add_cancel_of_le hle
        have exists_weighted_homogeneous_monic_relation : (μ - Finsupp.single i 1).degree + 1 = μ.degree := by
          conv_rhs => rw [← log_height_add_le_of_finrank_le]
          rw [map_add, Finsupp.degree_single]
        have hν : μ - Finsupp.single i 1 ∈ bounded_exponent_vectors r k := mem_degree_finset_iff.2 (by omega)
        refine ⟨(some i, μ - Finsupp.single i 1), mem_product.2 ⟨mem_univ _, hν⟩, ?_⟩
        simpa using log_height_add_le_of_finrank_le
    calc (bounded_exponent_vectors r (k + 1)).card ≤ _ := card_le_card hsub
      _ ≤ _ := card_image_le
      _ = (r + 1) * (bounded_exponent_vectors r k).card := by simp [card_product]
      _ ≤ (r + 1) * (r + 1) ^ k := Nat.mul_le_mul_left _ ih
      _ = (r + 1) ^ (k + 1) := by ring

private lemma eq_single_of_degree_eq_apply {r : ℕ} {i₁ : Fin r} {μ : Fin r →₀ ℕ}
    (h : μ.degree = μ i₁) : μ = Finsupp.single i₁ (μ i₁) := by
  rw [Finsupp.degree_eq_sum, ← add_sum_erase _ _ (mem_univ i₁)] at h
  have hz := sum_eq_zero_iff.1 (show ∑ j ∈ univ.erase i₁, μ j = 0 by omega)
  ext j
  by_cases hj : j = i₁
  · subst hj
    simp
  · rw [Finsupp.single_eq_of_ne hj]
    exact hz j (mem_erase.2 ⟨hj, mem_univ j⟩)

theorem finite_support_criterion : arithmetic_mv_polynomial_condition := by
  intro r m i₁ i₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · classical
    let E := witt_root_ceiling_bounds r m
    let code : (Fin r →₀ ℕ) → ℕ := fun μ => if h : μ ∈ E then (E.equivFin ⟨μ, h⟩ : ℕ) else 0
    have h_loc_4981 : ∀ μ ∈ E, code μ < E.card := by
      intro μ hμ
      simp only [code, hμ, ↓reduceDIte]
      exact (E.equivFin ⟨μ, hμ⟩).isLt
    refine ⟨fun μ => shifted_multiindex_weight m i₁ i₂ μ * E.card + code μ, ?_, ?_⟩
    · intro μ hμ ν hν h
      have hlo_102 : shifted_multiindex_weight m i₁ i₂ μ = shifted_multiindex_weight m i₁ i₂ ν := by
        rcases lt_trichotomy (shifted_multiindex_weight m i₁ i₂ μ) (shifted_multiindex_weight m i₁ i₂ ν) with hlt | heq | hgt
        · exact absurd h (ne_of_lt (mul_add_lt_mul_add hlt (h_loc_4981 μ hμ)))
        · exact heq
        · exact absurd h (ne_of_gt (mul_add_lt_mul_add hgt (h_loc_4981 ν hν)))
      have hc : code μ = code ν := by
        simp only [hlo_102] at h
        omega
      simp only [code, show μ ∈ E from hμ, show ν ∈ E from hν, ↓reduceDIte] at hc
      have := E.equivFin.injective (Fin.ext hc)
      exact congrArg Subtype.val this
    · intro μ hμ ν hν h
      exact mul_add_lt_mul_add (index_weight_lt_of_transfer hμ hν h) (h_loc_4981 ν hν)
  · simp only [mul_sub, sum_sub_distrib, sub_eq_zero]
    refine sum_nbij' (transfer_multiindex i₁ i₂) (transfer_multiindex i₁ i₂) ?_ ?_ ?_ ?_ ?_
    · intro μ hμ
      rw [mem_degree_window_iff_1, degree_swap_exponents]
      exact mem_degree_window_iff_1.1 hμ
    · intro μ hμ
      rw [mem_degree_window_iff_1, degree_swap_exponents]
      exact mem_degree_window_iff_1.1 hμ
    · intro μ _
      exact swap_exponents_involutive i₁ i₂ μ
    · intro μ _
      exact swap_exponents_involutive i₁ i₂ μ
    · intro μ _
      rw [degree_swap_exponents, swap_exponents_apply, Equiv.swap_apply_right]
  · calc (witt_root_ceiling_bounds r m).card ≤ (bounded_exponent_vectors r m).card := by
          refine card_le_card fun μ hμ => mem_degree_finset_iff.2 ?_
          exact (mem_degree_window_iff_1.1 hμ).2.le
      _ ≤ (r + 1) ^ m := card_multiindices_le_2 r m
  · have hsub : (witt_root_ceiling_bounds r m).filter (fun μ => μ.degree = μ i₁) ⊆
        (Ico 1 m).image fun k => Finsupp.single i₁ k := by
      intro μ hμ
      rw [mem_filter] at hμ
      obtain ⟨h_le_3748, exists_weighted_homogeneous_monic_relation⟩ := hμ
      rw [mem_image]
      refine ⟨μ i₁, ?_, (eq_single_of_degree_eq_apply exists_weighted_homogeneous_monic_relation).symm⟩
      rw [mem_Ico, ← exists_weighted_homogeneous_monic_relation]
      exact mem_degree_window_iff_1.1 h_le_3748
    calc _ ≤ _ := card_le_card hsub
      _ ≤ (Ico 1 m).card := card_image_le
      _ ≤ m := by simp

theorem witt_index_rank_and_card_bounds : arithmetic_mv_polynomial_condition := finite_support_criterion

end w_arith.AllDegreesForm_1

import P.PairCostLeOfMinimal_M38676

set_option autoImplicit false

noncomputable section
namespace NumberFieldPolynomials_1.SchemeSetting_1
open Finset Real

variable {K : Type} [Field K] {r m : ℕ}

def product_expansion_of_local_factors (y : Fin (m + 3) → K) (i : Fin (m + 3)) : K := (y i - y 1) * (y 2 - y 0) / ((y i - y 0) * (y 2 - y 1))

def exists_embedding_transcendental_image (k : Fin m) : Fin (m + 3) := k.succ.succ.succ

def paired_coordinate_value_3 (y : Fin (m + 3) → K) (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) : K := ∏ k, (y (τ (.inl k)) - y (τ (.inr k)))

def paired_coordinate_value (y : Fin (m + 3) → K) (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) : K :=
  (∏ i, ∏ j ∈ Ioi i, (y (τ (.inl j)) - y (τ (.inl i)))) * ∏ i, ∏ j ∈ Ioi i, (y (τ (.inr j)) - y (τ (.inr i)))

def eval_weighted_homogeneous_scale (y : Fin (m + 3) → K) : K := (y 2 - y 0) * (y 1 - y 0) / (y 2 - y 1)

def weighted_norm_mul_le (y : Fin (m + 3) → K) : K := eval_weighted_homogeneous_scale y ^ (m + 1) / (∏ k : Fin (m + 2), (y k.succ - y 0)) ^ 2

theorem fin_ne_zero : (2 : Fin (m + 3)) ≠ 0 := Fin.succ_ne_zero (1 : Fin (m + 2))
theorem fin_one_ne_zero_1 : (1 : Fin (m + 3)) ≠ 0 := Fin.succ_ne_zero (0 : Fin (m + 2))
theorem fin_two_ne_one : (2 : Fin (m + 3)) ≠ 1 := fun h =>
  Fin.succ_ne_zero (0 : Fin (m + 1)) (Fin.succ_injective _ h)
theorem one_lt_embedding_parameter (k : Fin m) : 1 < exists_embedding_transcendental_image k := by
  rw [Fin.lt_def]; simp [exists_embedding_transcendental_image]

variable {y : Fin (m + 3) → K} (hy : Function.Injective y)
include hy

theorem sub_ne_zero_of_distinct_indices {i j : Fin (m + 3)} (h : i ≠ j) : y i - y j ≠ 0 := sub_ne_zero.2 (hy.ne h)

theorem weighted_scale_ne_zero : eval_weighted_homogeneous_scale y ≠ 0 :=
  div_ne_zero (mul_ne_zero (sub_ne_zero_of_distinct_indices hy fin_ne_zero) (sub_ne_zero_of_distinct_indices hy fin_one_ne_zero_1)) (sub_ne_zero_of_distinct_indices hy fin_two_ne_one)

theorem weighted_norm_ne_zero : weighted_norm_mul_le y ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (weighted_scale_ne_zero hy)) (pow_ne_zero _ (prod_ne_zero_iff.2 fun k _ => sub_ne_zero_of_distinct_indices hy k.succ_ne_zero))

theorem normalized_coordinate_sub {i j : Fin (m + 3)} (hi : i ≠ 0) (hj : j ≠ 0) :
    product_expansion_of_local_factors y i - product_expansion_of_local_factors y j = eval_weighted_homogeneous_scale y * (y i - y j) / ((y i - y 0) * (y j - y 0)) := by
  have h1 := sub_ne_zero_of_distinct_indices hy hi
  have h2 := sub_ne_zero_of_distinct_indices hy hj
  have h3 := sub_ne_zero_of_distinct_indices hy fin_two_ne_one
  rw [product_expansion_of_local_factors, product_expansion_of_local_factors, eval_weighted_homogeneous_scale]
  field_simp
  ring

theorem local_factor_sub_ne_zero {i j : Fin (m + 3)} (hi : i ≠ 0) (hj : j ≠ 0) (h : i ≠ j) : product_expansion_of_local_factors y i - product_expansion_of_local_factors y j ≠ 0 := by
  rw [normalized_coordinate_sub hy hi hj]
  exact div_ne_zero (mul_ne_zero (weighted_scale_ne_zero hy) (sub_ne_zero_of_distinct_indices hy h)) (mul_ne_zero (sub_ne_zero_of_distinct_indices hy hi) (sub_ne_zero_of_distinct_indices hy hj))

omit hy in
theorem local_factor_expansion_zero : product_expansion_of_local_factors y 0 = 0 := by simp [product_expansion_of_local_factors]

omit hy in
theorem local_factor_expansion_one : product_expansion_of_local_factors y 1 = 0 := by simp [product_expansion_of_local_factors]

theorem local_factor_expansion_two : product_expansion_of_local_factors y 2 = 1 := by
  rw [product_expansion_of_local_factors, mul_comm]
  exact div_self (mul_ne_zero (sub_ne_zero_of_distinct_indices hy fin_ne_zero) (sub_ne_zero_of_distinct_indices hy fin_two_ne_one))

theorem exists_nonzero_gradient_term (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) (k : Fin r) : y (τ (.inl k)) - y (τ (.inr k)) ≠ 0 :=
  sub_ne_zero_of_distinct_indices hy (τ.injective.ne Sum.inl_ne_inr)

theorem paired_coordinate_value_ne_zero (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) : paired_coordinate_value_3 y τ ≠ 0 := prod_ne_zero_iff.2 fun k _ => exists_nonzero_gradient_term hy τ k

theorem reindexed_difference_ne_zero (f : Fin r → Fin (m + 3)) (hf : Function.Injective f) (i : Fin r) :
    ∀ j ∈ Ioi i, y (f j) - y (f i) ≠ 0 := fun _ hj => sub_ne_zero_of_distinct_indices hy (hf.ne (mem_Ioi.1 hj).ne')

theorem paired_factor_ne_zero (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) : paired_coordinate_value y τ ≠ 0 :=
  mul_ne_zero (prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 (reindexed_difference_ne_zero hy _ (τ.injective.comp Sum.inl_injective) i))
    (prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 (reindexed_difference_ne_zero hy _ (τ.injective.comp Sum.inr_injective) i))

theorem log_vandermonde_eq_sum (v : AbsoluteValue K ℝ) (f : Fin r → Fin (m + 3)) (hf : Function.Injective f) :
    log (v (∏ i, ∏ j ∈ Ioi i, (y (f j) - y (f i)))) = ∑ i, ∑ j ∈ Ioi i, log (v (y (f j) - y (f i))) := by
  rw [map_prod, log_prod fun i _ => v.ne_zero (prod_ne_zero_iff.2 (reindexed_difference_ne_zero hy f hf i))]
  refine sum_congr rfl fun i _ => ?_
  rw [map_prod, log_prod fun j hj => v.ne_zero (reindexed_difference_ne_zero hy f hf i j hj)]

theorem paired_edge_weight_eq_log_add (v : AbsoluteValue K ℝ) {D : Fin (m + 3) → Fin (m + 3) → ℝ} {μ : Fin (m + 3) → ℝ}
    (hD : ∀ i j, i ≠ j → D i j = log (v (y i - y j)) + (μ i + μ j)) (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) :
    paired_edge_weight τ D = log (v (paired_coordinate_value_3 y τ)) + ∑ i, μ i ∧ paired_index_sum τ D = log (v (paired_coordinate_value y τ)) + (r - 1) * ∑ i, μ i := by
  have hl := τ.injective.comp Sum.inl_injective
  have hr := τ.injective.comp Sum.inr_injective
  have row : ∀ f : Fin r → Fin (m + 3), Function.Injective f → ∑ i, ∑ j ∈ Ioi i, D (f j) (f i) =
      ∑ i, ∑ j ∈ Ioi i, log (v (y (f j) - y (f i))) + ∑ i, ∑ j ∈ Ioi i, (μ (f j) + μ (f i)) := fun f hf => by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j hj => hD _ _ (hf.ne (mem_Ioi.1 hj).ne')
  constructor
  · rw [← paired_weight_eq_sum τ, paired_coordinate_value_3, map_prod, log_prod fun k _ => v.ne_zero (exists_nonzero_gradient_term hy τ k), paired_edge_weight, paired_edge_weight,
      ← sum_add_distrib]
    exact sum_congr rfl fun k _ => hD _ _ (τ.injective.ne Sum.inl_ne_inr)
  · have h := paired_factor_ne_zero hy τ
    rw [paired_coordinate_value] at h
    rw [← paired_sum_add τ, paired_coordinate_value, map_mul, log_mul (v.ne_zero (left_ne_zero_of_mul h)) (v.ne_zero (right_ne_zero_of_mul h)),
      log_vandermonde_eq_sum hy v (fun k => τ (.inl k)) hl, log_vandermonde_eq_sum hy v (fun k => τ (.inr k)) hr, paired_index_sum, paired_index_sum,
      row (fun k => τ (.inl k)) hl, row (fun k => τ (.inr k)) hr]
    ring

theorem exists_reindexed_absolute_value_bound (hr : 5 ≤ r) (τ₁ : Fin r ⊕ Fin r ≃ Fin (m + 3)) (v : AbsoluteValue K ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (wed_100 : ∀ a b, v (a + b) ≤ exp κ * max (v a) (v b)) :
    ∃ (p : Fin m → Fin (m + 3)) (τ₀ : Fin r ⊕ Fin r ≃ Fin (m + 3)), (∀ k, p k ≠ 0 ∧ p k < exists_embedding_transcendental_image k) ∧
      ∀ (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) (c : ℝ),
        (c ≤ 0 ∨ ∃ k, c ≤ |log (v (product_expansion_of_local_factors y (exists_embedding_transcendental_image k) - product_expansion_of_local_factors y (p k)))|) →
        (r - 1) * (log (v (paired_coordinate_value_3 y τ)) + ∑ k, log (v (product_expansion_of_local_factors y (exists_embedding_transcendental_image k) - product_expansion_of_local_factors y (p k))) + c) ≤
          3 * log (v (paired_coordinate_value y τ₀)) + (r - 1) * log (v (weighted_norm_mul_le y)) + 32 * r ^ 4 * κ := by
  classical
  set L : Fin (m + 3) → Fin (m + 3) → ℝ := fun i j => log (v (product_expansion_of_local_factors y i - product_expansion_of_local_factors y j)) with hL
  obtain ⟨Λ₀, h_le_7423⟩ := Finite.exists_le fun q : Fin (m + 3) × Fin (m + 3) => |L q.1 q.2|
  obtain ⟨Λ, h_le_3902, hΛ⟩ : ∃ Λ : ℝ, 0 < Λ ∧ ∀ i j, -Λ < L i j ∧ L i j < Λ :=
    ⟨Λ₀ + 1, by linarith [h_le_7423 (0, 0), abs_nonneg (L 0 0)], fun i j => abs_lt.1 (by linarith [h_le_7423 (i, j)])⟩
  obtain ⟨D, hD0, hD1, analytic_norm_bound_eq⟩ : ∃ D : Fin (m + 3) → Fin (m + 3) → ℝ, (∀ i, D i i = -Λ) ∧
      (∀ i j, i ≠ j → i = 0 ∨ j = 0 → D i j = Λ) ∧ ∀ i j, i ≠ j → i ≠ 0 → j ≠ 0 → D i j = L i j :=
    ⟨fun i j => if i = j then -Λ else if i = 0 ∨ j = 0 then Λ else L i j, fun i => if_pos rfl,
      fun i j h h' => (if_neg h).trans (if_pos h'), fun i j h h1 h2 => (if_neg h).trans (if_neg (by tauto))⟩
  have hb : ∀ i j, -Λ ≤ D i j ∧ D i j ≤ Λ := fun i j => by
    by_cases h : i = j
    · rw [h, hD0]; constructor <;> linarith
    · by_cases h' : i = 0 ∨ j = 0
      · rw [hD1 i j h h']; constructor <;> linarith
      · rw [analytic_norm_bound_eq i j h (by tauto) (by tauto)]; exact ⟨(hΛ i j).1.le, (hΛ i j).2.le⟩
  set μ : Fin (m + 3) → ℝ := fun i =>
    if i = 0 then Λ - log (v (eval_weighted_homogeneous_scale y)) / 2 else log (v (eval_weighted_homogeneous_scale y)) / 2 - log (v (y i - y 0)) with hμ
  have hD : ∀ i j, i ≠ j → D i j = log (v (y i - y j)) + (μ i + μ j) := fun i j h => by
    by_cases hi : i = 0
    · rw [hD1 i j h (.inl hi)]
      subst hi
      simp only [hμ, if_neg h.symm, if_true, v.map_sub (y 0)]
      ring
    · by_cases hj : j = 0
      · rw [hD1 i j h (.inr hj)]
        subst hj
        simp only [hμ, if_neg hi, if_true]
        ring
      · have h1 := v.ne_zero (weighted_scale_ne_zero hy)
        have h2 := v.ne_zero (sub_ne_zero_of_distinct_indices hy h)
        have h3 := v.ne_zero (sub_ne_zero_of_distinct_indices hy hi)
        have h4 := v.ne_zero (sub_ne_zero_of_distinct_indices hy hj)
        rw [analytic_norm_bound_eq i j h hi hj]
        simp only [hL, hμ, if_neg hi, if_neg hj]
        rw [normalized_coordinate_sub hy hi hj, map_div₀, map_mul, map_mul, log_div (mul_ne_zero h1 h2) (mul_ne_zero h3 h4),
          log_mul h1 h2, log_mul h3 h4]
        ring
  have symm : ∀ i j, D i j = D j i := fun i j => by
    by_cases h : i = j
    · rw [h]
    · rw [hD i j h, hD j i (Ne.symm h), v.map_sub, add_comm (μ i)]
  have exists_adic_ultraproduct_field : ∀ i j k, D i k ≤ max (D i j) (D j k) + κ := fun i j k => by
    have m1 := le_max_left (D i j) (D j k)
    have dot_product_singleton_words := le_max_right (D i j) (D j k)
    by_cases hik : i = k
    · rw [show D i k = -Λ by rw [hik, hD0]]; linarith [(hb i j).1]
    by_cases hij : i = j
    · rw [show D i k = D j k by rw [hij]]; linarith
    by_cases hjk : j = k
    · rw [show D i k = D i j by rw [hjk]]; linarith
    by_cases h0 : i = 0 ∨ j = 0
    · linarith [hD1 i j hij h0, (hb i k).2]
    by_cases hk : k = 0
    · linarith [hD1 j k hjk (.inr hk), (hb i k).2]
    obtain ⟨hi, hj⟩ := not_or.1 h0
    have p1 := v.pos (local_factor_sub_ne_zero hy hi hj hij)
    have p2 := v.pos (local_factor_sub_ne_zero hy hj hk hjk)
    have h := log_le_log (v.pos (local_factor_sub_ne_zero hy hi hk hik))
      (sub_add_sub_cancel (product_expansion_of_local_factors y i) (product_expansion_of_local_factors y j) (product_expansion_of_local_factors y k) ▸ wed_100 (product_expansion_of_local_factors y i - product_expansion_of_local_factors y j) (product_expansion_of_local_factors y j - product_expansion_of_local_factors y k))
    rw [log_mul (exp_ne_zero _) (lt_max_of_lt_left p1).ne', log_exp] at h
    have e1 := analytic_norm_bound_eq i j hij hi hj
    have e2 := analytic_norm_bound_eq j k hjk hj hk
    rw [analytic_norm_bound_eq i k hik hi hk]
    simp only [hL] at e1 e2 ⊢
    rcases max_choice (v (product_expansion_of_local_factors y i - product_expansion_of_local_factors y j)) (v (product_expansion_of_local_factors y j - product_expansion_of_local_factors y k)) with h' | h' <;> rw [h'] at h <;> linarith
  have : Nonempty (Fin r ⊕ Fin r ≃ Fin (m + 3)) := ⟨τ₁⟩
  obtain ⟨τ₀, stable_subspace_of_commuting_span⟩ := Finite.exists_min fun τ : Fin r ⊕ Fin r ≃ Fin (m + 3) => paired_edge_weight τ D
  choose q hq mab_100 using fun k : Fin (m + 2) =>
    exists_min_image (Iio k.succ) (D k.succ) ⟨0, mem_Iio.2 k.succ_pos⟩
  simp only [mem_Iio] at hq mab_100
  have tan_101 : ∀ k : Fin (m + 2), 1 < k.succ → q k ≠ 0 := fun k hk h => by
    have := mab_100 k 1 hk
    rw [h, hD1 _ _ k.succ_ne_zero (.inr rfl), analytic_norm_bound_eq _ _ hk.ne' k.succ_ne_zero fin_one_ne_zero_1] at this
    linarith [(hΛ k.succ 1).2]
  have hp : ∀ k : Fin m, q k.succ.succ ≠ 0 ∧ q k.succ.succ < exists_embedding_transcendental_image k := fun k => ⟨tan_101 _ (one_lt_embedding_parameter k), hq _⟩
  have hme_109 : ∀ k : Fin m, D (exists_embedding_transcendental_image k) (q k.succ.succ) = L (exists_embedding_transcendental_image k) (q k.succ.succ) := fun k =>
    analytic_norm_bound_eq _ _ (hp k).2.ne' (Fin.succ_ne_zero _) (hp k).1
  have h21 : D 2 1 = 0 := by
    rw [analytic_norm_bound_eq _ _ fin_two_ne_one fin_ne_zero fin_one_ne_zero_1]
    simp only [hL, local_factor_expansion_two hy, local_factor_expansion_one, sub_zero, map_one, log_one]
  have hlo_156 : D 1 0 = Λ := hD1 _ _ fin_one_ne_zero_1 (.inr rfl)
  have h_le_1541 : ∑ k : Fin (m + 2), D k.succ (q k) = Λ + ∑ k, L (exists_embedding_transcendental_image k) (q k.succ.succ) := by
    have e0 : q 0 = 0 := by
      have := Fin.lt_def.1 (hq 0)
      exact Fin.ext (by simpa using this)
    have e1 : q (Fin.succ 0) = 1 := by
      have h1 := Fin.lt_def.1 (hq (Fin.succ 0))
      have h2 := Fin.val_ne_of_ne (tan_101 (Fin.succ 0) (Fin.lt_def.2 (by
        simp only [Fin.val_succ, Fin.val_zero, Fin.val_one]; omega)))
      refine Fin.ext ?_
      simp only [Fin.val_succ, Fin.val_zero, Fin.val_one] at h1 h2 ⊢
      omega
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, e0, e1, ← sum_congr rfl fun k _ => hme_109 k]
    change D 1 0 + (D 2 1 + ∑ k, D (exists_embedding_transcendental_image k) (q k.succ.succ)) = _
    rw [hlo_156, h21, zero_add]
  have hw : log (v (weighted_norm_mul_le y)) = 2 * ∑ i, μ i - 2 * Λ := by
    have h1 := v.ne_zero (weighted_scale_ne_zero hy)
    have h2 : ∀ k ∈ (univ : Finset (Fin (m + 2))), v (y k.succ - y 0) ≠ 0 := fun k _ =>
      v.ne_zero (sub_ne_zero_of_distinct_indices hy k.succ_ne_zero)
    rw [weighted_norm_mul_le, map_div₀, map_pow, map_pow, map_prod,
      log_div (pow_ne_zero _ h1) (pow_ne_zero _ (prod_ne_zero_iff.2 h2)), log_pow, log_pow, log_prod h2,
      Fin.sum_univ_succ μ]
    simp only [hμ, if_true, if_neg (Fin.succ_ne_zero _), sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  refine ⟨fun k => q k.succ.succ, τ₀, hp, fun τ c hc => ?_⟩
  obtain ⟨hi, lo, hlo, hhi, hc⟩ : ∃ hi lo : Fin (m + 3) × Fin (m + 3), lo.1 ≠ lo.2 ∧ (hi.1 ≠ 0 ∧ hi.2 ≠ 0) ∧
      c ≤ D hi.1 hi.2 - D lo.1 lo.2 := by
    rcases hc with hc | ⟨k, hc⟩
    · exact ⟨(2, 1), (2, 1), fin_two_ne_one, ⟨fin_ne_zero, fin_one_ne_zero_1⟩, by rwa [sub_self]⟩
    · rcases le_abs.1 hc with hc | hc
      · exact ⟨(exists_embedding_transcendental_image k, q k.succ.succ), (2, 1), fin_two_ne_one, ⟨Fin.succ_ne_zero k.succ.succ, (hp k).1⟩, by
          rwa [h21, hme_109, sub_zero]⟩
      · exact ⟨(2, 1), (exists_embedding_transcendental_image k, q k.succ.succ), (hp k).2.ne', ⟨fin_ne_zero, fin_one_ne_zero_1⟩, by
          rwa [h21, hme_109, zero_sub]⟩
  have main := symmetric_pairing_estimate hr τ₀ τ q hi lo D hκ symm (fun i j k => by rw [hD0]; exact (hb j k).1) (fun i j => (hb i j).2)
    (fun j hj => hD1 _ _ (Ne.symm hj) (.inl rfl)) exists_adic_ultraproduct_field stable_subspace_of_commuting_span mab_100 hlo hhi
  rw [paired_index_sum_identity, (paired_edge_weight_eq_log_add hy v hD τ).1, (paired_edge_weight_eq_log_add hy v hD τ₀).2, h_le_1541, hlo_156] at main
  have h5 : (5 : ℝ) ≤ r := by exact_mod_cast hr
  have := mul_le_mul_of_nonneg_left hc (show (0 : ℝ) ≤ r - 1 by linarith)
  rw [hw]
  simp only [hL] at main
  linarith

end NumberFieldPolynomials_1.SchemeSetting_1

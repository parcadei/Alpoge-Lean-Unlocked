import P.ValuationConditionSum_M40873

noncomputable section

open w_arith.V.SchemeSetting_1

namespace w_arith.Hyperbolic_1

namespace FiniteValuation

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

theorem div_mem_of_maximal_valuation {O : ValuationSubring K} {ι : Type} {x : ι → K} {b : ι} (hb : x b ≠ 0)
    (hmax : ∀ a, O.valuation (x a) ≤ O.valuation (x b)) (a : ι) : x a / x b ∈ O := by
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 hb)]
  exact hmax a

variable [CharZero k] {ξ : Fin n → K} {D : Fin n → Derivation k K K}

theorem valuation_homogeneous_coordinate_bound (hξ : IsTranscendenceBasis k ξ)
    (hD : ∀ i j, D j (ξ i) = if i = j then 1 else 0)
    {M : ℕ} {x : Fin M → K} (hx : ∀ b, x b ≠ 0) (L : Fin M → (Fin (n + 1) → Fin M) → k)
    {O : ValuationSubring K} (hO : ∀ a : k, algebraMap k K a ∈ O) {b : Fin M}
    (hmax : ∀ a, O.valuation (x a) ≤ O.valuation (x b)) :
    differential_form_supported_on k n (O : Set K) ((conjugate_dual_list_criterion (fun a α => algebraMap k K (L a α)) x (augmented_derivation_rows_1 x D) /
      x b ^ (n + 2)) • wedgeD_1 k n ξ) := by
  have hy := div_mem_of_maximal_valuation (hx b) hmax
  have e : conjugate_dual_list_criterion (fun a α => algebraMap k K (L a α)) x (augmented_derivation_rows_1 x D) / x b ^ (n + 2) =
      ∑ a, ∑ α, (algebraMap k K (L a α) * (x a / x b)) *
        row_100 (augmented_derivation_rows_1 (fun i => x i / x b) D) α := by
    unfold conjugate_dual_list_criterion
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [derivation_det_change_basis x D b (hx b) α]
    field_simp [hx b]
    ring
  rw [e, Finset.sum_smul]
  refine valuation_condition_sum _ _ fun a _ => ?_
  rw [Finset.sum_smul]
  refine valuation_condition_sum _ _ fun α _ => ?_
  rw [mul_smul, det_smul_wedge_eq_alternating_sum hξ hD]
  refine differential_form_supported_on.smul (mul_mem (hO _) (hy a)) (valuation_condition_sum _ _ fun c _ => ?_)
  exact differential_form_supported_on.smul (mul_mem (pow_mem (neg_mem (one_mem O)) _) (hy _))
    (regular_wedge_of_mem_valuation_ring fun i => hy _)

end FiniteValuation

open FiniteValuation

theorem valuation_regularity_criterion : bombieri_lang_conjecture_2 := by
  intro k K _ _ _ _ n Y ξ D l ζ hN m j s hjm hs hS
  obtain ⟨hξ, hD, hζ, h_loc_7251, -⟩ := hN
  set T : PluriForm_1 k K n m := PiTensorProduct.tprod K fun _ : Fin m => wedgeD_1 k n ξ with hT
  set e : Fin (n + 1) → K := Fin.cons 1 ξ with he
  refine ⟨⟨ξ, hξ⟩, m, fun i => (s * e i * ζ ^ m) • T, ⟨?_, ξ, hξ.1, fun i => ?_⟩, fun i O hO => ?_⟩
  · exact smul_ne_zero (mul_ne_zero (mul_ne_zero hs (by simp [he])) (pow_ne_zero _ hζ))
      (tensor_power_wedge_ne_zero hξ m)
  · simp only [he, Fin.cons_succ, Fin.cons_zero, smul_smul]
    congr 1
    ring
  obtain ⟨b, hb⟩ := Finite.exists_max fun b => O.valuation (Y.x b)
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => O.valuation (e i)
  have bounded_field_representation_one : 1 ≤ O.valuation (e i₀) := by simpa [he] using hi₀ 0
  have eva_108 : e i₀ ≠ 0 := fun h => by simp [h] at bounded_field_representation_one
  have hxb := Y.x_ne b
  have hW : differential_form_supported_on k n (O : Set K) ((e i₀ * ζ / Y.x b ^ (n + 2)) • wedgeD_1 k n ξ) := by
    have h := valuation_homogeneous_coordinate_bound hξ hD Y.x_ne (l i₀) hO hb
    rw [h_loc_7251 i₀] at h
    exact h
  have hd : s * Y.x b ^ ((n + 2) * m) * e i / e i₀ ^ m ∈ O := by
    obtain ⟨i', hi'⟩ := hS b O hO
    have hpos : 0 < O.valuation (e i₀ ^ m) := by
      rw [map_pow]
      exact pow_pos (lt_of_lt_of_le zero_lt_one bounded_field_representation_one) m
    rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ hpos, map_mul]
    calc O.valuation (s * Y.x b ^ ((n + 2) * m)) * O.valuation (e i)
        ≤ O.valuation (e i₀) ^ j * O.valuation (e i₀) := by
          refine mul_le_mul' (hi'.trans ?_) (hi₀ i)
          rw [map_pow]
          exact pow_le_pow_left₀ zero_le (hi₀ i') j
      _ = O.valuation (e i₀) ^ (j + 1) := (pow_succ _ _).symm
      _ ≤ O.valuation (e i₀) ^ m := pow_le_pow_right₀ bounded_field_representation_one hjm
      _ = O.valuation (e i₀ ^ m) := (map_pow _ _ _).symm
  have hω : (s * e i * ζ ^ m) • T = (s * Y.x b ^ ((n + 2) * m) * e i / e i₀ ^ m) •
      (PiTensorProduct.tprod K fun _ : Fin m => (e i₀ * ζ / Y.x b ^ (n + 2)) • wedgeD_1 k n ξ :
        PluriForm_1 k K n m) := by
    have ten_101 := (PiTensorProduct.tprod K).map_smul_univ
      (fun _ : Fin m => e i₀ * ζ / Y.x b ^ (n + 2)) fun _ => wedgeD_1 k n ξ
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at ten_101
    rw [ten_101, hT, smul_smul]
    congr 1
    have hX : Y.x b ^ (n + 2) ≠ 0 := pow_ne_zero _ hxb
    rw [pow_mul, div_pow, mul_pow]
    generalize Y.x b ^ (n + 2) = X at hX ⊢
    field_simp
  change IsRegularOn_1 k n m (O : Set K) ((s * e i * ζ ^ m) • T)
  rw [hω]
  exact regular_smul_tensor_power hd hW

end w_arith.Hyperbolic_1
